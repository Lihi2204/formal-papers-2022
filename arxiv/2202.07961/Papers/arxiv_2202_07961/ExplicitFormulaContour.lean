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

public import Papers.arxiv_2202_07961.ExplicitFormula
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard

/-!
# Contour-Shift Explicit Formula for Standard `AnalyticLFunctionData` (`arXiv:2202.07961`)

This module completes the Riesz-smoothed explicit formula engine started in `ExplicitFormula.lean`
by shifting the vertical contour from `Re s = 2` to `Re s = -1/2` for any `StandardLData` record
(covering `ζ`, primitive Dirichlet `L(s, χ)`, and Dedekind zeta functions `ζ_K`).

## Main definitions

- `negLogDerivL`: meromorphic continuation of `-L'/L(s)` via `d.entireCompletion`,
  `d.polarPolynomial`, `d.conductor`, and `d.gammaFactor`.
- `StandardLData`: canonical package of standard `AnalyticLFunctionData` hypotheses.
- `StandardLData.zeroFinset`: finite set of zeros of `d.entireCompletion` with `|Im ρ| ≤ T`.
- `StandardLData.zeroOrder`: zero multiplicity `(divisor d.entireCompletion univ ρ).toNat`.

## Main results

- `StandardLData.sum_zeroOrder_div_one_add_sq_le`: Hadamard unit-band zero density bound.
- `StandardLData.exists_good_height_and_bound`: Davenport pigeonhole horizontal line bound.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

/-! ### 1. `negLogDerivL`, `StandardLData`, and Gamma-factor bounds -/

/-- The meromorphic continuation of `-L'/L(s)` defined directly from `d : AnalyticLFunctionData`:
`-Λ₀'/Λ₀(s) + P_d'/P_d(s) + ½ log N + γ'/γ(s)`. -/
@[expose] noncomputable def negLogDerivL (d : TauCeti.LFunctions.AnalyticLFunctionData) (s : ℂ) :
    ℂ :=
  -logDeriv d.entireCompletion s + logDeriv (fun z => d.polarPolynomial.eval z) s +
    (Real.log (d.conductor : ℕ) : ℂ) / 2 + logDeriv d.gammaFactor s

/-- Explicit decomposition of `negLogDerivL d s`. -/
theorem negLogDerivL_eq (d : TauCeti.LFunctions.AnalyticLFunctionData) (s : ℂ) :
    negLogDerivL d s = -logDeriv d.entireCompletion s +
      logDeriv (fun z => d.polarPolynomial.eval z) s +
      (Real.log (d.conductor : ℕ) : ℂ) / 2 + logDeriv d.gammaFactor s := rfl

/-- Standard analytic L-function record covering `ζ`, primitive Dirichlet `L(s, χ)`, and
Dedekind zeta functions `ζ_K` of arbitrary number fields `K`. -/
structure StandardLData where
  /-- Underlying `TauCeti` analytic L-function data. -/
  data : TauCeti.LFunctions.AnalyticLFunctionData
  /-- Agreement with a Dirichlet series on `Re s > 1`. -/
  hasDirichlet : data.HasDirichletAgreement
  /-- Meromorphic continuation with recorded poles. -/
  hasMeromorphic : data.HasMeromorphicContinuation
  /-- Functional equation `Λ(s) = ε Λ^∨(1 - s)`. -/
  hasFE : data.HasFunctionalEquation
  /-- Entire completion `Λ₀` has growth order `≤ 1`. -/
  orderLE_one : TauCeti.OrderLE data.entireCompletion 1
  /-- Nonvanishing of `Λ₀` on the closed half-plane `Re s ≥ 1`. -/
  nonvanishing_re_ge_one : ∀ z : ℂ, 1 ≤ z.re → data.entireCompletion z ≠ 0
  /-- Real Gamma shifts lie in `{0, 1}`. -/
  gammaR_mem : ∀ μ ∈ data.gammaR, μ = 0 ∨ μ = 1
  /-- Complex Gamma shifts are `0`. -/
  gammaC_mem : ∀ ν ∈ data.gammaC, ν = 0
  /-- Polar divisor is either trivial (nonprincipal Dirichlet) or simple poles at `0` and `1`
  (`ζ`, `ζ_K`). -/
  polarOrder_cases : data.polarOrder = 0 ∨
    data.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1
  /-- Dirichlet series coefficients of `-L'/L(s)` on `Re s > 1`. -/
  vonMangoldtCoeff : ℕ → ℂ
  /-- Coefficient bound `‖a n‖ ≤ deg(d) * Λ(n)`. -/
  norm_vonMangoldtCoeff_le :
    ∀ n : ℕ, ‖vonMangoldtCoeff n‖ ≤ (data.degree : ℝ) * ArithmeticFunction.vonMangoldt n
  /-- Agreement `negLogDerivL data s = LSeries vonMangoldtCoeff s` on `Re s > 1`. -/
  negLogDerivL_eq_LSeries : ∀ s : ℂ, 1 < s.re → negLogDerivL data s = LSeries vonMangoldtCoeff s

namespace StandardLData

/-- Multiplicity of `ρ` as a zero of `L.data.entireCompletion`. -/
@[expose] noncomputable def zeroOrder (L : StandardLData) (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ).toNat

/-- Explicit divisor characterization of `L.zeroOrder ρ`. -/
theorem zeroOrder_eq_toNat (L : StandardLData) (ρ : ℂ) :
    L.zeroOrder ρ = (MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ).toNat := rfl

/-- Order of the pole at `s = 1` (`0` or `1`). -/
@[expose] def poleOrderAtOne (L : StandardLData) : ℕ :=
  L.data.polarOrder 1

/-- Explicit polar-order characterization of `L.poleOrderAtOne`. -/
theorem poleOrderAtOne_eq (L : StandardLData) : L.poleOrderAtOne = L.data.polarOrder 1 := rfl

/-- Every zero of `L.data.entireCompletion` lies in the open critical strip `0 < Re ρ < 1`. -/
theorem re_mem_Ioo_of_zero (L : StandardLData) {ρ : ℂ} (hρ : L.data.entireCompletion ρ = 0) :
    ρ.re ∈ Set.Ioo (0 : ℝ) 1 :=
  L.hasFE.re_mem_Ioo_of_entireCompletion_eq_zero L.hasMeromorphic L.nonvanishing_re_ge_one hρ

/-- `L.data.entireCompletion 0 ≠ 0`. -/
theorem entireCompletion_zero_ne_zero (L : StandardLData) : L.data.entireCompletion 0 ≠ 0 :=
  L.hasFE.entireCompletion_ne_zero_of_re_nonpos L.hasMeromorphic L.nonvanishing_re_ge_one (by simp)

/-- `L.data.entireCompletion` is nonzero on `Re s ≤ 0`. -/
theorem entireCompletion_ne_zero_of_re_nonpos (L : StandardLData) {s : ℂ} (hs : s.re ≤ 0) :
    L.data.entireCompletion s ≠ 0 :=
  L.hasFE.entireCompletion_ne_zero_of_re_nonpos L.hasMeromorphic L.nonvanishing_re_ge_one hs

/-- The divisor of `L.data.entireCompletion` at any `ρ` equals its natural analytic order. -/
theorem divisor_eq_analyticOrderNatAt (L : StandardLData) (ρ : ℂ) :
    MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ =
      (analyticOrderNatAt L.data.entireCompletion ρ : ℤ) :=
  MeromorphicOn.divisor_eq_analyticOrderNatAt L.hasMeromorphic.meromorphicOn_entireCompletion
    (L.hasMeromorphic.analyticAt_entireCompletion ρ) (Set.mem_univ ρ)

/-- The divisor of `L.data.entireCompletion` is everywhere nonnegative. -/
theorem divisor_nonneg (L : StandardLData) (ρ : ℂ) :
    0 ≤ MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ := by
  rw [L.divisor_eq_analyticOrderNatAt ρ]; exact Nat.cast_nonneg _

/-- `L.zeroOrder ρ ≠ 0 ↔ L.data.entireCompletion ρ = 0`. -/
theorem zeroOrder_ne_zero_iff (L : StandardLData) (ρ : ℂ) :
    L.zeroOrder ρ ≠ 0 ↔ L.data.entireCompletion ρ = 0 := by
  have han : AnalyticAt ℂ L.data.entireCompletion ρ :=
    L.hasMeromorphic.analyticAt_entireCompletion ρ
  have hne_top : analyticOrderAt L.data.entireCompletion ρ ≠ ⊤ := by
    have ha : AnalyticOnNhd ℂ L.data.entireCompletion Set.univ :=
      fun z _ => L.hasMeromorphic.analyticAt_entireCompletion z
    refine ha.analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (x := 0) (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [(L.hasMeromorphic.analyticAt_entireCompletion 0).analyticOrderAt_eq_zero.mpr
      L.entireCompletion_zero_ne_zero]
    simp
  have hzo : L.zeroOrder ρ = analyticOrderNatAt L.data.entireCompletion ρ := by
    simp only [zeroOrder, L.divisor_eq_analyticOrderNatAt ρ, Int.toNat_natCast]
  rw [hzo, ← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt hne_top,
    han.analyticOrderAt_ne_zero]

/-- Any zero of `L.data.entireCompletion` lies in the support of its divisor. -/
private lemma mem_divisor_support_of_zero (L : StandardLData) {ρ : ℂ}
    (hρ : L.data.entireCompletion ρ = 0) :
    ρ ∈ (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support := by
  have hord := (L.zeroOrder_ne_zero_iff ρ).mpr hρ
  rw [Function.mem_support, L.divisor_eq_analyticOrderNatAt ρ]
  intro hdiv
  have h0 : analyticOrderNatAt L.data.entireCompletion ρ = 0 := by exact_mod_cast hdiv
  apply hord
  simp only [zeroOrder, L.divisor_eq_analyticOrderNatAt ρ, h0, Nat.cast_zero, Int.toNat_zero]

/-- `L.vonMangoldtCoeff` is L-series summable at `s = 2`. -/
theorem LSeriesSummable_two (L : StandardLData) : LSeriesSummable L.vonMangoldtCoeff 2 := by
  have hΛ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 := by
    have := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    simpa using this
  have hdom : Summable fun n : ℕ =>
      (L.data.degree : ℝ) * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖ :=
    hΛ.norm.mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := L.norm_vonMangoldtCoeff_le n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (norm_nonneg _)

/-- Uniform bound on `Re s = 2`: `‖negLogDerivL L.data (2 + t * I)‖ ≤ C_Λ * deg(d)`. -/
private lemma norm_negLogDerivL_two_le (L : StandardLData) (t : ℝ) :
    ‖negLogDerivL L.data ((2 : ℂ) + t * I)‖ ≤
      (L.data.degree : ℝ) * ∑' n : ℕ,
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖ := by
  have hre : 1 < ((2 : ℂ) + t * I).re := by norm_num
  rw [L.negLogDerivL_eq_LSeries _ hre, LSeries]
  have hΛ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 := by
    simpa using ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
  have hsum : Summable fun n : ℕ => ‖LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖ := by
    have : ((2 : ℂ) + t * I).re = (2 : ℂ).re := by simp
    exact (L.LSeriesSummable_two.of_re_le_re (by rw [this])).norm
  calc ‖∑' n : ℕ, LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (L.data.degree : ℝ) *
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖ := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum (hΛ.norm.mul_left _)
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            show ((2 : ℂ) + t * I).re = (2 : ℂ).re by simp, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (L.norm_vonMangoldtCoeff_le n) (by positivity)
    _ = (L.data.degree : ℝ) *
          ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖ :=
        tsum_mul_left

/-- Logarithmic derivative of `L.data.polarPolynomial` away from `0` and `1`. -/
lemma logDeriv_polarPolynomial_eq (L : StandardLData) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv (fun z => L.data.polarPolynomial.eval z) s =
      (L.poleOrderAtOne : ℂ) * (s⁻¹ + (s - 1)⁻¹) := by
  rcases L.polarOrder_cases with h0 | h01
  · have hpo : L.poleOrderAtOne = 0 := by simp [poleOrderAtOne, h0]
    have hpoly : L.data.polarPolynomial = 1 := by
      rw [TauCeti.LFunctions.AnalyticLFunctionData.polarPolynomial_def, h0]
      simp
    simp [hpo, hpoly, logDeriv]
  · have hpo : L.poleOrderAtOne = 1 := by simp [poleOrderAtOne, h01]
    have heval : (fun z => L.data.polarPolynomial.eval z) = fun z => z * (z - 1) := by
      funext z
      rw [TauCeti.LFunctions.AnalyticLFunctionData.polarPolynomial_eval, h01]
      have hsupp : (Finsupp.single (0 : ℂ) 1 + Finsupp.single (1 : ℂ) 1).support = {0, 1} := by
        ext x
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · by_cases hx1 : x = 1
          · subst hx1; simp
          · simp [hx0, hx1, Ne.symm hx0, Ne.symm hx1]
      rw [hsupp, Finset.prod_pair (by norm_num : (0 : ℂ) ≠ 1)]
      simp
    rw [heval, hpo, Nat.cast_one, one_mul]
    rw [logDeriv_fun_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) s hs0
      (sub_ne_zero.mpr hs1) differentiableAt_id
      (differentiableAt_id.sub (differentiableAt_const 1))]
    simp [logDeriv]

private lemma Gammaℝ_ne_zero_of_strip {s μ : ℂ} (hre : s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2)
    (hs0 : s ≠ 0) (hμ : μ = 0 ∨ μ = 1) :
    Gammaℝ (s + μ) ≠ 0 ∧ (∀ n : ℕ, s + μ ≠ -(2 * (n : ℂ))) := by
  have hnot : ∀ n : ℕ, s + μ ≠ -(2 * (n : ℂ)) := by
    intro n heq
    have hre_eq := congrArg Complex.re heq
    simp only [add_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at hre_eq
    rcases hμ with rfl | rfl
    · simp only [zero_re, add_zero] at hre_eq
      rcases n with _ | n
      · simp only [Nat.cast_zero, mul_zero, neg_zero, add_zero] at heq; exact hs0 heq
      · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith [hre.1]
    · simp only [one_re] at hre_eq
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hre.1]
  refine ⟨?_, hnot⟩
  rw [Gammaℝ_def]
  refine mul_ne_zero ?_ ?_
  · exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  · refine Complex.Gamma_ne_zero fun n => ?_
    intro hdiv
    apply hnot n
    have : s + μ = 2 * ((s + μ) / 2) := by ring
    rw [this, hdiv]; ring

private lemma Gammaℂ_ne_zero_of_strip {s : ℂ} (hre : s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2)
    (hs0 : s ≠ 0) :
    Gammaℂ s ≠ 0 ∧ (∀ n : ℕ, s ≠ -(n : ℂ)) := by
  have hnot : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n heq
    have hre_eq := congrArg Complex.re heq
    simp only [neg_re, natCast_re] at hre_eq
    rcases n with _ | n
    · simp only [Nat.cast_zero, neg_zero] at heq; exact hs0 heq
    · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith [hre.1]
  refine ⟨?_, hnot⟩
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero hnot)
  exact cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))

private lemma differentiableAt_multiset_prod {ι : Type*} (M : Multiset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (hd : ∀ i ∈ M, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun z => (M.map fun i => f i z).prod) s := by
  induction M using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; exact differentiableAt_const (1 : ℂ)
  | cons a M ih =>
      have h1 := hd a (Multiset.mem_cons_self a M)
      have h2 := ih fun i hi => hd i (Multiset.mem_cons_of_mem hi)
      have hfun : (fun z => ((a ::ₘ M).map fun i => f i z).prod) =
          fun z => f a z * (M.map fun i => f i z).prod := by funext z; simp
      rw [hfun]; exact h1.mul h2

private lemma logDeriv_multiset_prod {ι : Type*} (M : Multiset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (hne : ∀ i ∈ M, f i s ≠ 0) (hd : ∀ i ∈ M, DifferentiableAt ℂ (f i) s) :
    logDeriv (fun z => (M.map fun i => f i z).prod) s = (M.map fun i => logDeriv (f i) s).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [logDeriv]
  | cons a M ih =>
      have ha_ne : f a s ≠ 0 := hne a (Multiset.mem_cons_self a M)
      have ha_d : DifferentiableAt ℂ (f a) s := hd a (Multiset.mem_cons_self a M)
      have hM_ne : (M.map fun i => f i s).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 => by
          rcases Multiset.mem_map.mp h0 with ⟨i, hi, heq⟩
          exact hne i (Multiset.mem_cons_of_mem hi) heq
      have hM_d := differentiableAt_multiset_prod M f s
        (fun i hi => hd i (Multiset.mem_cons_of_mem hi))
      have hfun : (fun z => ((a ::ₘ M).map fun i => f i z).prod) =
          fun z => f a z * (M.map fun i => f i z).prod := by funext z; simp
      rw [hfun, logDeriv_fun_mul s ha_ne hM_ne ha_d hM_d, Multiset.map_cons, Multiset.sum_cons,
        ih (fun i hi => hne i (Multiset.mem_cons_of_mem hi))
          (fun i hi => hd i (Multiset.mem_cons_of_mem hi))]

private lemma norm_multiset_sum_le_map {ι : Type*} (M : Multiset ι) (f : ι → ℂ) :
    ‖(M.map f).sum‖ ≤ (M.map fun i => ‖f i‖).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Uniform digamma/Gamma-factor logarithmic derivative bound on the strip `[-1/2, 2]` away from
`|s| < 1/4`: `‖logDeriv L.data.gammaFactor s‖ ≤ C_γ * deg(d) * log(|Im s| + 2)`. -/
theorem exists_norm_logDeriv_gammaFactor_le :
    ∃ C_γ : ℝ, 0 < C_γ ∧ ∀ (L : StandardLData) (s : ℂ),
      s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2 → (1 / 4 : ℝ) ≤ ‖s‖ →
      ‖logDeriv L.data.gammaFactor s‖ ≤ C_γ * (L.data.degree : ℝ) * Real.log (|s.im| + 2) := by
  obtain ⟨C_dig, hCdig_pos, hCdig⟩ := Complex.exists_norm_digamma_le_log (a := (1 / 2 : ℝ)) (b := 3)
    (by norm_num)
  let C₀ : ℝ := C_dig + (8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) / Real.log 2
  refine ⟨C₀, by positivity, fun L s hre hnorm => ?_⟩
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hnorm; linarith
  have hlog2 : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlog_pos : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
  have hlog_half : Real.log (|s.im| / 2 + 2) ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  -- Differentiability & nonvanishing of Gammaℝ (· + μ) and Gammaℂ on the strip.
  have hR_ok : ∀ μ ∈ L.data.gammaR,
      Gammaℝ (s + μ) ≠ 0 ∧ DifferentiableAt ℂ (fun z => Gammaℝ (z + μ)) s ∧
      ‖logDeriv (fun z => Gammaℝ (z + μ)) s‖ ≤ C₀ * Real.log (|s.im| + 2) := by
    intro μ hμ
    have hμ01 := L.gammaR_mem μ hμ
    obtain ⟨hne, hnot⟩ := Gammaℝ_ne_zero_of_strip hre hs0 hμ01
    have hG : DifferentiableAt ℂ Gammaℝ (s + μ) := by
      have hGeq : Gammaℝ = fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
        funext Gammaℝ_def
      rw [hGeq]
      refine (DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
        (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul ?_
      refine (Complex.differentiableAt_Gamma _ fun m => ?_).comp (s + μ)
        (differentiableAt_id.div_const 2)
      intro h; apply hnot m
      have : s + μ = 2 * ((s + μ) / 2) := by ring
      rw [this, h]; ring
    have hd : DifferentiableAt ℂ (fun z => Gammaℝ (z + μ)) s :=
      hG.comp s (differentiableAt_id.add (differentiableAt_const μ))
    have hld_comp : logDeriv (fun z => Gammaℝ (z + μ)) s = logDeriv Gammaℝ (s + μ) := by
      have h1 := logDeriv_fun_comp (f := Gammaℝ) (g := fun z => z + μ)
        hG (differentiableAt_id.add (differentiableAt_const μ))
      simpa using h1
    have hld_eq : logDeriv Gammaℝ (s + μ) =
        Complex.digamma ((s + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2 :=
      Complex.logDeriv_Gammaℝ hnot
    have hnot_half : ∀ m : ℕ, (s + μ) / 2 ≠ -(m : ℂ) := by
      intro m h; apply hnot m
      have : s + μ = 2 * ((s + μ) / 2) := by ring
      rw [this, h]; ring
    have hshift := Complex.digamma_apply_add_one ((s + μ) / 2) hnot_half
    have hdig_eq : Complex.digamma ((s + μ) / 2) =
        Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹ := by
      linear_combination -hshift
    have hre_shift : ((s + μ) / 2 + 1).re ∈ Set.Icc (1 / 2 : ℝ) 3 := by
      rcases hμ01 with rfl | rfl <;>
        simp only [add_re, div_ofNat_re, zero_re, one_re, Set.mem_Icc] <;>
        constructor <;> linarith [hre.1, hre.2]
    have him_shift : |((s + μ) / 2 + 1).im| = |s.im| / 2 := by
      rcases hμ01 with rfl | rfl <;>
        simp [abs_div]
    have hdig_bd : ‖Complex.digamma ((s + μ) / 2 + 1)‖ ≤ C_dig * Real.log (|s.im| + 2) := by
      have h1 := hCdig ((s + μ) / 2 + 1) hre_shift
      rw [him_shift] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_half hCdig_pos.le)
    have hnorm_sm : (1 / 4 : ℝ) ≤ ‖s + μ‖ := by
      rcases hμ01 with rfl | rfl
      · simpa using hnorm
      · have h1 : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith [hre.1]
        have h2 : |(s + 1).re| ≤ ‖s + 1‖ := Complex.abs_re_le_norm (s + 1)
        linarith [le_abs_self (s + 1).re]
    have hinv_bd : ‖((s + μ) / 2)⁻¹‖ ≤ 8 := by
      rw [norm_inv, norm_div, Complex.norm_ofNat]
      have hpos : 0 < ‖s + μ‖ / 2 := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    refine ⟨hne, hd, ?_⟩
    rw [hld_comp, hld_eq, hdig_eq]
    have htri1 : ‖(Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹) / 2 -
        (Real.log Real.pi : ℂ) / 2‖ ≤
        (‖Complex.digamma ((s + μ) / 2 + 1)‖ + ‖((s + μ) / 2)⁻¹‖) / 2 + |Real.log Real.pi| / 2 := by
      calc ‖(Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹) / 2 - (Real.log Real.pi : ℂ) / 2‖
          ≤ ‖(Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹) / 2‖ +
              ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
        _ = ‖Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹‖ / 2 + |Real.log Real.pi| / 2 := by
            simp
        _ ≤ (‖Complex.digamma ((s + μ) / 2 + 1)‖ + ‖((s + μ) / 2)⁻¹‖) / 2 +
          |Real.log Real.pi| / 2 := by
            gcongr; exact norm_sub_le _ _
    have hconst : 4 + |Real.log Real.pi| / 2 ≤
        ((8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) / Real.log 2) * Real.log (|s.im| +
          2) := by
      have h1 : 4 + |Real.log Real.pi| / 2 ≤ 8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)| := by
        linarith [abs_nonneg (Real.log Real.pi), abs_nonneg (Real.log (2 * Real.pi))]
      have h2 : (1 : ℝ) ≤ Real.log (|s.im| + 2) / Real.log 2 :=
        (one_le_div (Real.log_pos (by norm_num))).mpr hlog2
      calc 4 + |Real.log Real.pi| / 2
          ≤ (8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) * 1 := by linarith
        _ ≤ (8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) *
              (Real.log (|s.im| + 2) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    calc ‖(Complex.digamma ((s + μ) / 2 + 1) - ((s + μ) / 2)⁻¹) / 2 - (Real.log Real.pi : ℂ) / 2‖
        ≤ (C_dig * Real.log (|s.im| + 2) + 8) / 2 + |Real.log Real.pi| / 2 := by linarith
      _ ≤ C_dig * Real.log (|s.im| + 2) + (4 + |Real.log Real.pi| / 2) := by
          have : 0 ≤ C_dig * Real.log (|s.im| + 2) := mul_nonneg hCdig_pos.le hlog_pos.le
          linarith
      _ ≤ C₀ * Real.log (|s.im| + 2) := by dsimp only [C₀]; linarith
  have hC_ok : ∀ ν ∈ L.data.gammaC,
      Gammaℂ (s + ν) ≠ 0 ∧ DifferentiableAt ℂ (fun z => Gammaℂ (z + ν)) s ∧
      ‖logDeriv (fun z => Gammaℂ (z + ν)) s‖ ≤ 2 * C₀ * Real.log (|s.im| + 2) := by
    intro ν hν
    have hν0 : ν = 0 := L.gammaC_mem ν hν
    subst hν0
    obtain ⟨hne, hnot⟩ := Gammaℂ_ne_zero_of_strip hre hs0
    have hd : DifferentiableAt ℂ (fun z => Gammaℂ (z + 0)) s := by
      simp only [add_zero]
      rw [show Gammaℂ = fun z => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z from
        funext Gammaℂ_def]
      refine ((differentiableAt_const 2).mul (DifferentiableAt.const_cpow differentiableAt_id.neg
        (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))).mul
        (Complex.differentiableAt_Gamma _ hnot)
    have hld_eq : logDeriv (fun z => Gammaℂ (z + 0)) s =
        Complex.digamma s - (Real.log (2 * Real.pi) : ℂ) := by
      simp only [add_zero]
      exact Complex.logDeriv_Gammaℂ hnot
    have hshift := Complex.digamma_apply_add_one s hnot
    have hdig_eq : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
      linear_combination -hshift
    have hre_shift : (s + 1).re ∈ Set.Icc (1 / 2 : ℝ) 3 := by
      simp only [add_re, one_re, Set.mem_Icc]
      constructor <;> linarith [hre.1, hre.2]
    have hdig_bd : ‖Complex.digamma (s + 1)‖ ≤ C_dig * Real.log (|s.im| + 2) := by
      have h1 := hCdig (s + 1) hre_shift
      simpa using h1
    have hinv_bd : ‖s⁻¹‖ ≤ 4 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    refine ⟨by simpa using hne, hd, ?_⟩
    rw [hld_eq, hdig_eq]
    have htri : ‖Complex.digamma (s + 1) - s⁻¹ - (Real.log (2 * Real.pi) : ℂ)‖ ≤
        ‖Complex.digamma (s + 1)‖ + ‖s⁻¹‖ + |Real.log (2 * Real.pi)| := by
      calc ‖Complex.digamma (s + 1) - s⁻¹ - (Real.log (2 * Real.pi) : ℂ)‖
          ≤ ‖Complex.digamma (s + 1) - s⁻¹‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖Complex.digamma (s + 1)‖ + ‖s⁻¹‖ + |Real.log (2 * Real.pi)| := by
            simp only [Complex.norm_real, Real.norm_eq_abs]; gcongr; exact norm_sub_le _ _
    have hconst : 4 + |Real.log (2 * Real.pi)| ≤
        ((8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) / Real.log 2) * Real.log (|s.im| +
          2) := by
      have h1 : 4 + |Real.log (2 * Real.pi)| ≤
        8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)| := by
        linarith [abs_nonneg (Real.log Real.pi)]
      have h2 : (1 : ℝ) ≤ Real.log (|s.im| + 2) / Real.log 2 :=
        (one_le_div (Real.log_pos (by norm_num))).mpr hlog2
      calc 4 + |Real.log (2 * Real.pi)|
          ≤ (8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) * 1 := by linarith
        _ ≤ (8 + |Real.log Real.pi| + |Real.log (2 * Real.pi)|) *
              (Real.log (|s.im| + 2) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hle1 : ‖Complex.digamma (s + 1) - s⁻¹ - (Real.log (2 * Real.pi) : ℂ)‖ ≤
        C₀ * Real.log (|s.im| + 2) := by
      dsimp only [C₀]; linarith
    have hnn : 0 ≤ C₀ * Real.log (|s.im| + 2) := by positivity
    linarith
  -- Combine `gammaR` and `gammaC` via `logDeriv_fun_mul` and `logDeriv_multiset_prod`.
  have hgf_fun : L.data.gammaFactor = fun z =>
      (L.data.gammaR.map fun μ => Gammaℝ (z + μ)).prod *
        (L.data.gammaC.map fun ν => Gammaℂ (z + ν)).prod :=
    funext L.data.gammaFactor_def
  have hR_prod_ne : (L.data.gammaR.map fun μ => Gammaℝ (s + μ)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨μ, hμ, heq⟩
      exact (hR_ok μ hμ).1 heq
  have hC_prod_ne : (L.data.gammaC.map fun ν => Gammaℂ (s + ν)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨ν, hν, heq⟩
      exact (hC_ok ν hν).1 heq
  rw [hgf_fun, logDeriv_fun_mul s hR_prod_ne hC_prod_ne
      (differentiableAt_multiset_prod _ _ s fun μ hμ => (hR_ok μ hμ).2.1)
      (differentiableAt_multiset_prod _ _ s fun ν hν => (hC_ok ν hν).2.1),
    logDeriv_multiset_prod _ _ s (fun μ hμ => (hR_ok μ hμ).1) (fun μ hμ => (hR_ok μ hμ).2.1),
    logDeriv_multiset_prod _ _ s (fun ν hν => (hC_ok ν hν).1) (fun ν hν => (hC_ok ν hν).2.1)]
  have hsum_R : ‖(L.data.gammaR.map fun μ => logDeriv (fun z => Gammaℝ (z + μ)) s).sum‖ ≤
      (L.data.gammaR.card : ℝ) * (C₀ * Real.log (|s.im| + 2)) := by
    calc ‖(L.data.gammaR.map fun μ => logDeriv (fun z => Gammaℝ (z + μ)) s).sum‖
        ≤ (L.data.gammaR.map fun μ => ‖logDeriv (fun z => Gammaℝ (z + μ)) s‖).sum :=
          norm_multiset_sum_le_map _ _
      _ ≤ (L.data.gammaR.card : ℝ) * (C₀ * Real.log (|s.im| + 2)) := by
          have hcard : (L.data.gammaR.map fun μ => ‖logDeriv (fun z => Gammaℝ (z + μ)) s‖).card =
              L.data.gammaR.card := by simp
          rw [← hcard, ← nsmul_eq_mul]
          refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
          rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
          exact (hR_ok μ hμ).2.2
  have hsum_C : ‖(L.data.gammaC.map fun ν => logDeriv (fun z => Gammaℂ (z + ν)) s).sum‖ ≤
      (L.data.gammaC.card : ℝ) * (2 * C₀ * Real.log (|s.im| + 2)) := by
    calc ‖(L.data.gammaC.map fun ν => logDeriv (fun z => Gammaℂ (z + ν)) s).sum‖
        ≤ (L.data.gammaC.map fun ν => ‖logDeriv (fun z => Gammaℂ (z + ν)) s‖).sum :=
          norm_multiset_sum_le_map _ _
      _ ≤ (L.data.gammaC.card : ℝ) * (2 * C₀ * Real.log (|s.im| + 2)) := by
          have hcard : (L.data.gammaC.map fun ν => ‖logDeriv (fun z => Gammaℂ (z + ν)) s‖).card =
              L.data.gammaC.card := by simp
          rw [← hcard, ← nsmul_eq_mul]
          refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
          rcases Multiset.mem_map.mp hx with ⟨ν, hν, rfl⟩
          exact (hC_ok ν hν).2.2
  have hdeg : (L.data.degree : ℝ) = (L.data.gammaR.card : ℝ) + 2 * (L.data.gammaC.card : ℝ) := by
    rw [L.data.degree_def]; push_cast; ring
  calc ‖(L.data.gammaR.map fun μ => logDeriv (fun z => Gammaℝ (z + μ)) s).sum +
        (L.data.gammaC.map fun ν => logDeriv (fun z => Gammaℂ (z + ν)) s).sum‖
      ≤ ‖(L.data.gammaR.map fun μ => logDeriv (fun z => Gammaℝ (z + μ)) s).sum‖ +
          ‖(L.data.gammaC.map fun ν => logDeriv (fun z => Gammaℂ (z + ν)) s).sum‖ := norm_add_le _ _
    _ ≤ (L.data.gammaR.card : ℝ) * (C₀ * Real.log (|s.im| + 2)) +
          (L.data.gammaC.card : ℝ) * (2 * C₀ * Real.log (|s.im| + 2)) := add_le_add hsum_R hsum_C
    _ = C₀ * (L.data.degree : ℝ) * Real.log (|s.im| + 2) := by rw [hdeg]; ring

/-! ### 2. Hadamard unit-band zero density and Davenport strip bounds -/

/-- Uniform bound on `logDeriv L.data.entireCompletion (2 + t * I)` by conductor and degree. -/
theorem exists_norm_logDeriv_entireCompletion_two_le :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ (L : StandardLData) (t : ℝ),
      ‖logDeriv L.data.entireCompletion ((2 : ℂ) + t * I)‖ ≤
        C_2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
  obtain ⟨C_γ, hCγ_pos, hCγ⟩ := exists_norm_logDeriv_gammaFactor_le
  set C_Λ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖
  have hCΛ_nonneg : 0 ≤ C_Λ := tsum_nonneg fun _ => norm_nonneg _
  let C_2 : ℝ := 1 + C_γ + (C_Λ + 2) / Real.log 2
  refine ⟨C_2, by positivity, fun L t => ?_⟩
  set s : ℂ := (2 : ℂ) + t * I
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hre : s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2 := by simp [s]; norm_num
  have hnorm_s : (1 / 4 : ℝ) ≤ ‖s‖ := by
    have : (2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      simp only [s, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    linarith
  have hEq : logDeriv L.data.entireCompletion s =
      -negLogDerivL L.data s + logDeriv (fun z => L.data.polarPolynomial.eval z) s +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s := by
    unfold negLogDerivL; ring
  have h1 : ‖-negLogDerivL L.data s‖ ≤ (L.data.degree : ℝ) * C_Λ := by
    rw [norm_neg]; exact L.norm_negLogDerivL_two_le t
  have h2 : ‖logDeriv (fun z => L.data.polarPolynomial.eval z) s‖ ≤ 2 := by
    rw [L.logDeriv_polarPolynomial_eq hs0 hs1]
    have hpo : (L.poleOrderAtOne : ℝ) ≤ 1 := by
      rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne, h]
    have hns : (2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      simp only [s, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    have hns1 : (1 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      simp only [s, sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, one_re] at this
      norm_num at this
      exact this
    rw [norm_mul, Complex.norm_natCast]
    calc (L.poleOrderAtOne : ℝ) * ‖s⁻¹ + (s - 1)⁻¹‖
        ≤ 1 * (‖s⁻¹‖ + ‖(s - 1)⁻¹‖) :=
          mul_le_mul hpo (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ = ‖s‖⁻¹ + ‖s - 1‖⁻¹ := by simp [norm_inv]
      _ ≤ 2⁻¹ + 1⁻¹ := add_le_add (inv_anti₀ (by norm_num) hns) (inv_anti₀ (by norm_num) hns1)
      _ ≤ 2 := by norm_num
  have h3 : ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ ≤ Real.log (L.data.conductor : ℕ) := by
    have hcond : (1 : ℝ) ≤ (L.data.conductor : ℕ) := Nat.one_le_cast.mpr L.data.conductor.pos
    have hlog_nn : 0 ≤ Real.log (L.data.conductor : ℕ) := Real.log_nonneg hcond
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn, Complex.norm_ofNat]
    linarith
  have h4 : ‖logDeriv L.data.gammaFactor s‖ ≤ C_γ * (L.data.degree : ℝ) * Real.log (|t| + 2) := by
    have him : s.im = t := by simp [s]
    simpa [him] using hCγ L s hre hnorm_s
  have hdeg1 : (1 : ℝ) ≤ L.data.degree := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
  have hlog2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hlog_t_pos : 0 < Real.log (|t| + 2) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
  have habsorb : (L.data.degree : ℝ) * C_Λ + 2 ≤
      ((C_Λ + 2) / Real.log 2) * ((L.data.degree : ℝ) * Real.log (|t| + 2)) := by
    have hle1 : (L.data.degree : ℝ) * C_Λ + 2 ≤ (L.data.degree : ℝ) * (C_Λ + 2) := by nlinarith
    have hle2 : (1 : ℝ) ≤ Real.log (|t| + 2) / Real.log 2 :=
      (one_le_div (Real.log_pos (by norm_num))).mpr hlog2
    calc (L.data.degree : ℝ) * C_Λ + 2
        ≤ (L.data.degree : ℝ) * (C_Λ + 2) * 1 := by linarith
      _ ≤ (L.data.degree : ℝ) * (C_Λ + 2) * (Real.log (|t| + 2) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = _ := by ring
  rw [hEq]
  calc ‖-negLogDerivL L.data s + logDeriv (fun z => L.data.polarPolynomial.eval z) s +
          (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s‖
      ≤ ‖-negLogDerivL L.data s‖ + ‖logDeriv (fun z => L.data.polarPolynomial.eval z) s‖ +
          ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ + ‖logDeriv L.data.gammaFactor s‖ := by
        have := norm_add_le (-negLogDerivL L.data s +
          logDeriv (fun z => L.data.polarPolynomial.eval z) s +
          (Real.log (L.data.conductor : ℕ) : ℂ) / 2) (logDeriv L.data.gammaFactor s)
        have := norm_add_le (-negLogDerivL L.data s +
          logDeriv (fun z => L.data.polarPolynomial.eval z) s)
          ((Real.log (L.data.conductor : ℕ) : ℂ) / 2)
        have := norm_add_le (-negLogDerivL L.data s)
          (logDeriv (fun z => L.data.polarPolynomial.eval z) s)
        linarith
    _ ≤ (L.data.degree : ℝ) * C_Λ + 2 + Real.log (L.data.conductor : ℕ) +
          C_γ * (L.data.degree : ℝ) * Real.log (|t| + 2) := by linarith
    _ ≤ C_2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
        dsimp only [C_2]
        have : 0 ≤ (C_γ + (C_Λ + 2) / Real.log 2) * Real.log (L.data.conductor : ℕ) := by positivity
        nlinarith

/-- **Hadamard unit-band zero density bound**: there is an absolute constant `C_Z > 0` such that
for every `L : StandardLData`, `t : ℝ`, and finite set `S : Finset ℂ`,
`∑ ρ ∈ S, m_ρ / (1 + (t - ρ.im)^2) ≤ C_Z * (log N + deg * log(|t| + 2))`. -/
theorem exists_sum_zeroOrder_div_one_add_sq_le :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ (L : StandardLData) (t : ℝ) (S : Finset ℂ),
      ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) / (1 + (t - ρ.im) ^ 2) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
  obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_logDeriv_entireCompletion_two_le
  refine ⟨4 * C_2, by positivity, fun L t S => ?_⟩
  set s : ℂ := (2 : ℂ) + t * I
  have hs1 : 1 ≤ s.re := by simp [s]
  have hhad := L.hasFE.sum_divisor_entireCompletion_toNat_mul_re_one_div_sub_le_re_logDeriv
    L.hasMeromorphic L.orderLE_one L.nonvanishing_re_ge_one hs1 S
  have hre_le : (logDeriv L.data.entireCompletion s).re ≤
      C_2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) :=
    (Complex.re_le_norm _).trans (hC2 L t)
  have hterm_le : ∀ ρ ∈ S,
      (L.zeroOrder ρ : ℝ) / (1 + (t - ρ.im) ^ 2) ≤
        4 * ((L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re) := by
    intro ρ _
    by_cases h0 : L.zeroOrder ρ = 0
    · simp [h0]
    · have hρ_zero : L.data.entireCompletion ρ = 0 := (L.zeroOrder_ne_zero_iff ρ).mp h0
      have hstrip := L.re_mem_Ioo_of_zero hρ_zero
      have hre_sρ : (s - ρ).re = 2 - ρ.re := by simp [s]
      have him_sρ : (s - ρ).im = t - ρ.im := by simp [s]
      have hre_div : (1 / (s - ρ)).re = (2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
        rw [one_div, Complex.inv_re, Complex.normSq_apply, hre_sρ, him_sρ]
        ring
      rw [hre_div]
      have hnum : (1 : ℝ) ≤ 2 - ρ.re := by linarith [hstrip.2]
      have hsq : (2 - ρ.re) ^ 2 ≤ 4 := by nlinarith [hstrip.1, hstrip.2]
      have hden_pos : 0 < (2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2 := by positivity
      have h1 : (1 : ℝ) / (4 * (1 + (t - ρ.im) ^ 2)) ≤
          (2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      have hord_nn : (0 : ℝ) ≤ L.zeroOrder ρ := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 hord_nn
      calc (L.zeroOrder ρ : ℝ) / (1 + (t - ρ.im) ^ 2)
          = 4 * ((L.zeroOrder ρ : ℝ) * (1 / (4 * (1 + (t - ρ.im) ^ 2)))) := by field_simp
        _ ≤ 4 * ((L.zeroOrder ρ : ℝ) * ((2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2))) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
  calc ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) / (1 + (t - ρ.im) ^ 2)
      ≤ ∑ ρ ∈ S, 4 * ((L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re) := Finset.sum_le_sum hterm_le
    _ = 4 * ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re := by rw [Finset.mul_sum]
    _ ≤ 4 * (logDeriv L.data.entireCompletion s).re :=
        mul_le_mul_of_nonneg_left (by simpa [zeroOrder] using hhad) (by norm_num)
    _ ≤ 4 * (C_2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2))) :=
        mul_le_mul_of_nonneg_left hre_le (by norm_num)
    _ = _ := by ring

/-- Summability of `m_ρ / (1 + (t - ρ.im)^2)` over all zeros of `L.data.entireCompletion`,
with the same explicit upper bound. -/
theorem exists_tsum_zeroOrder_div_one_add_sq_le :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ (L : StandardLData) (t : ℝ),
      Summable (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ∧
      ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_sum_zeroOrder_div_one_add_sq_le
  refine ⟨C_Z, hCZ_pos, fun L t => ?_⟩
  have hfin : ∀ F : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      ∑ ρ ∈ F, (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
    intro F
    have hinj : Function.Injective (Subtype.val :
        (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℂ) :=
          Subtype.val_injective
    have hmap := hCZ L t (F.map ⟨Subtype.val, hinj⟩)
    simpa [Finset.sum_map] using hmap
  have hsum : Summable (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
    summable_of_sum_le (fun ρ => by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Finiteness of the set of zeros of `L.data.entireCompletion` in any bounded imaginary strip
`|Im ρ| ≤ T`. -/
theorem finite_zeros_im_le (L : StandardLData) (T : ℝ) :
    {ρ : ℂ | L.data.entireCompletion ρ = 0 ∧ |ρ.im| ≤ T}.Finite := by
  obtain ⟨C_Z, _, hCZ⟩ := exists_sum_zeroOrder_div_one_add_sq_le
  by_contra hinf
  have hT0 : 0 ≤ max T 0 := le_max_right T 0
  set B : ℝ := C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log 2)
  set N : ℕ := ⌈(1 + (max T 0) ^ 2) * (B + 1)⌉₊ + 1
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hlb : (N : ℝ) / (1 + (max T 0) ^ 2) ≤
      ∑ ρ ∈ F, (L.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2) := by
    have hterm : ∀ ρ ∈ F, (1 : ℝ) / (1 + (max T 0) ^ 2) ≤
        (L.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2) := by
      intro ρ hρ
      have hmem := hFsub hρ
      have hord1 : (1 : ℝ) ≤ L.zeroOrder ρ :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ((L.zeroOrder_ne_zero_iff ρ).mpr hmem.1))
      have him_sq : (0 - ρ.im) ^ 2 ≤ (max T 0) ^ 2 := by
        rw [zero_sub, neg_sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ρ.im, hmem.2, le_max_left T 0])
          (hmem.2.trans (le_max_left T 0))
      exact div_le_div₀ (by linarith) hord1 (by positivity) (by linarith)
    calc (N : ℝ) / (1 + (max T 0) ^ 2)
        = ∑ _ρ ∈ F, (1 : ℝ) / (1 + (max T 0) ^ 2) := by
          rw [Finset.sum_const, hFcard, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ ρ ∈ F, (L.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2) := Finset.sum_le_sum hterm
  have hub := hCZ L 0 F
  simp only [abs_zero, zero_add] at hub
  have hlt : B < (N : ℝ) / (1 + (max T 0) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hceil : (1 + (max T 0) ^ 2) * (B + 1) ≤ (⌈(1 + (max T 0) ^ 2) * (B + 1)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hN : (N : ℝ) = (⌈(1 + (max T 0) ^ 2) * (B + 1)⌉₊ : ℝ) + 1 := by simp [N]
    have hpos : 0 < 1 + (max T 0) ^ 2 := by positivity
    nlinarith
  linarith

/-- Finite set of nontrivial zeros of `L.data.entireCompletion` with `|Im ρ| ≤ T`. -/
noncomputable def zeroFinset (L : StandardLData) (T : ℝ) : Finset ℂ :=
  (L.finite_zeros_im_le T).toFinset

@[simp]
theorem mem_zeroFinset_iff (L : StandardLData) (T : ℝ) (ρ : ℂ) :
    ρ ∈ L.zeroFinset T ↔ L.data.entireCompletion ρ = 0 ∧ |ρ.im| ≤ T :=
  Set.Finite.mem_toFinset _

/-- Davenport subtraction identity for `logDeriv L.data.entireCompletion`:
`Λ₀'/Λ₀(s) - Λ₀'/Λ₀(z) = ∑' ρ, m_ρ * (1/(s - ρ) - 1/(z - ρ))` away from zeros. -/
theorem logDeriv_entireCompletion_sub_eq_tsum (L : StandardLData) {s z : ℂ}
    (hs : L.data.entireCompletion s ≠ 0) (hz : L.data.entireCompletion z ≠ 0) :
    logDeriv L.data.entireCompletion s - logDeriv L.data.entireCompletion z =
      ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ)) := by
  have hdiff := L.hasMeromorphic.differentiable_entireCompletion
  have h0 := L.entireCompletion_zero_ne_zero
  rw [L.orderLE_one.logDeriv_eq_add_tsum hdiff h0 hs,
    L.orderLE_one.logDeriv_eq_add_tsum hdiff h0 hz]
  have hs_sum := (L.orderLE_one.summable_norm_divisor_mul_one_div_sub_add_one_div hdiff
    (by norm_num) s).of_norm
  have hz_sum := (L.orderLE_one.summable_norm_divisor_mul_one_div_sub_add_one_div hdiff
    (by norm_num) z).of_norm
  rw [add_sub_add_left_eq_sub, ← hs_sum.tsum_sub hz_sum]
  congr 1; funext ρ
  simp only [zeroOrder]
  ring

/-- Uniform bound on `negLogDerivL L.data (-1/2 + t * I)` along the entire line `Re s = -1/2`. -/
theorem exists_norm_negLogDerivL_neg_half_le :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ (L : StandardLData) (t : ℝ),
      ‖negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        C_L * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
  obtain ⟨C_γ, hCγ_pos, hCγ⟩ := exists_norm_logDeriv_gammaFactor_le
  obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_logDeriv_entireCompletion_two_le
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  let C_L : ℝ := C_2 + 5 * C_Z + C_γ + 1 + 4 / Real.log 2
  refine ⟨C_L, by positivity, fun L t => ?_⟩
  set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + t * I
  set z : ℂ := (2 : ℂ) + t * I
  have hs_ne : L.data.entireCompletion s ≠ 0 :=
    L.entireCompletion_ne_zero_of_re_nonpos (by simp [s])
  have hz_ne : L.data.entireCompletion z ≠ 0 :=
    L.nonvanishing_re_ge_one z (by simp [z])
  have hsub := L.logDeriv_entireCompletion_sub_eq_tsum hs_ne hz_ne
  obtain ⟨hsum_Z, htsum_Z⟩ := hCZ L t
  have hterm_bd : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖ ≤
        5 * ((L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    by_cases h0 : L.zeroOrder ρ = 0
    · simp [h0]
    · have hstrip := L.re_mem_Ioo_of_zero ((L.zeroOrder_ne_zero_iff ρ).mp h0)
      have hsρ_ne : s - ρ ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [s] at this; linarith [hstrip.1]
      have hzρ_ne : z - ρ ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [z] at this; linarith [hstrip.2]
      have hfrac : 1 / (s - ρ) - 1 / (z - ρ) = (5 / 2 : ℂ) / ((s - ρ) * (z - ρ)) := by
        have hzs : z - s = (5 / 2 : ℂ) := by simp only [s, z]; push_cast; ring
        rw [← hzs]; field_simp [hsρ_ne, hzρ_ne]; ring
      rw [hfrac, norm_mul, Complex.norm_natCast, norm_div, norm_mul]
      have h52 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
        rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [h52]
      have hns : (1 / 2 : ℝ) * Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) ≤ ‖s - ρ‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre_s : (s - ρ).re = -1 / 2 - (ρ : ℂ).re := by simp [s]; ring
        have him_s : (s - ρ).im = t - (ρ : ℂ).im := by simp [s]
        rw [hre_s, him_s, ← sq, ← sq]
        calc (1 / 2 : ℝ) * Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2)
            = Real.sqrt ((1 / 4 : ℝ) * (1 + (t - (ρ : ℂ).im) ^ 2)) := by
              rw [Real.sqrt_mul (by norm_num)]
              have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [this]
          _ ≤ Real.sqrt ((-1 / 2 - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [hstrip.1])
      have hnz : Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) ≤ ‖z - ρ‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre_z : (z - ρ).re = 2 - (ρ : ℂ).re := by simp [z]
        have him_z : (z - ρ).im = t - (ρ : ℂ).im := by simp [z]
        rw [hre_z, him_z]
        exact Real.sqrt_le_sqrt (by nlinarith [hstrip.2])
      have hprod : (1 / 2 : ℝ) * (1 + (t - (ρ : ℂ).im) ^ 2) ≤ ‖s - ρ‖ * ‖z - ρ‖ := by
        calc (1 / 2 : ℝ) * (1 + (t - (ρ : ℂ).im) ^ 2)
            = ((1 / 2 : ℝ) * Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2)) *
                Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) := by
              rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
          _ ≤ ‖s - ρ‖ * ‖z - ρ‖ := mul_le_mul hns hnz (Real.sqrt_nonneg _) (norm_nonneg _)
      have hdiv_le : (5 / 2 : ℝ) / (‖s - ρ‖ * ‖z - ρ‖) ≤ 5 / (1 + (t - (ρ : ℂ).im) ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hsρ_ne) (norm_pos_iff.mpr hzρ_ne))
          (by positivity)]
        nlinarith
      calc (L.zeroOrder ρ : ℝ) * ((5 / 2 : ℝ) / (‖s - ρ‖ * ‖z - ρ‖))
          ≤ (L.zeroOrder ρ : ℝ) * (5 / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
        _ = _ := by ring
  have hdiff_bd : ‖logDeriv L.data.entireCompletion s - logDeriv L.data.entireCompletion z‖ ≤
      5 * C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) := by
    rw [hsub]
    have hsum_norm : Summable (fun ρ :
        (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_Z.mul_left 5)
    calc ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖
        ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            5 * ((L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
          Summable.tsum_le_tsum hterm_bd hsum_norm (hsum_Z.mul_left 5)
      _ = 5 * ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) := tsum_mul_left
      _ ≤ 5 * (C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| +
        2))) :=
          mul_le_mul_of_nonneg_left htsum_Z (by norm_num)
      _ = _ := by ring
  have hΛs_bd : ‖logDeriv L.data.entireCompletion s‖ ≤
      (C_2 + 5 * C_Z) * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| +
        2)) := by
    have h1 := norm_le_norm_sub_add (logDeriv L.data.entireCompletion s)
      (logDeriv L.data.entireCompletion z)
    have h2 := hC2 L t
    linarith
  -- Combine with polar polynomial, conductor log, and Gamma-factor bounds on `Re s = -1/2`.
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hre : s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2 := by simp [s]; norm_num
  have hns : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s]
    have h := Complex.abs_re_le_norm s
    rw [hs_re, abs_neg, abs_of_pos (by norm_num)] at h
    exact h
  have hns1 : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have hs1_re : (s - 1).re = -(3 / 2 : ℝ) := by simp [s]; norm_num
    have h := Complex.abs_re_le_norm (s - 1)
    rw [hs1_re, abs_neg, abs_of_pos (by norm_num)] at h
    exact h
  have hpol_bd : ‖logDeriv (fun w => L.data.polarPolynomial.eval w) s‖ ≤ 4 := by
    rw [L.logDeriv_polarPolynomial_eq hs0 hs1, norm_mul, Complex.norm_natCast]
    have hpo : (L.poleOrderAtOne : ℝ) ≤ 1 := by
      rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne, h]
    calc (L.poleOrderAtOne : ℝ) * ‖s⁻¹ + (s - 1)⁻¹‖
        ≤ 1 * (‖s‖⁻¹ + ‖s - 1‖⁻¹) :=
          mul_le_mul hpo (by simpa [norm_inv] using norm_add_le s⁻¹ (s -
            1)⁻¹) (norm_nonneg _) zero_le_one
      _ ≤ (1 / 2 : ℝ)⁻¹ + (3 / 2 : ℝ)⁻¹ := by
          rw [one_mul]; gcongr
      _ ≤ 4 := by norm_num
  have hgam_bd : ‖logDeriv L.data.gammaFactor s‖ ≤
      C_γ * (L.data.degree : ℝ) * Real.log (|t| + 2) := by
    have him : s.im = t := by simp [s]
    simpa [him] using hCγ L s hre (by linarith)
  have hcond_bd : ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ ≤
    Real.log (L.data.conductor : ℕ) := by
    have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Complex.norm_ofNat]
    linarith
  have hlog2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hdeg1 : (1 : ℝ) ≤ L.data.degree := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
  have h4_le : 4 ≤ (4 / Real.log 2) * ((L.data.degree : ℝ) * Real.log (|t| + 2)) := by
    have h1 : (1 : ℝ) ≤ (L.data.degree : ℝ) * (Real.log (|t| + 2) / Real.log 2) :=
      one_le_mul_of_one_le_of_one_le hdeg1 ((one_le_div (Real.log_pos (by norm_num))).mpr hlog2)
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ 4 * ((L.data.degree : ℝ) * (Real.log (|t| + 2) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  unfold negLogDerivL
  have htri : ‖-logDeriv L.data.entireCompletion s +
    logDeriv (fun w => L.data.polarPolynomial.eval w) s +
      (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s‖ ≤
      ‖logDeriv L.data.entireCompletion s‖ + ‖logDeriv (fun w => L.data.polarPolynomial.eval w) s‖ +
        ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ + ‖logDeriv L.data.gammaFactor s‖ := by
    have h1 := norm_add_le (-logDeriv L.data.entireCompletion s +
      logDeriv (fun w => L.data.polarPolynomial.eval w) s +
      (Real.log (L.data.conductor : ℕ) : ℂ) / 2) (logDeriv L.data.gammaFactor s)
    have h2 := norm_add_le (-logDeriv L.data.entireCompletion s +
      logDeriv (fun w => L.data.polarPolynomial.eval w) s)
      ((Real.log (L.data.conductor : ℕ) : ℂ) / 2)
    have h3 := norm_add_le (-logDeriv L.data.entireCompletion s)
      (logDeriv (fun w => L.data.polarPolynomial.eval w) s)
    rw [norm_neg] at h3
    linarith
  have hnn_logN : 0 ≤ Real.log (L.data.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hnn_logt : 0 ≤ (L.data.degree : ℝ) * Real.log (|t| + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (le_trans (Real.log_nonneg (by norm_num)) hlog2)
  have hnn_4l : 0 ≤ (4 / Real.log 2) * Real.log (L.data.conductor : ℕ) :=
    mul_nonneg (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le) hnn_logN
  have hnn_gN : 0 ≤ C_γ * Real.log (L.data.conductor : ℕ) := mul_nonneg hCγ_pos.le hnn_logN
  dsimp only [C_L]
  nlinarith

/-- Davenport pigeonhole step: for every `L : StandardLData` and `k ≥ 2`, produces `T ∈ [k, k+1]`
whose gap to every zero ordinate `±Im ρ` is at least `1 / (2 * (Z.card + 1))`. -/
private lemma exists_good_height_gap :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ (L : StandardLData) (k : ℕ), 2 ≤ k →
      let B : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log ((k : ℝ) + 3)
      let Z : Finset ℂ := (L.zeroFinset ((k : ℝ) + 2)).filter fun ρ => (k : ℝ) - 1 ≤ |ρ.im|
      ∃ T : ℝ, (k : ℝ) ≤ T ∧ T ≤ (k : ℝ) + 1 ∧
        (∑ ρ ∈ Z, (L.zeroOrder ρ : ℝ)) ≤ C_M * B ∧
        (Z.card : ℝ) ≤ C_M * B ∧
        ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          (1 : ℝ) / (2 * ((Z.card + 1 : ℕ) : ℝ)) ≤ |sgn * T - ρ.im| := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  let C_M : ℝ := 10 * C_Z
  refine ⟨C_M, by positivity, fun L k hk => ?_⟩
  set B : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log ((k : ℝ) + 3)
  set Z : Finset ℂ := (L.zeroFinset ((k : ℝ) + 2)).filter fun ρ => (k : ℝ) - 1 ≤ |ρ.im|
  have hZ_card : (∑ ρ ∈ Z, (L.zeroOrder ρ : ℝ)) ≤ C_M * B := by
    have hsplit : Z = (Z.filter fun ρ => 0 ≤ ρ.im) ∪ (Z.filter fun ρ => ρ.im < 0) := by
      ext ρ; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : 0 ≤ ρ.im
      · simp [h]
      · have hlt : ρ.im < 0 := lt_of_not_ge h; simp [h, hlt]
    have hdisj : Disjoint (Z.filter fun ρ => 0 ≤ ρ.im) (Z.filter fun ρ => ρ.im < 0) := by
      rw [Finset.disjoint_left]; intro ρ h1 h2
      simp only [Finset.mem_filter] at h1 h2; linarith
    rw [hsplit, Finset.sum_union hdisj]
    have hband : ∀ (S : Finset ℂ) (t₀ : ℝ),
        (∀ ρ ∈ S, L.data.entireCompletion ρ = 0 ∧ (t₀ - ρ.im) ^ 2 ≤ 4) →
        |t₀| ≤ (k : ℝ) + 1 →
        ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) ≤ 5 * C_Z * B := by
      intro S t₀ hS ht₀
      obtain ⟨hsum_t, htsum⟩ := hCZ L t₀
      have hterm : ∀ ρ ∈ S,
          (L.zeroOrder ρ : ℝ) ≤ 5 * ((L.zeroOrder ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)) := by
        intro ρ hρ
        have hsq : 1 + (t₀ - ρ.im) ^ 2 ≤ 5 := by linarith [(hS ρ hρ).2]
        have hord_nn : (0 : ℝ) ≤ L.zeroOrder ρ := Nat.cast_nonneg _
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
      calc ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ)
          ≤ ∑ ρ ∈ S, 5 * ((L.zeroOrder ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2)) := Finset.sum_le_sum hterm
        _ = 5 * ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2) := by rw [Finset.mul_sum]
        _ ≤ 5 * (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              (L.zeroOrder ρ : ℝ) / (1 + (t₀ - (ρ : ℂ).im) ^ 2)) := by
            gcongr
            let F : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
              S.attach.image fun x => ⟨x.1, L.mem_divisor_support_of_zero (hS x.1 x.2).1⟩
            have hle := hsum_t.sum_le_tsum F (fun _ _ => by positivity)
            refine le_trans (le_of_eq ?_) hle
            dsimp only [F]
            rw [Finset.sum_image]
            · exact (Finset.sum_attach S
                (fun ρ => (L.zeroOrder ρ : ℝ) / (1 + (t₀ - ρ.im) ^ 2))).symm
            · intro a _ b _ h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)
        _ ≤ 5 * (C_Z * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log (|t₀| + 2))) :=
            mul_le_mul_of_nonneg_left htsum (by norm_num)
        _ ≤ 5 * C_Z * B := by
            have hlog_le : Real.log (|t₀| + 2) ≤ Real.log ((k : ℝ) + 3) :=
              Real.log_le_log (by positivity) (by linarith)
            dsimp only [B]
            have := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg L.data.degree)
            nlinarith
    have hpos_part := hband (Z.filter fun ρ => 0 ≤ ρ.im) ((k : ℝ) + 1 / 2) (fun ρ hρ => by
      simp only [Finset.mem_filter, Z, mem_zeroFinset_iff] at hρ
      have hlo : (k : ℝ) - 1 ≤ ρ.im := by rw [← abs_of_nonneg hρ.2]; exact hρ.1.2
      have hhi : ρ.im ≤ (k : ℝ) + 2 := by rw [← abs_of_nonneg hρ.2]; exact hρ.1.1.2
      exact ⟨hρ.1.1.1, by nlinarith⟩) (by rw [abs_of_nonneg (by positivity)]; linarith)
    have hneg_part := hband (Z.filter fun ρ => ρ.im < 0) (-((k : ℝ) + 1 / 2)) (fun ρ hρ => by
      simp only [Finset.mem_filter, Z, mem_zeroFinset_iff] at hρ
      have habs : |ρ.im| = -ρ.im := abs_of_neg hρ.2
      have hlo : (k : ℝ) - 1 ≤ -ρ.im := by rw [← habs]; exact hρ.1.2
      have hhi : -ρ.im ≤ (k : ℝ) + 2 := by rw [← habs]; exact hρ.1.1.2
      exact ⟨hρ.1.1.1, by nlinarith⟩) (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
    dsimp only [C_M]
    linarith
  -- Pigeonhole: `Z.card ≤ ∑ ρ ∈ Z, zeroOrder ρ ≤ C_M * B`, so partitioning `[k, k + 1]` into
  -- `M := Z.card + 1` equal bins yields an empty bin whose midpoint `T` has gap `≥ 1 / (2 * M)`.
  have hcard_le : (Z.card : ℝ) ≤ C_M * B := by
    calc (Z.card : ℝ) = ∑ _ρ ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Z, (L.zeroOrder ρ : ℝ) := Finset.sum_le_sum fun ρ hρ => by
            simp only [Finset.mem_filter, Z, mem_zeroFinset_iff] at hρ
            exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ((L.zeroOrder_ne_zero_iff ρ).mpr hρ.1.1))
      _ ≤ C_M * B := hZ_card
  set M : ℕ := Z.card + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  -- Assign each `ρ ∈ Z` with `|ρ.im| ∈ [k, k + 1)` to bin `⌊(|ρ.im| - k) * M⌋₊ : Fin M`.
  let binOf (ρ : ℂ) : ℕ := ⌊(|ρ.im| - (k : ℝ)) * (M : ℝ)⌋₊
  have hexists_bin : ∃ j : Fin M, ∀ ρ ∈ Z, |ρ.im| < (k : ℝ) + (j.val : ℝ) / M ∨
      (k : ℝ) + ((j.val : ℝ) + 1) / M ≤ |ρ.im| := by
    let used : Finset (Fin M) :=
      (Z.filter fun ρ => (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (k : ℝ) + 1).attach.image
      fun ⟨ρ, hρ⟩ => ⟨binOf ρ, by
        simp only [Finset.mem_filter] at hρ
        have h1 : (|ρ.im| - (k : ℝ)) * (M : ℝ) < (M : ℝ) := by nlinarith
        exact (Nat.floor_lt (by nlinarith)).mpr h1⟩
    have hused_lt : used.card < Fintype.card (Fin M) := by
      calc used.card ≤ (Z.filter fun ρ => (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (k : ℝ) + 1).attach.card :=
            Finset.card_image_le
        _ ≤ Z.card := by rw [Finset.card_attach]; exact Finset.card_filter_le _ _
        _ < M := Nat.lt_succ_self _
        _ = Fintype.card (Fin M) := by simp
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ] at this
      omega
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_sdiff] at hj
    refine ⟨j, fun ρ hρ => ?_⟩
    by_contra hcon
    push Not at hcon
    have hlo : (k : ℝ) ≤ |ρ.im| := by
      have : (0 : ℝ) ≤ (j.val : ℝ) / M := by positivity
      linarith
    have hhi : |ρ.im| < (k : ℝ) + 1 := by
      have : ((j.val : ℝ) + 1) / M ≤ 1 := by
        rw [div_le_one hM_real]; exact_mod_cast j.isLt
      linarith
    have hbin_eq : binOf ρ = j.val := by
      apply Nat.floor_eq_iff (by nlinarith) |>.mpr
      constructor
      · have h1 : (j.val : ℝ) / M ≤ |ρ.im| - (k : ℝ) := by linarith
        rwa [div_le_iff₀ hM_real] at h1
      · have h2 : |ρ.im| - (k : ℝ) < ((j.val : ℝ) + 1) / M := by linarith
        rwa [lt_div_iff₀ hM_real] at h2
    apply hj.2
    refine Finset.mem_image.mpr ⟨⟨ρ, Finset.mem_filter.mpr ⟨hρ, hlo, hhi⟩⟩, Finset.mem_attach _ _,
      ?_⟩
    exact Fin.ext hbin_eq
  obtain ⟨j, hj⟩ := hexists_bin
  set T : ℝ := (k : ℝ) + ((j.val : ℝ) + 1 / 2) / M
  have hTk_lo : (k : ℝ) ≤ T := by
    have : (0 : ℝ) ≤ ((j.val : ℝ) + 1 / 2) / M := by positivity
    linarith
  have hTk_hi : T ≤ (k : ℝ) + 1 := by
    have h1 : (j.val : ℝ) + 1 / 2 ≤ M := by
      have : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
      linarith
    have : ((j.val : ℝ) + 1 / 2) / M ≤ 1 := (div_le_one hM_real).mpr h1
    linarith
  have hgap : ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → (1 : ℝ) / (2 * M) ≤ abs (T - |ρ.im|) := by
    intro ρ hρ
    by_cases hmem : ρ ∈ Z
    · rcases hj ρ hmem with hlt | hge
      · have : (1 : ℝ) / (2 * M) ≤ T - |ρ.im| := by
          dsimp only [T]
          have : ((j.val : ℝ) + 1 / 2) / M - (j.val : ℝ) / M = 1 / (2 * M) := by field_simp; ring
          linarith
        exact this.trans (le_abs_self _)
      · have : (1 : ℝ) / (2 * M) ≤ |ρ.im| - T := by
          dsimp only [T]
          have : ((j.val : ℝ) + 1) / M - ((j.val : ℝ) + 1 / 2) / M = 1 / (2 * M) := by
            field_simp; ring
          linarith
        rw [abs_sub_comm]; exact this.trans (le_abs_self _)
    · simp only [Z, Finset.mem_filter, mem_zeroFinset_iff, hρ, true_and, not_and_or, not_le] at hmem
      have h1 : (1 : ℝ) / (2 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM_pos]
      rcases hmem with hgt | hlt
      · have : (1 : ℝ) ≤ |ρ.im| - T := by linarith
        rw [abs_sub_comm]; linarith [le_abs_self (|ρ.im| - T)]
      · have : (1 : ℝ) ≤ T - |ρ.im| := by linarith
        linarith [le_abs_self (T - |ρ.im|)]
  have hgap_signed : ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      (1 : ℝ) / (2 * M) ≤ |sgn * T - ρ.im| := by
    intro ρ hρ sgn hsgn
    have h1 := hgap ρ hρ
    have hT_pos : 0 ≤ T := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have htri : abs (T - |ρ.im|) ≤ |sgn * T - ρ.im| := by
      have habs_s : |sgn * T| = T := by
        rw [abs_mul, abs_of_nonneg hT_pos]; rcases hsgn with rfl | rfl <;> simp
      simpa [habs_s] using abs_abs_sub_abs_le_abs_sub (sgn * T) ρ.im
    exact h1.trans htri
  exact ⟨T, hTk_lo, hTk_hi, hZ_card, hcard_le, hgap_signed⟩

/-- **Davenport pigeonhole horizontal line bound**: for every `L : StandardLData` and `k : ℕ`
with `k ≥ 2`, there exists a height `T ∈ [k, k + 1]` avoiding all zero ordinates `±Im ρ` such
that `‖negLogDerivL L.data (σ ± i T)‖ ≤ C_H * (log N + deg * log(T + 2))^2` uniformly for all
`σ ∈ [-1/2, 2]`. -/
theorem exists_good_height_and_bound :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (L : StandardLData) (k : ℕ), 2 ≤ k →
      ∃ T : ℝ, (k : ℝ) ≤ T ∧ T ≤ (k : ℝ) + 1 ∧
        (∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
        ∀ σ ∈ Set.Icc (-(1 / 2 : ℝ)) 2, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ‖negLogDerivL L.data ((σ : ℂ) + (sgn * T : ℝ) * I)‖ ≤
            C_H * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T +
              2)) ^ 2 := by
  obtain ⟨C_γ, hCγ_pos, hCγ⟩ := exists_norm_logDeriv_gammaFactor_le
  obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_logDeriv_entireCompletion_two_le
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  obtain ⟨C_M, hCM_pos, hgap_all⟩ := exists_good_height_gap
  let C_H : ℝ := 100 * C_M ^ 2 + (C_2 + 12 * C_Z + C_γ + 1 + 20 * C_M + 10) / Real.log 2 ^ 2
  refine ⟨C_H, by positivity, fun L k hk => ?_⟩
  set B : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log ((k : ℝ) + 3)
  set Z : Finset ℂ := (L.zeroFinset ((k : ℝ) + 2)).filter fun ρ => (k : ℝ) - 1 ≤ |ρ.im|
  set M : ℕ := Z.card + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hdeg1 : (1 : ℝ) ≤ L.data.degree := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
  have hlog2_le : Real.log 2 ≤ Real.log ((k : ℝ) + 3) :=
    Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ k by positivity])
  have hB_ge : Real.log 2 ≤ B := by
    have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    have hpos : 0 < Real.log ((k : ℝ) + 3) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2_le
    nlinarith
  obtain ⟨T, hTk_lo, hTk_hi, hZ_card, hcard_le, hgap_signed⟩ := hgap_all L k hk
  refine ⟨T, hTk_lo, hTk_hi, fun ρ hρ => ?_, fun σ hσ sgn hsgn => ?_⟩
  · constructor <;> intro heq
    · have := hgap_signed ρ hρ 1 (Or.inl rfl)
      rw [one_mul, heq, sub_self, abs_zero] at this
      have : (0 : ℝ) < 1 / (2 * M) := by positivity
      linarith
    · have := hgap_signed ρ hρ (-1) (Or.inr rfl)
      rw [neg_one_mul, heq, sub_self, abs_zero] at this
      have : (0 : ℝ) < 1 / (2 * M) := by positivity
      linarith
  · -- Bound `‖negLogDerivL L.data (σ + (sgn * T) * I)‖` via Davenport subtraction from `2 + ...`.
    set s : ℂ := (σ : ℂ) + (sgn * T : ℝ) * I
    set z : ℂ := (2 : ℂ) + (sgn * T : ℝ) * I
    have hs_ne : L.data.entireCompletion s ≠ 0 := by
      intro h0
      have := hgap_signed s h0 sgn hsgn
      have him : s.im = sgn * T := by simp [s]
      rw [him, sub_self, abs_zero] at this
      have : (0 : ℝ) < 1 / (2 * M) := by positivity
      linarith
    have hz_ne : L.data.entireCompletion z ≠ 0 := L.nonvanishing_re_ge_one z (by simp [z])
    have hsub := L.logDeriv_entireCompletion_sub_eq_tsum hs_ne hz_ne
    have habs_t : |sgn * T| = T := by
      have hT_nn : 0 ≤ T := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
      rw [abs_mul, abs_of_nonneg hT_nn]
      rcases hsgn with rfl | rfl <;> simp
    obtain ⟨hsum_Z, htsum_Z⟩ := hCZ L (sgn * T)
    have hB_T : Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2) ≥
      Real.log 2 := by
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl : Real.log 2 ≤ Real.log (T + 2) := Real.log_le_log (by norm_num) (by linarith)
      nlinarith
    set BT : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)
    have hB_le_2BT : B ≤ 2 * BT := by
      have hlog_comp : Real.log ((k : ℝ) + 3) ≤ 2 * Real.log (T + 2) := by
        have h1 : (k : ℝ) + 3 ≤ (T + 2) ^ 2 := by
          have : (2 : ℝ) ≤ T := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
          nlinarith
        calc Real.log ((k : ℝ) + 3) ≤ Real.log ((T + 2) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; norm_num
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      dsimp only [B, BT]
      have := mul_le_mul_of_nonneg_left hlog_comp (Nat.cast_nonneg L.data.degree)
      linarith
    -- Split the zero sum into `|sgn * T - ρ.im| < 1` (at most `Z`!) and `|sgn * T - ρ.im| ≥ 1`.
    have hterm_bd : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖ ≤
          (6 * ((L.zeroOrder ρ : ℝ) / (1 + (sgn * T - (ρ : ℂ).im) ^ 2))) +
          (if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0) := by
      intro ρ
      by_cases h0 : L.zeroOrder ρ = 0
      · simp [h0]
      · have hρ0 : L.data.entireCompletion ρ = 0 := (L.zeroOrder_ne_zero_iff ρ).mp h0
        have hstrip := L.re_mem_Ioo_of_zero hρ0
        have hsρ_ne : s - ρ ≠ 0 := by
          intro h
          have him : sgn * T - (ρ : ℂ).im = 0 := by
            have := congrArg Complex.im h
            simpa [s] using this
          have := hgap_signed ρ hρ0 sgn hsgn
          rw [sub_eq_zero.mp him, sub_self, abs_zero] at this
          have : (0 : ℝ) < 1 / (2 * M) := by positivity
          linarith
        have hzρ_ne : z - ρ ≠ 0 := by
          intro h
          have hre : 2 - (ρ : ℂ).re = 0 := by
            have := congrArg Complex.re h
            simpa [z] using this
          linarith [hstrip.2]
        by_cases hfar : 1 ≤ |sgn * T - (ρ : ℂ).im|
        · have hfrac : 1 / (s - ρ) - 1 / (z - ρ) = ((2 - σ : ℝ) : ℂ) / ((s - ρ) * (z - ρ)) := by
            have hzs : z - s = ((2 - σ : ℝ) : ℂ) := by simp only [s, z]; push_cast; ring
            field_simp [hsρ_ne, hzρ_ne]
            linear_combination hzs
          rw [hfrac, norm_mul, Complex.norm_natCast, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.2])]
          have hns : |sgn * T - (ρ : ℂ).im| ≤ ‖s - ρ‖ := by
            have := Complex.abs_im_le_norm (s - ρ); simpa [s] using this
          have hnz : |sgn * T - (ρ : ℂ).im| ≤ ‖z - ρ‖ := by
            have := Complex.abs_im_le_norm (z - ρ); simpa [z] using this
          have hsq_pos : 0 < (sgn * T - (ρ : ℂ).im) ^ 2 := by
            rw [← sq_abs]; exact sq_pos_of_pos (by linarith)
          have hprod : (sgn * T - (ρ : ℂ).im) ^ 2 ≤ ‖s - ρ‖ * ‖z - ρ‖ := by
            rw [← sq_abs, sq]; exact mul_le_mul hns hnz (by linarith) (norm_nonneg _)
          have h2σ : 2 - σ ≤ 3 := by linarith [hσ.1]
          have h1sq : 1 + (sgn * T - (ρ : ℂ).im) ^ 2 ≤ 2 * (sgn * T - (ρ : ℂ).im) ^ 2 := by
            have : (1 : ℝ) ≤ (sgn * T - (ρ : ℂ).im) ^ 2 := by
              rw [← sq_abs]; nlinarith
            linarith
          have hdiv : (2 - σ) / (‖s - ρ‖ * ‖z - ρ‖) ≤ 6 / (1 + (sgn * T - (ρ : ℂ).im) ^ 2) := by
            rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hsρ_ne) (norm_pos_iff.mpr hzρ_ne))
              (by positivity)]
            calc (2 - σ) * (1 + (sgn * T - (ρ : ℂ).im) ^ 2)
                ≤ 3 * (2 * (sgn * T - (ρ : ℂ).im) ^ 2) :=
                  mul_le_mul h2σ h1sq (by positivity) (by norm_num)
              _ = 6 * (sgn * T - (ρ : ℂ).im) ^ 2 := by ring
              _ ≤ 6 * (‖s - ρ‖ * ‖z - ρ‖) := mul_le_mul_of_nonneg_left hprod (by norm_num)
          have hnn_ite : (0 : ℝ) ≤
            if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0 := by
            split_ifs <;> positivity
          have hle := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (L.zeroOrder ρ))
          have hrearr : (L.zeroOrder ρ : ℝ) * (6 / (1 + (sgn * T - (ρ : ℂ).im) ^ 2)) =
              6 * ((L.zeroOrder ρ : ℝ) / (1 + (sgn * T - (ρ : ℂ).im) ^ 2)) := by ring
          exact (hle.trans_eq hrearr).trans (le_add_of_nonneg_right hnn_ite)
        · push Not at hfar
          have hmemZ : (ρ : ℂ) ∈ Z := by
            simp only [Z, Finset.mem_filter, mem_zeroFinset_iff]
            have h1 : abs (T - |(ρ : ℂ).im|) ≤ |sgn * T - (ρ : ℂ).im| :=
              by simpa [habs_t] using abs_abs_sub_abs_le_abs_sub (sgn * T) (ρ : ℂ).im
            have h2 : abs (T - |(ρ : ℂ).im|) < 1 := lt_of_le_of_lt h1 hfar
            rw [abs_lt] at h2
            exact ⟨⟨hρ0, by linarith⟩, by linarith⟩
          simp only [hmemZ, ↓reduceIte]
          have hns : (1 : ℝ) / (2 * M) ≤ ‖s - ρ‖ := by
            have h1 := hgap_signed ρ hρ0 sgn hsgn
            have h2 : |sgn * T - (ρ : ℂ).im| ≤ ‖s - ρ‖ := by
              simpa [s] using Complex.abs_im_le_norm (s - ρ)
            exact h1.trans h2
          have hnz : (1 : ℝ) ≤ ‖z - ρ‖ := by
            have h1 := Complex.abs_re_le_norm (z - ρ)
            simp only [z, sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero] at h1
            linarith [le_abs_self (2 - (ρ : ℂ).re), hstrip.2]
          have htri : ‖1 / (s - ρ) - 1 / (z - ρ)‖ ≤ 2 * (M : ℝ) + 1 := by
            calc ‖1 / (s - ρ) - 1 / (z - ρ)‖
                ≤ ‖1 / (s - ρ)‖ + ‖1 / (z - ρ)‖ := norm_sub_le _ _
              _ = ‖s - ρ‖⁻¹ + ‖z - ρ‖⁻¹ := by simp [one_div]
              _ ≤ ((1 : ℝ) / (2 * M))⁻¹ + 1⁻¹ :=
                  add_le_add (inv_anti₀ (by positivity) hns) (inv_anti₀ (by norm_num) hnz)
              _ = 2 * (M : ℝ) + 1 := by field_simp
          rw [norm_mul, Complex.norm_natCast]
          have h1 := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (L.zeroOrder ρ))
          have hnn : (0 : ℝ) ≤ 6 * ((L.zeroOrder ρ : ℝ) / (1 + (sgn * T - (ρ : ℂ).im) ^ 2)) := by
            positivity
          linarith
    have hsum_ite : Summable (fun ρ :
        (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0) := by
      refine summable_of_ne_finset_zero (s := Z.attach.image fun x =>
        ⟨x.1, L.mem_divisor_support_of_zero (by
          have h := x.2; simp only [Z, Finset.mem_filter, mem_zeroFinset_iff] at h; exact h.1.1)⟩)
        fun ρ hρ => ?_
      split_ifs with hZ
      · exfalso; apply hρ
        exact Finset.mem_image.mpr ⟨⟨ρ.1, hZ⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · rfl
    have htsum_ite : (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0) ≤
        (C_M * B) * (2 * (C_M * B + 1) + 1) := by
      let FZ : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
        Z.attach.image fun x =>
          ⟨x.1, L.mem_divisor_support_of_zero (by
            have h := x.2; simp only [Z, Finset.mem_filter, mem_zeroFinset_iff] at h; exact h.1.1)⟩
      rw [tsum_eq_sum (s := FZ) fun ρ hρ => by
        split_ifs with hZ
        · exfalso; exact hρ (Finset.mem_image.mpr ⟨⟨ρ.1, hZ⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩)
        · rfl]
      dsimp only [FZ]
      rw [Finset.sum_image]
      · have hsimp : ∑ x ∈ Z.attach,
            (if (x.1 : ℂ) ∈ Z then (L.zeroOrder x.1 : ℝ) * (2 * (M : ℝ) + 1) else 0) =
            (∑ ρ ∈ Z, (L.zeroOrder ρ : ℝ)) * (2 * (M : ℝ) + 1) := by
          rw [Finset.sum_mul, ← Finset.sum_attach Z]
          refine Finset.sum_congr rfl fun x _ => by simp [x.2]
        rw [hsimp]
        have hM_le : (M : ℝ) ≤ C_M * B + 1 := by
          simp only [M, Nat.cast_add, Nat.cast_one]; linarith
        have hB_nn : 0 ≤ B := le_trans (Real.log_nonneg (by norm_num)) hB_ge
        exact mul_le_mul hZ_card (by linarith) (by positivity) (mul_nonneg hCM_pos.le hB_nn)
      · intro a _ b _ h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)
    have hsum_dom := (hsum_Z.mul_left 6).add hsum_ite
    have hsum_norm : Summable (fun ρ :
        (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hsum_dom
    have hdiff_bd : ‖logDeriv L.data.entireCompletion s - logDeriv L.data.entireCompletion z‖ ≤
        6 * C_Z * BT + (C_M * B) * (2 * (C_M * B + 1) + 1) := by
      rw [hsub]
      calc ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              (L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖
          ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              ‖(L.zeroOrder ρ : ℂ) * (1 / (s - ρ) - 1 / (z - ρ))‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              (6 * ((L.zeroOrder ρ : ℝ) / (1 + (sgn * T - (ρ : ℂ).im) ^ 2)) +
              (if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0)) :=
            Summable.tsum_le_tsum hterm_bd hsum_norm hsum_dom
        _ = 6 * (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              (L.zeroOrder ρ : ℝ) / (1 + (sgn * T - (ρ : ℂ).im) ^ 2)) +
            (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
              if (ρ : ℂ) ∈ Z then (L.zeroOrder ρ : ℝ) * (2 * (M : ℝ) + 1) else 0) := by
            rw [(hsum_Z.mul_left 6).tsum_add hsum_ite, tsum_mul_left]
        _ ≤ 6 * (C_Z * BT) + (C_M * B) * (2 * (C_M * B + 1) + 1) := by
            rw [habs_t] at htsum_Z
            linarith [mul_le_mul_of_nonneg_left htsum_Z (by norm_num : (0 : ℝ) ≤ 6)]
        _ = _ := by ring
    have hΛs_bd : ‖logDeriv L.data.entireCompletion s‖ ≤
        (C_2 + 6 * C_Z) * BT + (C_M * B) * (2 * (C_M * B + 1) + 1) := by
      have h1 := norm_le_norm_sub_add (logDeriv L.data.entireCompletion s)
        (logDeriv L.data.entireCompletion z)
      have h2 : ‖logDeriv L.data.entireCompletion z‖ ≤ C_2 * BT := by
        simpa [z, habs_t, BT] using hC2 L (sgn * T)
      linarith
    -- Remaining terms on horizontal line `Im s = ±T` (`T ≥ 2`):
    have hns : (2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, habs_t] at this
      linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have hns1 : (2 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp only [s, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, one_im, sub_zero, habs_t] at this
      linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hns; norm_num at hns
    have hs1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hns1; norm_num at hns1
    have hpol_bd : ‖logDeriv (fun w => L.data.polarPolynomial.eval w) s‖ ≤ 2 := by
      rw [L.logDeriv_polarPolynomial_eq hs0 hs1, norm_mul, Complex.norm_natCast]
      have hpo : (L.poleOrderAtOne : ℝ) ≤ 1 := by
        rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne, h]
      calc (L.poleOrderAtOne : ℝ) * ‖s⁻¹ + (s - 1)⁻¹‖
          ≤ 1 * (‖s‖⁻¹ + ‖s - 1‖⁻¹) :=
            mul_le_mul hpo (by simpa [norm_inv] using norm_add_le s⁻¹ (s -
              1)⁻¹) (norm_nonneg _) zero_le_one
        _ ≤ 2⁻¹ + 2⁻¹ := by rw [one_mul]; gcongr
        _ ≤ 2 := by norm_num
    have hgam_bd : ‖logDeriv L.data.gammaFactor s‖ ≤ C_γ * BT := by
      have hs_re : s.re = σ := by simp [s]
      have hre_s : s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2 := by rw [hs_re]; exact hσ
      have h1 := hCγ L s hre_s (by linarith)
      have him_s : |s.im| = T := by simp [s, habs_t]
      rw [him_s] at h1
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      have hC_nn : 0 ≤ C_γ * Real.log (L.data.conductor : ℕ) := mul_nonneg hCγ_pos.le hnn
      dsimp only [BT]; linarith
    have hcond_bd : ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ ≤ BT := by
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      have hlog_pos : 0 ≤ (L.data.degree : ℝ) * Real.log (T + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Complex.norm_ofNat]
      dsimp only [BT]; linarith
    have hquad_B : (C_M * B) * (2 * (C_M * B + 1) + 1) ≤ 8 * C_M ^ 2 * BT ^ 2 + 6 * C_M * BT := by
      have hB_nn : 0 ≤ B := le_trans (Real.log_nonneg (by norm_num)) hB_ge
      have hBsq : B ^ 2 ≤ 4 * BT ^ 2 := by
        calc B ^ 2 = B * B := sq B
          _ ≤ (2 * BT) * (2 * BT) := mul_le_mul hB_le_2BT hB_le_2BT hB_nn (by linarith)
          _ = 4 * BT ^ 2 := by ring
      have h1 : 2 * C_M ^ 2 * B ^ 2 ≤ 8 * C_M ^ 2 * BT ^ 2 := by
        calc 2 * C_M ^ 2 * B ^ 2 ≤ 2 * C_M ^ 2 * (4 * BT ^ 2) :=
              mul_le_mul_of_nonneg_left hBsq (by positivity)
          _ = 8 * C_M ^ 2 * BT ^ 2 := by ring
      have h2 : 3 * C_M * B ≤ 6 * C_M * BT := by
        calc 3 * C_M * B ≤ 3 * C_M * (2 * BT) :=
              mul_le_mul_of_nonneg_left hB_le_2BT (by positivity)
          _ = 6 * C_M * BT := by ring
      linarith [show (C_M * B) * (2 * (C_M * B + 1) + 1) = 2 * C_M ^ 2 * B ^ 2 + 3 * C_M * B by
        ring]
    have hBT_nn : 0 ≤ BT := le_trans (Real.log_nonneg (by norm_num)) hB_T
    have hlin_to_quad : ∀ K : ℝ, 0 ≤ K → K * BT ≤ (K / Real.log 2) * BT ^ 2 := by
      intro K hK
      have h1 : (1 : ℝ) ≤ BT / Real.log 2 := (one_le_div (Real.log_pos (by norm_num))).mpr hB_T
      calc K * BT = K * BT * 1 := by ring
        _ ≤ K * BT * (BT / Real.log 2) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hBT_nn)
        _ = _ := by ring
    have hconst_to_quad : (2 : ℝ) ≤ (2 / Real.log 2 ^ 2) * BT ^ 2 := by
      have h1 : (1 : ℝ) ≤ (BT / Real.log 2) ^ 2 :=
        one_le_pow₀ ((one_le_div (Real.log_pos (by norm_num))).mpr hB_T)
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * (BT / Real.log 2) ^ 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = _ := by ring
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog2_sq_le : Real.log 2 ^ 2 ≤ Real.log 2 := by
      have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      calc Real.log 2 ^ 2 = Real.log 2 * Real.log 2 := sq _
        _ ≤ Real.log 2 * 1 := mul_le_mul_of_nonneg_left hlog2_le1 hpos.le
        _ = Real.log 2 := mul_one _
    have hinv_le : 1 / Real.log 2 ≤ 1 / Real.log 2 ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (Real.log_pos (by norm_num))) hlog2_sq_le
    unfold negLogDerivL
    have htri : ‖-logDeriv L.data.entireCompletion s +
        logDeriv (fun w => L.data.polarPolynomial.eval w) s +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s‖ ≤
        ‖logDeriv L.data.entireCompletion s‖ +
        ‖logDeriv (fun w => L.data.polarPolynomial.eval w) s‖ +
        ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ + ‖logDeriv L.data.gammaFactor s‖ := by
      have h1 := norm_add_le (-logDeriv L.data.entireCompletion s +
        logDeriv (fun w => L.data.polarPolynomial.eval w) s +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2) (logDeriv L.data.gammaFactor s)
      have h2 := norm_add_le (-logDeriv L.data.entireCompletion s +
        logDeriv (fun w => L.data.polarPolynomial.eval w) s)
        ((Real.log (L.data.conductor : ℕ) : ℂ) / 2)
      have h3 := norm_add_le (-logDeriv L.data.entireCompletion s)
        (logDeriv (fun w => L.data.polarPolynomial.eval w) s)
      rw [norm_neg] at h3
      linarith
    have hBT_sq_nn : 0 ≤ BT ^ 2 := sq_nonneg BT
    have hlin_sum := hlin_to_quad (C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) (by positivity)
    have hlin_boost : ((C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) / Real.log 2) * BT ^ 2 ≤
        ((C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) / Real.log 2 ^ 2) * BT ^ 2 := by
      have : (C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) / Real.log 2 ≤
          (C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) / Real.log 2 ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M)
      exact mul_le_mul_of_nonneg_right this hBT_sq_nn
    dsimp only [C_H]
    have hCM_boost : 8 * C_M ^ 2 * BT ^ 2 ≤ 100 * C_M ^ 2 * BT ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C_M)) hBT_sq_nn
    have hrem_nn : 0 ≤ ((6 * C_Z + 14 * C_M + 8) / Real.log 2 ^ 2) * BT ^ 2 := by positivity
    have hsum_id : ((C_2 + 6 * C_Z + C_γ + 1 + 6 * C_M) / Real.log 2 ^ 2) * BT ^ 2 +
        (2 / Real.log 2 ^ 2) * BT ^ 2 + ((6 * C_Z + 14 * C_M + 8) / Real.log 2 ^ 2) * BT ^ 2 =
        ((C_2 + 12 * C_Z + C_γ + 1 + 20 * C_M + 10) / Real.log 2 ^ 2) * BT ^ 2 := by ring
    linarith

end StandardLData

end Papers.arxiv_2202_07961

end
