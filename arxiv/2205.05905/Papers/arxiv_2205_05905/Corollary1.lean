module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2205_05905.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2205_05905.BinomialHarmonic

/-!
# Corollary 1: Alternating Binomial-Harmonic Identity (`arXiv:2205.05905v1`, §3, Part II)

This module completes the formalization under standard Lean axioms of Corollary 1
(`\label{mCorollary}`, `main.tex`, lines 291–372) in Arjun K. Rathie and John M. Campbell,
*Generalizations and variants of Knuth's old sum* (`arXiv:2205.05905v1`):

1. **Even-index case (`cor1_even_vanishing`)**: introduces the hypergeometric antiderivative
   `cor1EvenAntideriv`, reduces it to a finite polynomial on `(0, 1)`, differentiates it termwise,
   and applies the fundamental theorem of calculus on `(0, 1)` to evaluate the `₃F₂(2)` sum
   (`cor1_sq_sum_eval`) and deduce `∑_{k=0}^{2n} (-2)^k C(2n, k) H_k / (k + 1) = 0`.
2. **Odd-index case (`cor1_odd_case`)**: converts the even vanishing identity via
   `cor1_binomial_identity` into `cor1_odd_linear_relation`, evaluates the weighted log-derivative
   series (`cor1_odd_log_sum`), constructs the hypergeometric-plus-logarithm antiderivative
   `cor1OddAntideriv`, takes its boundary limits as `x → 0⁺` and `x → 1⁻` to prove
   `cor1_odd_truncated_eval`, and adds the final term to obtain `-O_{n+1} / (n + 1)`.
3. **Unified Corollary 1 (`corollary1_binomialHarmonicSum`, `corollary1_binomialHarmonicSum_real`)**
   and concrete rational witnesses (`corollary1_witness_two_three`).

## Main declarations

* `Papers.arxiv_2205_05905.cor1EvenAntideriv`,
  `Papers.arxiv_2205_05905.cor1EvenAntideriv_def`,
  `Papers.arxiv_2205_05905.cor1EvenAntideriv_apply`,
  `Papers.arxiv_2205_05905.cor1_even_antideriv`,
  `Papers.arxiv_2205_05905.hasDerivAt_cor1_even_antideriv`,
  `Papers.arxiv_2205_05905.cor1_sq_sum_eval`,
  `Papers.arxiv_2205_05905.cor1_even_vanishing`.
* `Papers.arxiv_2205_05905.cor1_odd_linear_relation`,
  `Papers.arxiv_2205_05905.cor1_odd_log_sum`,
  `Papers.arxiv_2205_05905.cor1OddAntideriv`,
  `Papers.arxiv_2205_05905.cor1OddAntideriv_def`,
  `Papers.arxiv_2205_05905.cor1OddAntideriv_apply`,
  `Papers.arxiv_2205_05905.cor1_odd_antideriv`,
  `Papers.arxiv_2205_05905.hasDerivAt_cor1_odd_antideriv`,
  `Papers.arxiv_2205_05905.cor1_odd_truncated_eval`,
  `Papers.arxiv_2205_05905.cor1_odd_case`.
* `Papers.arxiv_2205_05905.corollary1_binomialHarmonicSum`,
  `Papers.arxiv_2205_05905.corollary1_binomialHarmonicSum_real`,
  `Papers.arxiv_2205_05905.corollary1_witness_two_three`.

## Source correspondence

* `main.tex`, Corollary 1 (`\label{mCorollary}`, lines 291–372):
  `Papers.arxiv_2205_05905.cor1EvenAntideriv` through
  `Papers.arxiv_2205_05905.corollary1_binomialHarmonicSum_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05905

open Finset Filter Topology
open scoped Nat

/-! ### 1. Hypergeometric, Harmonic, and Log-Integral Helpers -/

private lemma mul_ascPochhammer_eval_add_one (k : ℕ) (a : ℝ) :
    a * (ascPochhammer ℝ k).eval (a + 1) = (ascPochhammer ℝ k).eval a * (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]
    push_cast
    ring

private lemma ascPochhammer_eval_pos_of_pos (k : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_one_real (k : ℕ) :
    (ascPochhammer ℝ k).eval 1 = (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma pow_mul_twoFone_one_succ_succ_two (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    t ^ (m + 1) * ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 2) t =
      ((m : ℝ) + 1) * (-Real.log (1 - t) - ∑ j ∈ range m, t ^ (j + 1) / ((j : ℝ) + 1)) := by
  have ht' : ‖t‖ < 1 := by simpa [Real.norm_eq_abs] using ht
  have hF := (hasSum_ordinaryHypergeometric (1 : ℝ) ((m : ℝ) + 1)
    ((m : ℝ) + 2) ht').mul_left (t ^ (m + 1))
  have hlog := ((hasSum_nat_add_iff' m).mpr (Real.hasSum_pow_div_log_of_abs_lt_one ht)).mul_left
    ((m : ℝ) + 1)
  have hterm :
      (fun k : ℕ ↦
          t ^ (m + 1) * (ordinaryHypergeometricCoefficient 1 ((m : ℝ) + 1)
            ((m : ℝ) + 2) k * t ^ k)) =
        fun k : ℕ ↦
          ((m : ℝ) + 1) * (t ^ (k + m + 1) / ((k + m : ℕ) + 1 : ℝ)) := by
    ext k
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_real]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk1 : (m : ℝ) + k + 1 ≠ 0 := by positivity
    have hp_ne : (ascPochhammer ℝ k).eval ((m : ℝ) + 2) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos k (by positivity)).ne'
    have hratio := mul_ascPochhammer_eval_add_one k ((m : ℝ) + 1)
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      show (m : ℝ) + 1 + (k : ℝ) = (m : ℝ) + k + 1 by ring] at hratio
    have hdiv : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) / (ascPochhammer ℝ k).eval ((m : ℝ) + 2) =
        ((m : ℝ) + 1) / ((m : ℝ) + k + 1) := by
      rw [div_eq_div_iff hp_ne hmk1]
      exact hratio.symm
    calc
      t ^ (m + 1) *
          ((k ! : ℝ)⁻¹ * (k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 1) *
            ((ascPochhammer ℝ k).eval ((m : ℝ) + 2))⁻¹ * t ^ k)
          = (t ^ (m + 1) * t ^ k) * ((k ! : ℝ)⁻¹ * (k ! : ℝ)) *
              ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) /
                (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) := by ring
      _ = t ^ (k + m + 1) * ((k ! : ℝ)⁻¹ * (k ! : ℝ)) *
              ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) /
                (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) := by
            rw [← pow_add, show m + 1 + k = k + m + 1 by omega]
      _ = t ^ (k + m + 1) * (((m : ℝ) + 1) / ((m : ℝ) + k + 1)) := by
            rw [inv_mul_cancel₀ hk_ne, mul_one, hdiv]
      _ = ((m : ℝ) + 1) * (t ^ (k + m + 1) / ((k + m : ℕ) + 1 : ℝ)) := by
            push_cast; ring
  have hlog' :
      HasSum (fun k : ℕ ↦ ((m : ℝ) + 1) * (t ^ (k + m + 1) / ((k + m : ℕ) + 1 : ℝ)))
        (((m : ℝ) + 1) * (-Real.log (1 - t) - ∑ j ∈ range m, t ^ (j + 1) / ((j : ℝ) + 1))) :=
    hlog.congr_fun fun k ↦ by simp only [Nat.cast_add]
  exact (hF.congr_fun fun k ↦ (congrFun hterm k).symm).unique hlog'

private lemma tendsto_one_sub_mul_log_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
  have h0 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self] at h0
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
  refine ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp h1).congr fun x ↦ ?_
  simp only [Function.comp_apply, Real.rpow_one, mul_comm]

private lemma sum_one_sub_neg_one_pow_div (n : ℕ) :
    ∑ j ∈ range (2 * n), ((1 : ℚ) - (-1 : ℚ) ^ (j + 1)) / ((j : ℚ) + 1) =
      2 * harmonic (2 * n) - harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
    have hpow1 : (-1 : ℚ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hpow2 : (-1 : ℚ) ^ (2 * n + 1 + 1) = 1 := by
      rw [pow_add, hpow1]; norm_num
    rw [hpow1, hpow2]
    push_cast
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hn1, h2n1]
    ring

private lemma sum_neg_one_pow_succ_div (n : ℕ) :
    ∑ j ∈ range (2 * n + 1), (-1 : ℚ) ^ (j + 1) / ((j : ℚ) + 1) =
      harmonic n - harmonic (2 * n) - ((2 * (n : ℚ) + 1))⁻¹ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ (2 * n + 1),
      harmonic_succ (2 * n), harmonic_succ n]
    have hpow1 : (-1 : ℚ) ^ (2 * n + 2) = 1 := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
    have hpow2 : (-1 : ℚ) ^ (2 * n + 2 + 1) = -1 := by
      rw [pow_add, hpow1]; norm_num
    rw [hpow1, hpow2]
    push_cast
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
    field_simp [hn1, h2n1, h2n3]
    ring

private lemma sum_range_one_div_eq_harmonic (m : ℕ) :
    ∑ j ∈ range m, (1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by rw [mem_Icc]; rw [mem_range] at hj; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, by rw [mem_Icc] at hk; rw [mem_range]; omega, by
      rw [mem_Icc] at hk; omega⟩)
    (fun j _ ↦ by
      simp only [one_pow, one_div, Rat.cast_inv]
      push_cast
      rfl)

private lemma intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x)) MeasureTheory.volume 0 1 := by
  have h :=
    ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
  simpa only [sub_self, sub_zero] using h

private lemma integral_neg_nat_mul_pow_mul_log_one_sub (k : ℕ) :
    ∫ x in (0 : ℝ)..1, -(k : ℝ) * x ^ (k - 1) * Real.log (1 - x) = (harmonic k : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    let G : ℝ → ℝ := fun x ↦
      (1 - x ^ (m + 1)) * Real.log (1 - x) + ∑ j ∈ range (m + 1), x ^ (j + 1) / ((j : ℝ) + 1)
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt G (-((m + 1 : ℕ) : ℝ) * x ^ ((m + 1) - 1) * Real.log (1 - x)) x := by
      intro x hx
      have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - x)⁻¹) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).log h1x_ne
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      have hpow : HasDerivAt (fun t : ℝ ↦ 1 - t ^ (m + 1)) (-((m : ℝ) + 1) * x ^ m) x := by
        refine ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow (m + 1) x)).congr_deriv ?_
        push_cast
        ring
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ range (m + 1), t ^ (j + 1) / ((j : ℝ) + 1))
          (∑ j ∈ range (m + 1), x ^ j) x := by
        have hs := HasDerivAt.fun_sum (u := range (m + 1)) fun j _ ↦
          (hasDerivAt_pow (j + 1) x).div_const ((j : ℝ) + 1)
        refine hs.congr_deriv ?_
        refine sum_congr rfl fun j _ ↦ ?_
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hj1]
      have hgeom : (∑ j ∈ range (m + 1), x ^ j) * (1 - x) = 1 - x ^ (m + 1) := by
        linear_combination -geom_sum_mul x (m + 1)
      refine ((hpow.fun_mul hlog).fun_add hsum).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.cast_succ]
      calc
        -((m : ℝ) + 1) * x ^ m * Real.log (1 - x) + (1 - x ^ (m + 1)) * -(1 - x)⁻¹ +
            ∑ j ∈ range (m + 1), x ^ j
            = -((m : ℝ) + 1) * x ^ m * Real.log (1 - x) +
                ((∑ j ∈ range (m + 1), x ^ j) * (1 - x) * -(1 - x)⁻¹ +
                  ∑ j ∈ range (m + 1), x ^ j) := by rw [hgeom]; ring
        _ = -((m : ℝ) + 1) * x ^ m * Real.log (1 - x) := by
              rw [mul_neg, mul_inv_cancel_right₀ h1x_ne, neg_add_cancel, add_zero]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ -((m + 1 : ℕ) : ℝ) * x ^ ((m + 1) - 1) * Real.log (1 - x))
        MeasureTheory.volume 0 1 := by
      have hcont : ContinuousOn (fun x : ℝ ↦ -((m + 1 : ℕ) : ℝ) * x ^ ((m + 1) - 1))
          (Set.uIcc 0 1) := by fun_prop
      simpa [mul_assoc] using intervalIntegrable_log_one_sub.continuousOn_mul hcont
    have h0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt G 0 := by
        have h1 : (1 - (0 : ℝ)) ≠ 0 := by norm_num
        fun_prop (disch := exact h1)
      have hG0 : G 0 = 0 := by simp [G]
      have ht : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hG0] at ht
    have h1 : Tendsto G (𝓝[<] 1) (𝓝 (harmonic (m + 1) : ℝ)) := by
      have hpoly : Tendsto (fun x : ℝ ↦ ∑ j ∈ range (m + 1), x ^ (j + 1) / ((j : ℝ) + 1))
          (𝓝[<] 1) (𝓝 (harmonic (m + 1) : ℝ)) := by
        have hc : Continuous (fun x : ℝ ↦ ∑ j ∈ range (m + 1), x ^ (j + 1) / ((j : ℝ) + 1)) := by
          fun_prop
        rw [← sum_range_one_div_eq_harmonic (m + 1)]
        exact (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      have hlog : Tendsto (fun x : ℝ ↦ (1 - x ^ (m + 1)) * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
        have hfun : (fun x : ℝ ↦ (1 - x ^ (m + 1)) * Real.log (1 - x)) =
            fun x : ℝ ↦ (∑ j ∈ range (m + 1), x ^ j) * ((1 - x) * Real.log (1 - x)) := by
          ext x
          have hgeom : (∑ j ∈ range (m + 1), x ^ j) * (1 - x) = 1 - x ^ (m + 1) := by
            linear_combination -geom_sum_mul x (m + 1)
          rw [← mul_assoc, hgeom]
        rw [hfun]
        have hs : Tendsto (fun x : ℝ ↦ ∑ j ∈ range (m + 1), x ^ j) (𝓝[<] 1)
            (𝓝 ((m : ℝ) + 1)) := by
          have hc : Continuous (fun x : ℝ ↦ ∑ j ∈ range (m + 1), x ^ j) := by fun_prop
          have hev : (∑ j ∈ range (m + 1), (1 : ℝ) ^ j) = (m : ℝ) + 1 := by simp
          rw [← hev]
          exact (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hs.mul tendsto_one_sub_mul_log_nhdsLT_one
      simpa [G] using hlog.add hpoly
    simpa only [sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hint h0 h1

/-! ### 2. Even-Index Case of Corollary 1 (`main.tex`, lines 322–335) -/

/-- Antiderivative appearing in the even-degree proof of Corollary 1 (`main.tex`, lines
322–330). -/
noncomputable def cor1EvenAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
    ((1 - 2 * x) ^ (2 * n + 1) *
        ordinaryHypergeometric 1 (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) (1 - 2 * x) -
      (1 - 2 * x) ^ (2 * n + 1) + 2 * (n : ℝ) * Real.log x + Real.log x)

/-- Function-level definitional expansion of `cor1EvenAntideriv`. -/
theorem cor1EvenAntideriv_def (n : ℕ) :
    cor1EvenAntideriv n = fun x : ℝ ↦
      1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
        ((1 - 2 * x) ^ (2 * n + 1) *
            ordinaryHypergeometric 1 (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) (1 - 2 * x) -
          (1 - 2 * x) ^ (2 * n + 1) + 2 * (n : ℝ) * Real.log x + Real.log x) := by
  rfl

/-- Pointwise evaluation of `cor1EvenAntideriv`. -/
@[simp, grind =]
theorem cor1EvenAntideriv_apply (n : ℕ) (x : ℝ) :
    cor1EvenAntideriv n x =
      1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
        ((1 - 2 * x) ^ (2 * n + 1) *
            ordinaryHypergeometric 1 (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) (1 - 2 * x) -
          (1 - 2 * x) ^ (2 * n + 1) + 2 * (n : ℝ) * Real.log x + Real.log x) := by
  rfl

/-- Closed polynomial-plus-constant expression for `cor1EvenAntideriv n x` on `(0, 1)`. -/
theorem cor1_even_antideriv (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cor1EvenAntideriv n x =
      1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
        (-(2 * (n : ℝ) + 1) * Real.log 2 -
          (2 * (n : ℝ) + 1) *
            ∑ j ∈ range (2 * n), (1 - 2 * x) ^ (j + 1) / ((j : ℝ) + 1) -
          (1 - 2 * x) ^ (2 * n + 1)) := by
  have ht : |1 - 2 * x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hF := pow_mul_twoFone_one_succ_succ_two (2 * n) ht
  push_cast at hF
  have hlog : Real.log (1 - (1 - 2 * x)) = Real.log 2 + Real.log x := by
    rw [show 1 - (1 - 2 * x) = 2 * x by ring]
    exact Real.log_mul (by norm_num) hx.1.ne'
  rw [cor1EvenAntideriv_apply, hF, hlog]
  ring

/-- Derivative of `cor1EvenAntideriv n` on `(0, 1)` (`main.tex`, lines 320–330). -/
theorem hasDerivAt_cor1_even_antideriv (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cor1EvenAntideriv n)
      ((2 * x * (1 - 2 * x) ^ (2 * n) - (1 - 2 * x) ^ (2 * n) + 1) /
        (2 * (2 * (n : ℝ) + 1) * x)) x := by
  let P : ℝ → ℝ := fun u ↦
    1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
      (-(2 * (n : ℝ) + 1) * Real.log 2 -
        (2 * (n : ℝ) + 1) *
          ∑ j ∈ range (2 * n), (1 - 2 * u) ^ (j + 1) / ((j : ℝ) + 1) -
        (1 - 2 * u) ^ (2 * n + 1))
  have hev : cor1EvenAntideriv n =ᶠ[𝓝 x] P := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu using cor1_even_antideriv n hu
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    ring
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ range (2 * n), (1 - 2 * u) ^ (j + 1) / ((j : ℝ) + 1))
      (-2 * ∑ j ∈ range (2 * n), (1 - 2 * x) ^ j) x := by
    have hs := HasDerivAt.fun_sum (u := range (2 * n)) fun j _ ↦
      (((hasDerivAt_pow (j + 1) (1 - 2 * x)).comp x hlin).div_const ((j : ℝ) + 1))
    refine hs.congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hj1]
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - 2 * u) ^ (2 * n + 1))
      (-2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n)) x := by
    have h := (hasDerivAt_pow (2 * n + 1) (1 - 2 * x)).comp x hlin
    refine h.congr_deriv ?_
    push_cast
    ring
  have hP : HasDerivAt P
      (1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
        (-(2 * (n : ℝ) + 1) * (-2 * ∑ j ∈ range (2 * n), (1 - 2 * x) ^ j) -
          (-2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n)))) x := by
    have hP0 := (((hasDerivAt_const x (-(2 * (n : ℝ) + 1) * Real.log 2)).fun_sub
      (hsum.const_mul (2 * (n : ℝ) + 1))).fun_sub hpow).const_mul
        (1 / (2 * (2 * (n : ℝ) + 1) ^ 2))
    refine hP0.congr_deriv ?_
    ring
  refine (hP.congr_of_eventuallyEq hev).congr_deriv ?_
  have hgeom : (∑ j ∈ range (2 * n), (1 - 2 * x) ^ j) * (2 * x) = 1 - (1 - 2 * x) ^ (2 * n) := by
    have h := congrArg Neg.neg (geom_sum_mul (1 - 2 * x) (2 * n))
    simpa [show -((1 - 2 * x) - 1) = 2 * x by ring] using h
  have hx0 : x ≠ 0 := hx.1.ne'
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hx0, h2n1]
  linear_combination hgeom

/-- Exact rational evaluation of the `₃F₂(2)` sum in Corollary 1 (`main.tex`, lines 310–331). -/
theorem cor1_sq_sum_eval (n : ℕ) :
    ∑ k ∈ range (2 * n + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * 4 ^ k / ((k : ℚ) + 1) ^ 2 =
      (2 * harmonic (2 * n) - harmonic n) / (2 * (2 * (n : ℚ) + 1)) +
        1 / (2 * (n : ℚ) + 1) ^ 2 := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  let f : ℝ → ℝ := fun x ↦
    ∑ k ∈ range (2 * n + 1), (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k /
      ((k : ℝ) + 1)
  let P : ℝ → ℝ := fun u ↦
    1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
      (-(2 * (n : ℝ) + 1) * Real.log 2 -
        (2 * (n : ℝ) + 1) *
          ∑ j ∈ range (2 * n), (1 - 2 * u) ^ (j + 1) / ((j : ℝ) + 1) -
        (1 - 2 * u) ^ (2 * n + 1))
  have hf_int : ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ range (2 * n + 1),
        (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k / ((k : ℝ) + 1) ^ 2 := by
    have hterm_int : ∀ k ∈ range (2 * n + 1),
        IntervalIntegrable (fun x : ℝ ↦
          (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k / ((k : ℝ) + 1))
          MeasureTheory.volume 0 1 := fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hterm_int]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (fun x : ℝ ↦ (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k /
          ((k : ℝ) + 1)) =
        fun x : ℝ ↦ ((-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k / ((k : ℝ) + 1)) * x ^ k
        by ext x; ring,
      intervalIntegral.integral_const_mul, integral_pow]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    field_simp [hk1]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (cor1EvenAntideriv n) (f x) x := fun x hx ↦ by
    rw [show f x = (2 * x * (1 - 2 * x) ^ (2 * n) - (1 - 2 * x) ^ (2 * n) + 1) /
        (2 * (2 * (n : ℝ) + 1) * x) from cor1_generating_sum n hx.1.ne']
    exact hasDerivAt_cor1_even_antideriv n hx
  have hf_cont : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous f).intervalIntegrable 0 1
  have hP_cont : Continuous P := by fun_prop
  have h0 : Tendsto (cor1EvenAntideriv n) (𝓝[>] 0) (𝓝 (P 0)) := by
    have hP0 : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) :=
      (hP_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hP0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (cor1_even_antideriv n hx).symm
  have h1 : Tendsto (cor1EvenAntideriv n) (𝓝[<] 1) (𝓝 (P 1)) := by
    have hP1 : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
      (hP_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    refine hP1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact (cor1_even_antideriv n hx).symm
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hf_cont h0 h1
  rw [hf_int] at hftc
  rw [hftc]
  have hsum :
      (∑ j ∈ range (2 * n), (1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) -
          ∑ j ∈ range (2 * n), (-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) =
        2 * (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
    have hq := congrArg ((↑) : ℚ → ℝ) (sum_one_sub_neg_one_pow_div n)
    push_cast at hq
    rw [← sum_sub_distrib, ← hq]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sub_div, one_pow]
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [P]
  have hPdiff :
      1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
          (-(2 * (n : ℝ) + 1) * Real.log 2 -
            (2 * (n : ℝ) + 1) * ∑ j ∈ range (2 * n), (1 - 2 * (1 : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) -
            (1 - 2 * (1 : ℝ)) ^ (2 * n + 1)) -
        1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
          (-(2 * (n : ℝ) + 1) * Real.log 2 -
            (2 * (n : ℝ) + 1) * ∑ j ∈ range (2 * n), (1 - 2 * (0 : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) -
            (1 - 2 * (0 : ℝ)) ^ (2 * n + 1)) =
        1 / (2 * (2 * (n : ℝ) + 1) ^ 2) *
          ((2 * (n : ℝ) + 1) *
              ((∑ j ∈ range (2 * n), (1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) -
                ∑ j ∈ range (2 * n), (-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) +
            2) := by
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, show (1 - 2 * (0 : ℝ)) = 1 by norm_num, hodd,
      one_pow]
    ring
  rw [hPdiff, hsum]
  field_simp [h2n1]

/-- Even-index case of Corollary 1 (`main.tex`, lines 331–335):
`∑_{k=0}^{2n} (-2)^k * C(2n, k) * H_k / (k + 1) = 0`. -/
theorem cor1_even_vanishing (n : ℕ) :
    ∑ k ∈ range (2 * n + 1),
        (-2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) = 0 := by
  have h1 := cor1_deriv_prop1_at_half n
  rw [cor1_sq_sum_eval n, harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n] at h1
  have hsum_eq :
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * 4 ^ k * harmonic k / ((k : ℚ) + 1) =
        ∑ k ∈ range (2 * n + 1),
          (-2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 / 2 : ℚ) ^ k * (4 : ℚ) ^ k = (-2 : ℚ) ^ k := by
      rw [← mul_pow]; congr 1; norm_num
    linear_combination ((2 * n).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) * hpow
  rw [hsum_eq] at h1
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast at h1
  have hlhs :
      -4 * ((2 * harmonic (2 * n) - harmonic n) / (2 * (2 * (n : ℚ) + 1)) +
          1 / (2 * (n : ℚ) + 1) ^ 2) =
        -2 * (2 * harmonic (2 * n) - harmonic n) / (2 * (n : ℚ) + 1) -
          4 / (2 * (n : ℚ) + 1) ^ 2 := by
    field_simp [h2n1]; ring
  have hrhs :
      2 * (harmonic n + ((n : ℚ) + 1)⁻¹ -
          2 * (harmonic (2 * n) + (2 * (n : ℚ) + 1)⁻¹ + (2 * (n : ℚ) + 1 + 1)⁻¹)) /
          (2 * (n : ℚ) + 1) =
        -2 * (2 * harmonic (2 * n) - harmonic n) / (2 * (n : ℚ) + 1) -
          4 / (2 * (n : ℚ) + 1) ^ 2 := by
    field_simp [hn1, h2n1]; ring
  rw [hlhs, hrhs] at h1
  linarith

/-! ### 3. Odd-Index Case and Unified Corollary 1 (`main.tex`, lines 336–372) -/

/-- Reduction of the truncated odd-degree harmonic sum (`main.tex`, lines 339–343). -/
theorem cor1_odd_linear_relation (n : ℕ) :
    ∑ k ∈ range (2 * n + 1),
        (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) =
      (∑ k ∈ range (2 * n + 1),
        (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k) / (2 * ((n : ℚ) + 1)) := by
  have hev := congrArg (· * (2 * (n : ℚ) + 1)) (cor1_even_vanishing n)
  rw [zero_mul, sum_mul] at hev
  have hrew :
      (∑ k ∈ range (2 * n + 1),
          (-2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) *
            (2 * (n : ℚ) + 1)) =
        2 * ((n : ℚ) + 1) *
            (∑ k ∈ range (2 * n + 1),
              (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k / ((k : ℚ) + 1)) -
          ∑ k ∈ range (2 * n + 1), (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    rw [← cor1_binomial_identity n k]
    field_simp [hk1, h2n1]
    ring
  rw [hrew] at hev
  have hn1 : 2 * ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hn1]
  linear_combination hev

/-- Log-series summation identity in the odd case of Corollary 1 (`main.tex`, lines 344–347). -/
theorem cor1_odd_log_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (2 * n + 1),
        ((2 * n + 1).choose k : ℝ) * (-(k : ℝ) * x ^ (k - 1) * Real.log (1 - x)) *
          (-2 : ℝ) ^ k * (-1) =
      -(-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) * Real.log (1 - x) -
        2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n) * Real.log (1 - x) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, neg_zero, zero_mul, mul_zero, add_zero]
  have hsum :
      ∑ k ∈ range (2 * n),
          ((2 * n + 1).choose (k + 1) : ℝ) *
              (-((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) * Real.log (1 - x)) *
            (-2 : ℝ) ^ (k + 1) * (-1) =
        -2 * (2 * (n : ℝ) + 1) * Real.log (1 - x) *
          ∑ k ∈ range (2 * n), ((2 * n).choose k : ℝ) * (-2 * x) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hchoose : ((2 * n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (2 * (n : ℝ) + 1) * ((2 * n).choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (2 * n) k).symm
    rw [Nat.add_sub_cancel, pow_succ (-2 : ℝ), mul_pow, Nat.cast_succ]
    linear_combination (-2 : ℝ) * (-2 : ℝ) ^ k * x ^ k * Real.log (1 - x) * hchoose
  have hbin :
      ∑ k ∈ range (2 * n), ((2 * n).choose k : ℝ) * (-2 * x) ^ k =
        (1 - 2 * x) ^ (2 * n) - (-2 : ℝ) ^ (2 * n) * x ^ (2 * n) := by
    have h := add_pow (-2 * x) (1 : ℝ) (2 * n)
    rw [show (-2 * x : ℝ) + 1 = 1 - 2 * x by ring, sum_range_succ, Nat.choose_self] at h
    simp only [one_pow, mul_one, Nat.sub_self, pow_zero, Nat.cast_one] at h
    simp only [mul_comm ((-2 * x) ^ _) (((2 * n).choose _) : ℝ)] at h
    rw [mul_pow] at h
    linear_combination -h
  rw [hsum, hbin, pow_succ (-2 : ℝ)]
  ring

/-- Antiderivative appearing in the odd-degree proof of Corollary 1 (`main.tex`, lines
348–365). -/
noncomputable def cor1OddAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  -(1 / (2 * ((n : ℝ) + 1))) *
    ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 2) *
        ordinaryHypergeometric 1 (2 * ((n : ℝ) + 1)) (2 * (n : ℝ) + 3) x +
      (1 - 2 * x) ^ (2 * (n + 1)) *
        ordinaryHypergeometric 1 (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 3) (2 * x - 1) +
      2 * ((n : ℝ) + 1) *
        ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 1) + 2 * x * (1 - 2 * x) ^ (2 * n) -
          (1 - 2 * x) ^ (2 * n)) * Real.log (1 - x))

/-- Function-level definitional expansion of `cor1OddAntideriv`. -/
theorem cor1OddAntideriv_def (n : ℕ) :
    cor1OddAntideriv n = fun x : ℝ ↦
      -(1 / (2 * ((n : ℝ) + 1))) *
        ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 2) *
            ordinaryHypergeometric 1 (2 * ((n : ℝ) + 1)) (2 * (n : ℝ) + 3) x +
          (1 - 2 * x) ^ (2 * (n + 1)) *
            ordinaryHypergeometric 1 (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 3) (2 * x - 1) +
          2 * ((n : ℝ) + 1) *
            ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 1) + 2 * x * (1 - 2 * x) ^ (2 * n) -
              (1 - 2 * x) ^ (2 * n)) * Real.log (1 - x)) := by
  rfl

/-- Pointwise evaluation of `cor1OddAntideriv`. -/
@[simp, grind =]
theorem cor1OddAntideriv_apply (n : ℕ) (x : ℝ) :
    cor1OddAntideriv n x =
      -(1 / (2 * ((n : ℝ) + 1))) *
        ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 2) *
            ordinaryHypergeometric 1 (2 * ((n : ℝ) + 1)) (2 * (n : ℝ) + 3) x +
          (1 - 2 * x) ^ (2 * (n + 1)) *
            ordinaryHypergeometric 1 (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 3) (2 * x - 1) +
          2 * ((n : ℝ) + 1) *
            ((-2 : ℝ) ^ (2 * n + 1) * x ^ (2 * n + 1) + 2 * x * (1 - 2 * x) ^ (2 * n) -
              (1 - 2 * x) ^ (2 * n)) * Real.log (1 - x)) := by
  rfl

/-- Elementary expression for `cor1OddAntideriv n x` on `(0, 1)`. -/
theorem cor1_odd_antideriv (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cor1OddAntideriv n x =
      (-2 : ℝ) ^ (2 * n + 1) * ∑ j ∈ range (2 * n + 1), x ^ (j + 1) / ((j : ℝ) + 1) +
        Real.log 2 + ∑ j ∈ range (2 * n + 1), (2 * x - 1) ^ (j + 1) / ((j : ℝ) + 1) -
        ((-2 : ℝ) ^ (2 * n + 1) * (x ^ (2 * n + 1) - 1) -
          ((1 - 2 * x) ^ (2 * n + 1) + 1)) * Real.log (1 - x) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy_abs : |2 * x - 1| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFx := pow_mul_twoFone_one_succ_succ_two (2 * n + 1) hx_abs
  have hFy := pow_mul_twoFone_one_succ_succ_two (2 * n + 1) hy_abs
  push_cast at hFx hFy
  have hev : (1 - 2 * x) ^ (2 * (n + 1)) = (2 * x - 1) ^ (2 * n + 1 + 1) := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, show (1 - 2 * x : ℝ) = -(2 * x - 1) by ring,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, neg_pow,
      Even.neg_one_pow (even_two_mul (n + 1)), one_mul]
  have hlog : Real.log (1 - (2 * x - 1)) = Real.log 2 + Real.log (1 - x) := by
    rw [show 1 - (2 * x - 1) = 2 * (1 - x) by ring]
    exact Real.log_mul (by norm_num) (sub_ne_zero.mpr hx.2.ne')
  have hn1 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [cor1OddAntideriv_apply, hev, show 2 * n + 2 = 2 * n + 1 + 1 by omega,
    show 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 1 + 1 by ring,
    show 2 * (n : ℝ) + 3 = 2 * (n : ℝ) + 1 + 2 by ring,
    show 2 * (n : ℝ) + 2 = 2 * (n : ℝ) + 1 + 1 by ring,
    mul_assoc ((-2 : ℝ) ^ (2 * n + 1)), hFx, hFy, hlog, pow_succ (1 - 2 * x)]
  field_simp [hn1]
  ring

/-- Derivative of `cor1OddAntideriv n` on `(0, 1)` (`main.tex`, lines 347–365). -/
theorem hasDerivAt_cor1_odd_antideriv (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cor1OddAntideriv n)
      (-(-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) * Real.log (1 - x) -
        2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n) * Real.log (1 - x)) x := by
  let Q : ℝ → ℝ := fun u ↦
    (-2 : ℝ) ^ (2 * n + 1) * ∑ j ∈ range (2 * n + 1), u ^ (j + 1) / ((j : ℝ) + 1) +
      Real.log 2 + ∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ (j + 1) / ((j : ℝ) + 1) -
      ((-2 : ℝ) ^ (2 * n + 1) * (u ^ (2 * n + 1) - 1) -
        ((1 - 2 * u) ^ (2 * n + 1) + 1)) * Real.log (1 - u)
  have hev : cor1OddAntideriv n =ᶠ[𝓝 x] Q := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu using cor1_odd_antideriv n hu
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hs1 : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ range (2 * n + 1), u ^ (j + 1) / ((j : ℝ) + 1))
      (∑ j ∈ range (2 * n + 1), x ^ j) x := by
    have hs := HasDerivAt.fun_sum (u := range (2 * n + 1)) fun j _ ↦
      (hasDerivAt_pow (j + 1) x).div_const ((j : ℝ) + 1)
    refine hs.congr_deriv ?_
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hj1]
  have h2x1 : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 x := by
    refine (((hasDerivAt_id x).const_mul 2).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv ?_
    ring
  have hs2 : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ (j + 1) / ((j : ℝ) + 1))
      (2 * ∑ j ∈ range (2 * n + 1), (2 * x - 1) ^ j) x := by
    have hs := HasDerivAt.fun_sum (u := range (2 * n + 1)) fun j _ ↦
      (((hasDerivAt_pow (j + 1) (2 * x - 1)).comp x h2x1).div_const ((j : ℝ) + 1))
    refine hs.congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hj1]
  have h12x : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    ring
  have hA : HasDerivAt
      (fun u : ℝ ↦ (-2 : ℝ) ^ (2 * n + 1) * (u ^ (2 * n + 1) - 1) -
        ((1 - 2 * u) ^ (2 * n + 1) + 1))
      ((-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) +
        2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n)) x := by
    have ha1 := ((hasDerivAt_pow (2 * n + 1) x).fun_sub
      (hasDerivAt_const x (1 : ℝ))).const_mul ((-2 : ℝ) ^ (2 * n + 1))
    have ha2 := ((hasDerivAt_pow (2 * n + 1) (1 - 2 * x)).comp x h12x).fun_add
      (hasDerivAt_const x (1 : ℝ))
    refine (ha1.fun_sub ha2).congr_deriv ?_
    push_cast
    ring
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - x)⁻¹) x := by
    have hl := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).log h1x_ne
    refine hl.congr_deriv ?_
    simp only [id_eq]
    ring
  have hQ : HasDerivAt Q
      ((-2 : ℝ) ^ (2 * n + 1) * (∑ j ∈ range (2 * n + 1), x ^ j) +
        2 * (∑ j ∈ range (2 * n + 1), (2 * x - 1) ^ j) -
        (((-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) +
            2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n)) * Real.log (1 - x) +
          ((-2 : ℝ) ^ (2 * n + 1) * (x ^ (2 * n + 1) - 1) -
            ((1 - 2 * x) ^ (2 * n + 1) + 1)) * -(1 - x)⁻¹)) x :=
    ((((hs1.const_mul ((-2 : ℝ) ^ (2 * n + 1))).fun_add (hasDerivAt_const x (Real.log 2))).fun_add
      hs2).fun_sub (hA.fun_mul hlog)).congr_deriv (by ring)
  refine (hQ.congr_of_eventuallyEq hev).congr_deriv ?_
  have hg1 : (∑ j ∈ range (2 * n + 1), x ^ j) * (1 - x) = 1 - x ^ (2 * n + 1) := by
    linear_combination -geom_sum_mul x (2 * n + 1)
  have hg2 : 2 * (∑ j ∈ range (2 * n + 1), (2 * x - 1) ^ j) * (1 - x) =
      1 + (1 - 2 * x) ^ (2 * n + 1) := by
    have h1 := geom_sum_mul (2 * x - 1) (2 * n + 1)
    have hpow : (2 * x - 1) ^ (2 * n + 1) = -(1 - 2 * x) ^ (2 * n + 1) := by
      rw [show (2 * x - 1 : ℝ) = -(1 - 2 * x) by ring, neg_pow,
        Odd.neg_one_pow ⟨n, rfl⟩]
      ring
    rw [hpow] at h1
    linear_combination -h1
  field_simp [h1x_ne]
  linear_combination (-2 : ℝ) ^ (2 * n + 1) * hg1 + hg2

/-- Intermediate odd-index harmonic identity (`main.tex`, line 367). -/
theorem cor1_odd_truncated_eval (n : ℕ) :
    ∑ k ∈ range (2 * n + 1),
        (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) =
      ((4 : ℚ) ^ n - 1) * harmonic (2 * n) / ((n : ℚ) + 1) +
        harmonic n / (2 * ((n : ℚ) + 1)) +
        ((4 : ℚ) ^ n - 1) / (((n : ℚ) + 1) * (2 * (n : ℚ) + 1)) := by
  rw [cor1_odd_linear_relation n]
  have hun :
      ∑ k ∈ range (2 * n + 1), (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k =
        (2 * (4 : ℚ) ^ n - 2) * harmonic (2 * n) + harmonic n +
          (2 * (4 : ℚ) ^ n - 2) / (2 * (n : ℚ) + 1) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    let f : ℝ → ℝ := fun x ↦
      ∑ k ∈ range (2 * n + 1),
        ((2 * n + 1).choose k : ℝ) * (-(k : ℝ) * x ^ (k - 1) * Real.log (1 - x)) *
          (-2 : ℝ) ^ k * (-1)
    let Ppoly : ℝ → ℝ := fun u ↦
      (-2 : ℝ) ^ (2 * n + 1) * ∑ j ∈ range (2 * n + 1), u ^ (j + 1) / ((j : ℝ) + 1) +
        Real.log 2 + ∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ (j + 1) / ((j : ℝ) + 1)
    let Plog : ℝ → ℝ := fun u ↦
      ((-2 : ℝ) ^ (2 * n + 1) * (u ^ (2 * n + 1) - 1) -
        ((1 - 2 * u) ^ (2 * n + 1) + 1)) * Real.log (1 - u)
    have hf_int : ∫ x in (0 : ℝ)..1, f x =
        -(∑ k ∈ range (2 * n + 1),
          (-2 : ℝ) ^ k * ((2 * n + 1).choose k : ℝ) * (harmonic k : ℝ)) := by
      have hterm_int : ∀ k ∈ range (2 * n + 1),
          IntervalIntegrable (fun x : ℝ ↦
            ((2 * n + 1).choose k : ℝ) * (-(k : ℝ) * x ^ (k - 1) * Real.log (1 - x)) *
              (-2 : ℝ) ^ k * (-1)) MeasureTheory.volume 0 1 := fun k _ ↦ by
        have hcont : ContinuousOn
            (fun x : ℝ ↦ -((2 * n + 1).choose k : ℝ) * (-2 : ℝ) ^ k * (-(k : ℝ) * x ^ (k - 1)))
            (Set.uIcc 0 1) := by fun_prop
        have hi := intervalIntegrable_log_one_sub.continuousOn_mul hcont
        refine hi.congr fun x _ ↦ ?_
        ring
      rw [intervalIntegral.integral_finsetSum hterm_int, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show (fun x : ℝ ↦
            ((2 * n + 1).choose k : ℝ) * (-(k : ℝ) * x ^ (k - 1) * Real.log (1 - x)) *
              (-2 : ℝ) ^ k * (-1)) =
          fun x : ℝ ↦
            -(((2 * n + 1).choose k : ℝ) * (-2 : ℝ) ^ k) *
              (-(k : ℝ) * x ^ (k - 1) * Real.log (1 - x)) by ext x; ring,
        intervalIntegral.integral_const_mul, integral_neg_nat_mul_pow_mul_log_one_sub]
      ring
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (cor1OddAntideriv n) (f x) x := fun x hx ↦ by
      rw [show f x = -(-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) *
            Real.log (1 - x) -
          2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n) * Real.log (1 - x) from
        cor1_odd_log_sum n x]
      exact hasDerivAt_cor1_odd_antideriv n hx
    have hint : IntervalIntegrable f MeasureTheory.volume 0 1 := by
      have hcont : ContinuousOn (fun x : ℝ ↦
          -(-2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) * x ^ (2 * n) -
            2 * (2 * (n : ℝ) + 1) * (1 - 2 * x) ^ (2 * n)) (Set.uIcc 0 1) := by fun_prop
      refine (intervalIntegrable_log_one_sub.continuousOn_mul hcont).congr fun x _ ↦ ?_
      dsimp only [f]
      rw [cor1_odd_log_sum n x]
      ring
    have h0 : Tendsto (cor1OddAntideriv n) (𝓝[>] 0) (𝓝 (Ppoly 0 - Plog 0)) := by
      have hpc : ContinuousAt Ppoly 0 := (by fun_prop : Continuous Ppoly).continuousAt
      have hlc : ContinuousAt Plog 0 := by
        have h1 : (1 - (0 : ℝ)) ≠ 0 := by norm_num
        fun_prop (disch := exact h1)
      refine (hpc.sub hlc).tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      exact (cor1_odd_antideriv n hx).symm
    have h1 : Tendsto (cor1OddAntideriv n) (𝓝[<] 1) (𝓝 (Ppoly 1)) := by
      have hpc : Tendsto Ppoly (𝓝[<] 1) (𝓝 (Ppoly 1)) :=
        ((by fun_prop : Continuous Ppoly).continuousAt (x := 1)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hlc : Tendsto Plog (𝓝[<] 1) (𝓝 0) := by
        have hfun : Plog = fun u : ℝ ↦
            ((-2 : ℝ) ^ (2 * n + 1) * (-∑ j ∈ range (2 * n + 1), u ^ j) -
              2 * ∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ j) * ((1 - u) * Real.log (1 - u)) := by
          ext u
          have hg1 : (∑ j ∈ range (2 * n + 1), u ^ j) * (1 - u) = 1 - u ^ (2 * n + 1) := by
            linear_combination -geom_sum_mul u (2 * n + 1)
          have hg2 : 2 * (∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ j) * (1 - u) =
              1 + (1 - 2 * u) ^ (2 * n + 1) := by
            have hg := geom_sum_mul (2 * u - 1) (2 * n + 1)
            have hpow : (2 * u - 1) ^ (2 * n + 1) = -(1 - 2 * u) ^ (2 * n + 1) := by
              rw [show (2 * u - 1 : ℝ) = -(1 - 2 * u) by ring, neg_pow,
                Odd.neg_one_pow ⟨n, rfl⟩]
              ring
            rw [hpow] at hg
            linear_combination -hg
          dsimp only [Plog]
          linear_combination (-2 : ℝ) ^ (2 * n + 1) * Real.log (1 - u) * hg1 +
            Real.log (1 - u) * hg2
        rw [hfun]
        have hfac : Continuous (fun u : ℝ ↦
            (-2 : ℝ) ^ (2 * n + 1) * (-∑ j ∈ range (2 * n + 1), u ^ j) -
              2 * ∑ j ∈ range (2 * n + 1), (2 * u - 1) ^ j) := by fun_prop
        simpa using ((hfac.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds).mul
          tendsto_one_sub_mul_log_nhdsLT_one
      have hsub := hpc.sub hlc
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact (cor1_odd_antideriv n hx).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hint h0 h1
    rw [hf_int] at hftc
    have hP0_log : Plog 0 = 0 := by simp [Plog]
    have hP0_poly : Ppoly 0 = Real.log 2 + ((harmonic n : ℝ) - (harmonic (2 * n) : ℝ) -
        (2 * (n : ℝ) + 1)⁻¹) := by
      have hq := congrArg ((↑) : ℚ → ℝ) (sum_neg_one_pow_succ_div n)
      push_cast at hq
      dsimp only [Ppoly]
      simp only [zero_pow (Nat.succ_ne_zero _), zero_div, sum_const_zero, mul_zero, zero_add,
        zero_sub]
      rw [← hq]
    have hP1_poly : Ppoly 1 = ((-2 : ℝ) ^ (2 * n + 1) + 1) * (harmonic (2 * n + 1) : ℝ) +
        Real.log 2 := by
      dsimp only [Ppoly]
      have hsum1 := sum_range_one_div_eq_harmonic (2 * n + 1)
      have hsum2 : ∑ j ∈ range (2 * n + 1), (2 * (1 : ℝ) - 1) ^ (j + 1) / ((j : ℝ) + 1) =
          (harmonic (2 * n + 1) : ℝ) := by
        simpa only [show 2 * (1 : ℝ) - 1 = 1 by norm_num] using hsum1
      rw [hsum1, hsum2]
      ring
    rw [hP0_log, sub_zero, hP0_poly, hP1_poly, harmonic_succ (2 * n)] at hftc
    have h4 : (-2 : ℝ) ^ (2 * n + 1) = -2 * (4 : ℝ) ^ n := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [h4] at hftc
    push_cast at hftc ⊢
    rw [div_eq_mul_inv]
    linear_combination -hftc
  rw [hun]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn1, h2n1]

/-- Odd-index case of Corollary 1 (`main.tex`, lines 369–371):
`∑_{k=0}^{2n+1} (-2)^k * C(2n+1, k) * H_k / (k + 1) = -O_{n+1} / (n + 1)`. -/
theorem cor1_odd_case (n : ℕ) :
    ∑ k ∈ range (2 * n + 1 + 1),
        (-2 : ℚ) ^ k * ((2 * n + 1).choose k : ℚ) * harmonic k / ((k : ℚ) + 1) =
      -oddHarmonicNum (n + 1) / ((n : ℚ) + 1) := by
  rw [sum_range_succ, cor1_odd_truncated_eval n, Nat.choose_self, oddHarmonicNum_succ,
    oddHarmonicNum_eq_harmonic, harmonic_succ (2 * n)]
  have hpow : (-2 : ℚ) ^ (2 * n + 1) = -2 * (4 : ℚ) ^ n := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  rw [hpow]
  push_cast
  field_simp [hn1, h2n1]
  ring

/-- **Corollary 1 (`arXiv:2205.05905v1`)** in `ℚ`:
for all `m : ℕ`, `∑_{k=0}^m (-2)^k * C(m, k) * H_k / (k + 1)` equals `0` if `m` is even, and
`-2 / (m + 1) * O_{(m + 1) / 2}` if `m` is odd. -/
theorem corollary1_binomialHarmonicSum (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-2 : ℚ) ^ k * (m.choose k : ℚ) * harmonic k / ((k : ℚ) + 1) =
      if Even m then 0 else -(2 / ((m : ℚ) + 1)) * oddHarmonicNum ((m + 1) / 2) := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · simp [cor1_even_vanishing n]
  · have hodd : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, cor1_odd_case n,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.mul_div_right (n + 1) two_pos]
    push_cast
    field_simp [show (n : ℚ) + 1 ≠ 0 by positivity]
    ring

/-- Real-valued version of Corollary 1 expressed using
`Harmonic.oddHarmonic _ 1`. -/
theorem corollary1_binomialHarmonicSum_real (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-2 : ℝ) ^ k * (m.choose k : ℝ) * (harmonic k : ℝ) / ((k : ℝ) + 1) =
      if Even m then 0
      else -(2 / ((m : ℝ) + 1)) * Harmonic.oddHarmonic ((m + 1) / 2) 1 := by
  have hq := congrArg ((↑) : ℚ → ℝ) (corollary1_binomialHarmonicSum m)
  rw [apply_ite (Rat.cast (K := ℝ))] at hq
  push_cast at hq
  rw [hq]
  split_ifs
  · rfl
  · rw [cast_oddHarmonicNum_eq_oddHarmonic]

/-- Concrete witnesses for Corollary 1 at `m = 2` (even, `0`) and `m = 3`
(odd, `-2 / 3`). -/
theorem corollary1_witness_two_three :
    (∑ k ∈ Finset.range (2 + 1),
        (-2 : ℚ) ^ k * (Nat.choose 2 k : ℚ) * harmonic k / ((k : ℚ) + 1)) = 0 ∧
      (∑ k ∈ Finset.range (3 + 1),
        (-2 : ℚ) ^ k * (Nat.choose 3 k : ℚ) * harmonic k / ((k : ℚ) + 1)) = -2 / 3 := by
  refine ⟨?_, ?_⟩
  · have h := corollary1_binomialHarmonicSum 2
    simpa [show Even 2 by decide] using h
  · have h := corollary1_binomialHarmonicSum 3
    rw [ite_eq_right_iff.mpr fun h3 ↦ ((by decide : ¬Even 3) h3).elim] at h
    rw [h]
    norm_num [oddHarmonicNum_two]

end Papers.arxiv_2205_05905
