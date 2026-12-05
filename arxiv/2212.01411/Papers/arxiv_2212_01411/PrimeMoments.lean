module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_01411.Defs

import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Prime-Sum Moments, Covariance Sums, and Large-Value Tail Bounds
-/

@[expose] public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat Topology ComplexConjugate

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

noncomputable section

/-- Quadratic variance form on a prime range `(A, B]` at abscissa `σ` and shifts `h, h'`. -/
def primeSumVar (A B σ h h' u u' : ℝ) : ℝ :=
  (1 / 2) *
    ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
      (p : ℝ) ^ (-(2 * σ)) *
        (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p))

/-- Definitional unfolding of `SelbergCLT.primeSumVar`. -/
theorem primeSumVar_def (A B σ h h' u u' : ℝ) :
    primeSumVar A B σ h h' u u' =
      (1 / 2) *
        ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
          (p : ℝ) ^ (-(2 * σ)) *
            (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p)) := rfl

/-- First-stage quadratic variance form `primeSumVar1` on `(0, paramY K' T]` at `sigmaZero K T`. -/
def primeSumVar1 (K K' T h h' u u' : ℝ) : ℝ :=
  primeSumVar 0 (paramY K' T) (sigmaZero K T) h h' u u'

/-- Definitional unfolding of `SelbergCLT.primeSumVar1`. -/
theorem primeSumVar1_def (K K' T h h' u u' : ℝ) :
    primeSumVar1 K K' T h h' u u' =
      primeSumVar 0 (paramY K' T) (sigmaZero K T) h h' u u' := rfl

/-- Steinhaus diagonal `2k`-th moment of the real part of a prime Dirichlet polynomial with
coefficients `c` over a finite prime set `S`. -/
def diagMoment (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
    ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2)

/-- Definitional unfolding of `SelbergCLT.diagMoment`. -/
theorem diagMoment_def (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    diagMoment S c k =
      (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
        ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2) := rfl

/-! ### Part 1: Prime Combination Sum, Variance Bounds, and Factorial Inequalities -/

/-- Linear combination of the two first-stage prime sums at shifts `h` and `h'`:
`Re(u ∑_{p ≤ Y} p^{-(σ₀ + i(t + h))} + u' ∑_{p ≤ Y} p^{-(σ₀ + i(t + h'))})`. -/
def primeComboSum (K K' T h h' u u' t : ℝ) : ℝ :=
  (u * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h)) +
    u' * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h'))).re

/-- Definitional unfolding of `SelbergCLT.primeComboSum`. -/
theorem primeComboSum_def (K K' T h h' u u' t : ℝ) :
    primeComboSum K K' T h h' u u' t =
      (u * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h)) +
        u' * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h'))).re :=
  rfl

/-- `primeComboSum` is continuous in `t`. -/
theorem continuous_primeComboSum (K K' T h h' u u' : ℝ) :
    Continuous (primeComboSum K K' T h h' u u') := by
  have heq : primeComboSum K K' T h h' u u' = fun t : ℝ ↦
      (u * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h)) +
        u' * complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h'))).re :=
    funext (primeComboSum_def K K' T h h' u u')
  rw [heq]
  exact Complex.continuous_re.comp
    ((continuous_const.mul (continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) h)).add
      (continuous_const.mul
        (continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) h')))

/-- At `(u, u') = (1, 0)`, `primeComboSum` reduces to `primeSum1`. -/
theorem primeComboSum_one_zero (K K' T h h' t : ℝ) :
    primeComboSum K K' T h h' 1 0 t =
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h)) := by
  simp [primeComboSum_def, primeSum1_def]

private lemma quad_cos_nonneg (u u' θ : ℝ) :
    0 ≤ u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos θ := by
  have hId : u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos θ =
      (u + u' * Real.cos θ) ^ 2 + u' ^ 2 * (Real.sin θ) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [hId]
  positivity

/-- The quadratic variance form `primeSumVar` is always nonnegative. -/
theorem primeSumVar_nonneg (A B σ h h' u u' : ℝ) : 0 ≤ primeSumVar A B σ h h' u u' := by
  rw [primeSumVar_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) (quad_cos_nonneg u u' _)

/-- The first-stage quadratic variance form `primeSumVar1` is always nonnegative. -/
theorem primeSumVar1_nonneg (K K' T h h' u u' : ℝ) : 0 ≤ primeSumVar1 K K' T h h' u u' :=
  primeSumVar_nonneg _ _ _ _ _ _ _

/-- `primeSumVar` is antitone in the abscissa `σ`. -/
theorem primeSumVar_le_of_le_sigma {A B σ₁ σ₂ h h' u u' : ℝ} (hσ : σ₁ ≤ σ₂) :
    primeSumVar A B σ₂ h h' u u' ≤ primeSumVar A B σ₁ h h' u u' := by
  rw [primeSumVar_def, primeSumVar_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by norm_num)
  have hpr := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
  refine mul_le_mul_of_nonneg_right ?_ (quad_cos_nonneg u u' _)
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

/-- Unfolding `primeSumVar` at `σ = 1 / 2` in terms of `1 / p`. -/
theorem primeSumVar_half_eq (A B h h' u u' : ℝ) :
    primeSumVar A B (1 / 2) h h' u u' =
      (1 / 2) *
        ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
          ((1 : ℝ) / p) * (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p)) := by
  rw [primeSumVar_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one, one_div]

/-- For `1 / 2 ≤ sigmaZero K T`, `primeSumVar1 K K' T h h' u u'` is bounded by the `1 / p`-weighted
variance sum. -/
theorem primeSumVar1_le_primeSumVar_half {K K' T h h' u u' : ℝ} (hσ : 1 / 2 ≤ sigmaZero K T) :
    primeSumVar1 K K' T h h' u u' ≤ primeSumVar 0 (paramY K' T) (1 / 2) h h' u u' := by
  rw [primeSumVar1_def]
  exact primeSumVar_le_of_le_sigma hσ

private lemma expPoly_neg_log_eq_sum_prime_cpow {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    AnalyticNumberTheory.expPoly S c (fun p : ℕ ↦ -Real.log (p : ℝ)) t =
      ∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  rw [AnalyticNumberTheory.expPoly_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hs p hp).ne_zero
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.natCast_log]
  congr 2; push_cast; ring

private lemma star_expPoly_neg_log_eq (c : ℕ → ℂ) (t : ℝ) (S : Finset ℕ) :
    starRingEnd ℂ (AnalyticNumberTheory.expPoly S c (fun p : ℕ ↦ -Real.log (p : ℝ)) t) =
      AnalyticNumberTheory.expPoly S (fun p ↦ starRingEnd ℂ (c p))
        (fun p : ℕ ↦ Real.log (p : ℝ)) t := by
  rw [AnalyticNumberTheory.expPoly_def, AnalyticNumberTheory.expPoly_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma norm_intervalIntegral_exp_I_mul_le {ω a b : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ ≤ 2 / |ω| := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) /
          (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) t := fun t _ ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (ω : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      simpa using (h0.const_mul Complex.I).mul_const (ω : ℂ)
    convert h1.cexp.div_const (Complex.I * (ω : ℂ)) using 1
    exact (mul_div_cancel_right₀ _ hIω).symm
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))
      volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, norm_div]
  have hnum : ‖Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) -
      Complex.exp (Complex.I * (a : ℂ) * (ω : ℂ))‖ ≤ 2 := by
    have hb : ‖Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ))‖ = 1 := by
      rw [show Complex.I * (b : ℂ) * (ω : ℂ) = ((b * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have ha : ‖Complex.exp (Complex.I * (a : ℂ) * (ω : ℂ))‖ = 1 := by
      rw [show Complex.I * (a : ℂ) * (ω : ℂ) = ((a * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg ω)

private lemma prod_prime_pow_injective {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {ℓ₁ ℓ₂ : ℕ} {e f : ℕ → ℕ} (he : e ∈ S.piAntidiag ℓ₁) (hf : f ∈ S.piAntidiag ℓ₂)
    (heq : ∏ p ∈ S, p ^ e p = ∏ p ∈ S, p ^ f p) : e = f := by
  have hfac (g : ℕ → ℕ) {p₀ : ℕ} (hp₀ : p₀ ∈ S) :
      (∏ p ∈ S, p ^ g p).factorization p₀ = g p₀ := by
    rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hs p hp).ne_zero,
      Finsupp.finsetSum_apply]
    have hterm : ∑ p ∈ S, (p ^ g p).factorization p₀ =
        ∑ p ∈ S, if p = p₀ then g p else 0 := Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hs p hp).factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
    rw [hterm, Finset.sum_ite_eq' S p₀]; simp [hp₀]
  ext p; by_cases hp : p ∈ S
  · have h := congrArg (fun n ↦ n.factorization p) heq
    rwa [hfac e hp, hfac f hp] at h
  · rw [not_imp_comm.1 ((Finset.mem_piAntidiag.1 he).2 p) hp,
      not_imp_comm.1 ((Finset.mem_piAntidiag.1 hf).2 p) hp]

private lemma linearCombo_log_eq_log_prod_prime {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) :
    AnalyticNumberTheory.linearCombo S (fun p : ℕ ↦ Real.log (p : ℝ)) e =
      Real.log ((∏ p ∈ S, p ^ e p : ℕ) : ℝ) := by
  have hne : ∀ p ∈ S, ((p ^ e p : ℕ) : ℝ) ≠ 0 := fun p hp ↦
    Nat.cast_ne_zero.2 (pow_ne_zero _ (hs p hp).ne_zero)
  rw [Nat.cast_prod, Real.log_prod hne, AnalyticNumberTheory.linearCombo_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]

private lemma one_div_pow_le_abs_linearCombo_log_sub_piAntidiag {S : Finset ℕ} {M m ℓ₁ ℓ₂ : ℕ}
    (hs : ∀ p ∈ S, p.Prime) (hM : ∀ p ∈ S, p ≤ M) (hM_pos : 0 < M) (hℓ₁ : ℓ₁ ≤ m)
    (hℓ₂ : ℓ₂ ≤ m) {e f : ℕ → ℕ} (he : e ∈ S.piAntidiag ℓ₁) (hf : f ∈ S.piAntidiag ℓ₂)
    (hne : e ≠ f) :
    (1 : ℝ) / (M : ℝ) ^ m ≤
      |AnalyticNumberTheory.linearCombo S (fun p : ℕ ↦ Real.log (p : ℝ)) f -
        AnalyticNumberTheory.linearCombo S (fun p : ℕ ↦ Real.log (p : ℝ)) e| := by
  let A : ℕ := ∏ p ∈ S, p ^ e p
  let B : ℕ := ∏ p ∈ S, p ^ f p
  have hA_pos : 0 < A := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
  have hB_pos : 0 < B := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
  have hAB : A ≠ B := fun heq ↦ hne (prod_prime_pow_injective hs he hf heq)
  have hA_le : A ≤ M ^ m := by
    calc A ≤ ∏ p ∈ S, M ^ e p :=
          Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hM p hp) _
      _ = M ^ (∑ p ∈ S, e p) := Finset.prod_pow_eq_pow_sum S e M
      _ = M ^ ℓ₁ := by rw [(Finset.mem_piAntidiag.1 he).1]
      _ ≤ M ^ m := Nat.pow_le_pow_right hM_pos hℓ₁
  have hB_le : B ≤ M ^ m := by
    calc B ≤ ∏ p ∈ S, M ^ f p :=
          Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hM p hp) _
      _ = M ^ (∑ p ∈ S, f p) := Finset.prod_pow_eq_pow_sum S f M
      _ = M ^ ℓ₂ := by rw [(Finset.mem_piAntidiag.1 hf).1]
      _ ≤ M ^ m := Nat.pow_le_pow_right hM_pos hℓ₂
  have hlog_gap : ∀ {x y : ℕ}, 0 < x → x < y → y ≤ M ^ m →
      (1 : ℝ) / (M : ℝ) ^ m ≤ Real.log (y : ℝ) - Real.log (x : ℝ) := by
    intro x y hx hxy hy_le
    have hxR : (0 : ℝ) < x := Nat.cast_pos.2 hx
    have hyR : (0 : ℝ) < y := Nat.cast_pos.2 (hx.trans hxy)
    have hMmR : (0 : ℝ) < (M : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hM_pos) m
    have hy_leR : (y : ℝ) ≤ (M : ℝ) ^ m := by exact_mod_cast hy_le
    have hdiff : (1 : ℝ) ≤ (y : ℝ) - (x : ℝ) := by
      have : (x : ℝ) + 1 ≤ y := by exact_mod_cast (hxy : x + 1 ≤ y)
      linarith
    have hsub : 1 - ((y : ℝ) / (x : ℝ))⁻¹ = ((y : ℝ) - (x : ℝ)) / (y : ℝ) := by
      field_simp [hyR.ne', hxR.ne']
    calc (1 : ℝ) / (M : ℝ) ^ m ≤ 1 / (y : ℝ) := by
          rw [div_le_div_iff₀ hMmR hyR]; linarith
      _ ≤ ((y : ℝ) - (x : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_right hdiff hyR.le
      _ = 1 - ((y : ℝ) / (x : ℝ))⁻¹ := hsub.symm
      _ ≤ Real.log ((y : ℝ) / (x : ℝ)) := Real.one_sub_inv_le_log_of_pos (div_pos hyR hxR)
      _ = Real.log (y : ℝ) - Real.log (x : ℝ) := Real.log_div hyR.ne' hxR.ne'
  rw [linearCombo_log_eq_log_prod_prime hs f, linearCombo_log_eq_log_prod_prime hs e]
  rcases lt_or_gt_of_ne hAB with hlt | hgt
  · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log (Nat.cast_pos.2 hA_pos) (Nat.cast_lt.2 hlt)))]
    exact hlog_gap hA_pos hlt hB_le
  · rw [abs_sub_comm,
      abs_of_pos (sub_pos.2 (Real.log_lt_log (Nat.cast_pos.2 hB_pos) (Nat.cast_lt.2 hgt)))]
    exact hlog_gap hB_pos hgt hA_le

private noncomputable def primeDirichletRe (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  (∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re

private lemma continuous_primeDirichletRe (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) :
    Continuous (primeDirichletRe S c) := by
  have heq : primeDirichletRe S c =
      fun t : ℝ ↦ (∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := rfl
  rw [heq]
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun p hp ↦ ?_)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop)
    (Or.inl (Nat.cast_ne_zero.2 (hs p hp).ne_zero)))

private lemma diagMoment_empty (c : ℕ → ℂ) (k : ℕ) :
    diagMoment ∅ c k = if k = 0 then 1 else 0 := by
  rw [diagMoment_def]
  cases k with
  | zero => simp
  | succ k => simp [Finset.piAntidiag_empty_of_ne_zero]

private lemma diagMoment_eq_choose_sum (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    diagMoment S c k =
      (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).choose k : ℝ) *
        ∑ e ∈ S.piAntidiag k, (Nat.multinomial S e : ℝ) ^ 2 * ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p := by
  rw [diagMoment_def]
  have hch : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) := by
    have hn : (2 * k).choose k * (k.factorial ^ 2) = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega, mul_assoc, ← sq] at h
      exact h
    exact_mod_cast hn
  have hsum : ∑ e ∈ S.piAntidiag k,
      (Nat.multinomial S e : ℝ) ^ 2 * ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p =
      (k.factorial : ℝ) ^ 2 *
        ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hmul : (∏ p ∈ S, ((e p).factorial : ℝ)) * (Nat.multinomial S e : ℝ) =
        (k.factorial : ℝ) := by
      have hm := Nat.multinomial_spec S e
      rw [(Finset.mem_piAntidiag.1 he).1] at hm
      exact_mod_cast hm
    rw [← hmul, mul_pow, mul_comm ((∏ p ∈ S, ((e p).factorial : ℝ)) ^ 2), mul_assoc,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun p _ ↦
      (mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))).symm
  rw [hsum, ← hch]
  ring

private lemma sum_piAntidiag_norm_coeff_le {S : Finset ℕ} {M ℓ : ℕ} {c : ℕ → ℂ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : ∀ p ∈ S, ‖c p‖ ≤ C₀) (hM : ∀ p ∈ S, p ≤ M) (hs1 : ∀ p ∈ S, 1 ≤ p) :
    ∑ e ∈ S.piAntidiag ℓ, (Nat.multinomial S e : ℝ) * ‖∏ p ∈ S, c p ^ e p‖ ≤
      (C₀ * (M : ℝ)) ^ ℓ := by
  have hnorm : ∀ e : ℕ → ℕ, ‖∏ p ∈ S, c p ^ e p‖ = ∏ p ∈ S, ‖c p‖ ^ e p := fun e ↦ by
    rw [norm_prod]
    exact Finset.prod_congr rfl fun p _ ↦ norm_pow (c p) (e p)
  simp_rw [hnorm]
  rw [← Finset.sum_pow_eq_sum_piAntidiag]
  have hsub : S ⊆ Finset.Icc 1 M := fun p hp ↦ Finset.mem_Icc.2 ⟨hs1 p hp, hM p hp⟩
  have hcard : (S.card : ℝ) ≤ M := by
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at hle
    exact_mod_cast hle
  have hsum : ∑ p ∈ S, ‖c p‖ ≤ C₀ * (M : ℝ) := by
    calc ∑ p ∈ S, ‖c p‖ ≤ ∑ _p ∈ S, C₀ := Finset.sum_le_sum fun p hp ↦ hc p hp
      _ = (S.card : ℝ) * C₀ := by simp
      _ ≤ (M : ℝ) * C₀ := mul_le_mul_of_nonneg_right hcard hC₀
      _ = C₀ * (M : ℝ) := mul_comm _ _
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum ℓ

private lemma primeDirichletRe_pow_eq_sum {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ)
    (m : ℕ) (t : ℝ) :
    ((primeDirichletRe S c t : ℝ) : ℂ) ^ m =
      (2 : ℂ) ^ (-(m : ℤ)) * ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
        ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
          ((Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p) *
            starRingEnd ℂ ((Nat.multinomial S f : ℂ) * ∏ p ∈ S, c p ^ f p) *
            Complex.exp (Complex.I * (t : ℂ) *
              ((AnalyticNumberTheory.linearCombo S (fun p ↦ Real.log (p : ℝ)) f -
                AnalyticNumberTheory.linearCombo S (fun p ↦ Real.log (p : ℝ)) e : ℝ) : ℂ)) := by
  let freq : ℕ → ℝ := fun p ↦ Real.log (p : ℝ)
  let A := AnalyticNumberTheory.expPoly S c (-freq) t
  let B := AnalyticNumberTheory.expPoly S (fun p ↦ starRingEnd ℂ (c p)) freq t
  have hre : ((primeDirichletRe S c t : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (A + B) := by
    rw [primeDirichletRe, ← expPoly_neg_log_eq_sum_prime_cpow hs c t]
    have hB : B = starRingEnd ℂ A := by
      dsimp only [A, B, freq]
      exact (star_expPoly_neg_log_eq c t S).symm
    rw [hB, show AnalyticNumberTheory.expPoly S c (fun p ↦ -Real.log (p : ℝ)) t = A from rfl,
      Complex.add_conj]
    push_cast; ring
  rw [hre, mul_pow, show (2 : ℂ)⁻¹ ^ m = (2 : ℂ) ^ (-(m : ℤ)) by
      rw [zpow_neg, zpow_natCast, inv_pow], add_pow]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_comm (A ^ ℓ * B ^ (m - ℓ)) (m.choose ℓ : ℂ)]
  congr 1
  rw [AnalyticNumberTheory.expPoly_pow_eq_sum S c (-freq) ℓ t,
    AnalyticNumberTheory.expPoly_pow_eq_sum S (fun p ↦ starRingEnd ℂ (c p)) freq (m - ℓ) t,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hstar : starRingEnd ℂ ((Nat.multinomial S f : ℂ) * ∏ p ∈ S, c p ^ f p) =
      (Nat.multinomial S f : ℂ) * ∏ p ∈ S, (starRingEnd ℂ (c p)) ^ f p := by
    rw [map_mul, map_natCast, map_prod]
    congr 1; exact Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _
  rw [hstar]
  simp only [AnalyticNumberTheory.multinomialCoeff_def, AnalyticNumberTheory.linearCombo_neg,
    Complex.ofReal_neg]
  have hexp : Complex.exp (Complex.I * (t : ℂ) * -(AnalyticNumberTheory.linearCombo S freq e : ℂ)) *
      Complex.exp (Complex.I * (t : ℂ) * (AnalyticNumberTheory.linearCombo S freq f : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) *
        ((AnalyticNumberTheory.linearCombo S freq f -
          AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc ((Nat.multinomial S e : ℂ) * (∏ p ∈ S, c p ^ e p) *
          Complex.exp (Complex.I * (t : ℂ) * -(AnalyticNumberTheory.linearCombo S freq e : ℂ))) *
        ((Nat.multinomial S f : ℂ) * (∏ p ∈ S, (starRingEnd ℂ (c p)) ^ f p) *
          Complex.exp (Complex.I * (t : ℂ) * (AnalyticNumberTheory.linearCombo S freq f : ℂ)))
      = ((Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p) *
          ((Nat.multinomial S f : ℂ) * ∏ p ∈ S, (starRingEnd ℂ (c p)) ^ f p) *
          (Complex.exp (Complex.I * (t : ℂ) * -(AnalyticNumberTheory.linearCombo S freq e : ℂ)) *
            Complex.exp
              (Complex.I * (t : ℂ) * (AnalyticNumberTheory.linearCombo S freq f : ℂ))) := by
        ring
    _ = _ := by rw [hexp]

private lemma diagMoment_eq_double_sum (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ) :
    ((if Even m then diagMoment S c (m / 2) else 0 : ℝ) : ℂ) =
      (2 : ℂ) ^ (-(m : ℤ)) * ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
        ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
          if ∀ p ∈ S, e p = f p then
            ((Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p) *
              starRingEnd ℂ ((Nat.multinomial S f : ℂ) * ∏ p ∈ S, c p ^ f p)
          else 0 := by
  classical
  let Coeff : (ℕ → ℕ) → ℂ := fun e ↦ (Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p
  have hinner : ∀ ℓ : ℕ,
      (∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
        if ∀ p ∈ S, e p = f p then Coeff e * starRingEnd ℂ (Coeff f) else 0) =
      if 2 * ℓ = m then
        ∑ e ∈ S.piAntidiag (m / 2), ((Nat.multinomial S e : ℝ) : ℂ) ^ 2 *
          ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p : ℝ) : ℂ) else 0 := by
    intro ℓ
    by_cases h2ℓ : 2 * ℓ = m
    · have hℓ_eq : ℓ = m / 2 := by omega
      have hmℓ_eq : m - m / 2 = m / 2 := by omega
      rw [ite_eq_left h2ℓ, hℓ_eq, hmℓ_eq]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heq_iff : ∀ f ∈ S.piAntidiag (m / 2), (∀ p ∈ S, e p = f p) ↔ f = e := by
        intro f hf
        constructor
        · intro h
          ext p
          by_cases hp : p ∈ S
          · exact (h p hp).symm
          · rw [not_imp_comm.1 ((Finset.mem_piAntidiag.1 he).2 p) hp,
              not_imp_comm.1 ((Finset.mem_piAntidiag.1 hf).2 p) hp]
        · rintro rfl _ _; rfl
      have hsum_f : (∑ f ∈ S.piAntidiag (m / 2),
          if ∀ p ∈ S, e p = f p then Coeff e * starRingEnd ℂ (Coeff f) else 0) =
          ∑ f ∈ S.piAntidiag (m / 2),
            if f = e then Coeff e * starRingEnd ℂ (Coeff f) else 0 :=
        Finset.sum_congr rfl fun f hf ↦ by simp only [heq_iff f hf]
      rw [hsum_f, Finset.sum_ite_eq', ite_eq_left he]
      dsimp only [Coeff]
      rw [map_mul, map_natCast, map_prod]
      have hprod : (∏ p ∈ S, c p ^ e p) * (∏ p ∈ S, starRingEnd ℂ (c p ^ e p)) =
          ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p : ℝ) : ℂ) := by
        rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow]
        push_cast
        rw [← pow_mul, ← pow_mul, mul_comm 2 (e p)]
      calc ((Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p) *
            ((Nat.multinomial S e : ℂ) * ∏ p ∈ S, starRingEnd ℂ (c p ^ e p))
          = (Nat.multinomial S e : ℂ) ^ 2 *
              ((∏ p ∈ S, c p ^ e p) * (∏ p ∈ S, starRingEnd ℂ (c p ^ e p))) := by ring
        _ = _ := by rw [hprod]; push_cast; rfl
    · rw [ite_eq_right h2ℓ]
      refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun f hf ↦ ?_
      split_ifs with hef
      · exfalso
        have h1 : ∑ p ∈ S, e p = ℓ := (Finset.mem_piAntidiag.1 he).1
        have h2 : ∑ p ∈ S, f p = m - ℓ := (Finset.mem_piAntidiag.1 hf).1
        have hsum_eq : ∑ p ∈ S, e p = ∑ p ∈ S, f p := Finset.sum_congr rfl hef
        omega
      · rfl
  dsimp only [Coeff] at hinner
  simp_rw [hinner]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hm_even
    rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]
    have hstep : (∑ ℓ ∈ Finset.range (2 * k + 1), ((2 * k).choose ℓ : ℂ) *
        if 2 * ℓ = 2 * k then
          ∑ e ∈ S.piAntidiag k, ((Nat.multinomial S e : ℝ) : ℂ) ^ 2 *
            ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p : ℝ) : ℂ) else 0) =
        ((2 * k).choose k : ℂ) * ∑ e ∈ S.piAntidiag k,
          ((Nat.multinomial S e : ℝ) : ℂ) ^ 2 * ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro ℓ _ hℓk; simp [show 2 * ℓ ≠ 2 * k by omega]
      · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
    rw [hstep, ← mul_assoc, show (2 : ℂ) ^ (-((2 * k : ℕ) : ℤ)) = (2 : ℂ) ^ (-(2 * k : ℤ)) by
      push_cast; rfl]
    have hdm := congrArg ((↑) : ℝ → ℂ) (diagMoment_eq_choose_sum S c k).symm
    push_cast at hdm ⊢
    exact hdm.symm
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hm_odd), Complex.ofReal_zero]
    have hzero : ∀ ℓ, 2 * ℓ ≠ m := fun ℓ h2 ↦ by obtain ⟨k, hk⟩ := hm_odd; omega
    simp [hzero]

private lemma abs_integral_uniformMeasure_primeDirichletRe_pow_sub_le
    {S : Finset ℕ} {M : ℕ} (hs : ∀ p ∈ S, p.Prime) (hM : ∀ p ∈ S, p ≤ M)
    (c : ℕ → ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ p ∈ S, ‖c p‖ ≤ C₀)
    {T : ℝ} (hT : 0 < T) (m : ℕ) :
    |(∫ t, (primeDirichletRe S c t) ^ m ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
        (if Even m then diagMoment S c (m / 2) else 0)| ≤
      2 * C₀ ^ m * ((M : ℝ) ^ (2 * m) / T) := by
  classical
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  by_cases hSne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hSne
    have hM_pos : 0 < M := lt_of_lt_of_le (hs p₀ hp₀).pos (hM p₀ hp₀)
    have hcont : Continuous (fun t : ℝ ↦ (primeDirichletRe S c t) ^ m) :=
      (continuous_primeDirichletRe S hs c).pow m
    have hint_eq : ∫ t, (primeDirichletRe S c t) ^ m ∂μ =
        T⁻¹ * ∫ t in T..(2 * T), (primeDirichletRe S c t) ^ m := by
      rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul]
      congr 2; ring
    let Coeff : (ℕ → ℕ) → ℂ := fun e ↦ (Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p
    let freq : ℕ → ℝ := fun p ↦ Real.log (p : ℝ)
    have hcont_exp : ∀ d : ℝ, Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (d : ℂ)) := fun d ↦
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hdiff_C : (((∫ t, (primeDirichletRe S c t) ^ m ∂μ) -
          (if Even m then diagMoment S c (m / 2) else 0) : ℝ) : ℂ) =
        ((T : ℂ)⁻¹ * (2 : ℂ) ^ (-(m : ℤ))) *
          ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              if e = f then 0 else Coeff e * starRingEnd ℂ (Coeff f) *
                ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                  ((AnalyticNumberTheory.linearCombo S freq f -
                    AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ)) := by
      have hint_C : ((∫ t, (primeDirichletRe S c t) ^ m ∂μ : ℝ) : ℂ) =
          (T : ℂ)⁻¹ * ∫ t in T..(2 * T), ((primeDirichletRe S c t : ℝ) : ℂ) ^ m := by
        rw [hint_eq, Complex.ofReal_mul, Complex.ofReal_inv]
        congr 1
        rw [← intervalIntegral.integral_ofReal]
        simp_rw [Complex.ofReal_pow]
      rw [Complex.ofReal_sub, hint_C, diagMoment_eq_double_sum]
      simp_rw [primeDirichletRe_pow_eq_sum hs c m]
      have hi_ell : ∀ ℓ ∈ Finset.range (m + 1),
          IntervalIntegrable (fun t : ℝ ↦ (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              Coeff e * starRingEnd ℂ (Coeff f) *
                Complex.exp (Complex.I * (t : ℂ) * ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))) volume T (2 * T) :=
        fun ℓ _ ↦ Continuous.intervalIntegrable
          (Continuous.mul continuous_const (continuous_finsetSum _ fun _ _ ↦
            continuous_finsetSum _ fun _ _ ↦ Continuous.mul continuous_const (hcont_exp _))) _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi_ell]
      have hterm_int : ∀ ℓ ∈ Finset.range (m + 1),
          (∫ t in T..(2 * T), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              Coeff e * starRingEnd ℂ (Coeff f) *
                Complex.exp (Complex.I * (t : ℂ) * ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))) =
          (m.choose ℓ : ℂ) * ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
            Coeff e * starRingEnd ℂ (Coeff f) *
              ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ)) := fun ℓ _ ↦ by
        have hi_e : ∀ e ∈ S.piAntidiag ℓ,
            IntervalIntegrable (fun t : ℝ ↦ ∑ f ∈ S.piAntidiag (m - ℓ),
              Coeff e * starRingEnd ℂ (Coeff f) *
                Complex.exp (Complex.I * (t : ℂ) * ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))) volume T (2 * T) :=
          fun _ _ ↦ Continuous.intervalIntegrable (continuous_finsetSum _ fun _ _ ↦
            Continuous.mul continuous_const (hcont_exp _)) _ _
        have hi_f : ∀ e : ℕ → ℕ, ∀ f ∈ S.piAntidiag (m - ℓ),
            IntervalIntegrable (fun t : ℝ ↦
              Coeff e * starRingEnd ℂ (Coeff f) *
                Complex.exp (Complex.I * (t : ℂ) * ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))) volume T (2 * T) :=
          fun _ _ _ ↦ Continuous.intervalIntegrable
            (Continuous.mul continuous_const (hcont_exp _)) _ _
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_finsetSum hi_e]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum (hi_f e)]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      have hsum_int :
          (∑ ℓ ∈ Finset.range (m + 1), ∫ t in T..(2 * T), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              Coeff e * starRingEnd ℂ (Coeff f) *
                Complex.exp (Complex.I * (t : ℂ) * ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))) =
          ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              Coeff e * starRingEnd ℂ (Coeff f) *
                ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                  ((AnalyticNumberTheory.linearCombo S freq f -
                    AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ)) :=
        Finset.sum_congr rfl hterm_int
      rw [hsum_int]
      have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
      have hdiag_int :
          ((T : ℂ) * (2 : ℂ) ^ (-(m : ℤ))) * ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              (if ∀ p ∈ S, e p = f p then Coeff e * starRingEnd ℂ (Coeff f) else 0) =
          (2 : ℂ) ^ (-(m : ℤ)) * ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
            ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
              (if e = f then Coeff e * starRingEnd ℂ (Coeff f) *
                ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                  ((AnalyticNumberTheory.linearCombo S freq f -
                    AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ)) else 0) := by
        rw [mul_assoc (T : ℂ), mul_left_comm (T : ℂ)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have heq_iff : (∀ p ∈ S, e p = f p) ↔ e = f := by
          constructor
          · intro h; ext p
            by_cases hp : p ∈ S
            · exact h p hp
            · rw [not_imp_comm.1 ((Finset.mem_piAntidiag.1 he).2 p) hp,
                not_imp_comm.1 ((Finset.mem_piAntidiag.1 hf).2 p) hp]
          · rintro rfl _ _; rfl
        simp only [heq_iff]
        split_ifs with hef
        · subst hef; simp [sub_self, show (2 * T - T : ℂ) = (T : ℂ) by ring]; ring
        · simp
      have hsub_T : ∀ X Y : ℂ,
          (T : ℂ)⁻¹ * (2 : ℂ) ^ (-(m : ℤ)) * X - (2 : ℂ) ^ (-(m : ℤ)) * Y =
            (T : ℂ)⁻¹ * ((2 : ℂ) ^ (-(m : ℤ)) * X - (T : ℂ) * (2 : ℂ) ^ (-(m : ℤ)) * Y) :=
        fun X Y ↦ by field_simp [hTne]
      rw [← mul_assoc, hsub_T, hdiag_int, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp
    have hnorm_eq : |(∫ t, (primeDirichletRe S c t) ^ m ∂μ) -
          (if Even m then diagMoment S c (m / 2) else 0)| =
        ‖(((∫ t, (primeDirichletRe S c t) ^ m ∂μ) -
          (if Even m then diagMoment S c (m / 2) else 0) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_C, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hT.le, norm_zpow, Complex.norm_ofNat, zpow_neg, zpow_natCast]
    have hnorm_sum : ‖∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℂ) *
          ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
            if e = f then 0 else Coeff e * starRingEnd ℂ (Coeff f) *
              ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                ((AnalyticNumberTheory.linearCombo S freq f -
                  AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))‖ ≤
        (2 : ℝ) ^ m * (2 * C₀ ^ m * (M : ℝ) ^ (2 * m)) := by
      calc ‖∑ ℓ ∈ Finset.range (m + 1), _‖
          ≤ ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℝ) *
              ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
                ‖if e = f then 0 else Coeff e * starRingEnd ℂ (Coeff f) *
                  ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                    ((AnalyticNumberTheory.linearCombo S freq f -
                      AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun e _ ↦ norm_sum_le _ _)) (Nat.cast_nonneg _)
        _ ≤ ∑ ℓ ∈ Finset.range (m + 1), (m.choose ℓ : ℝ) *
              (2 * C₀ ^ m * (M : ℝ) ^ (2 * m)) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hℓm : ℓ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
            have hmℓ : m - ℓ ≤ m := Nat.sub_le m ℓ
            have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
            have hterm : ∀ e ∈ S.piAntidiag ℓ, ∀ f ∈ S.piAntidiag (m - ℓ),
                ‖if e = f then (0 : ℂ) else Coeff e * starRingEnd ℂ (Coeff f) *
                  ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                    ((AnalyticNumberTheory.linearCombo S freq f -
                      AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))‖ ≤
                ‖Coeff e‖ * ‖Coeff f‖ * (2 * (M : ℝ) ^ m) := fun e he f hf ↦ by
              split_ifs with hef
              · rw [norm_zero]; positivity
              · have hsep := one_div_pow_le_abs_linearCombo_log_sub_piAntidiag
                  hs hM hM_pos hℓm hmℓ he hf hef
                have hω : AnalyticNumberTheory.linearCombo S freq f -
                    AnalyticNumberTheory.linearCombo S freq e ≠ 0 := by
                  intro h0; rw [h0, abs_zero] at hsep
                  linarith [div_pos one_pos (pow_pos hM_posR m)]
                have hint_le : ‖∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                    ((AnalyticNumberTheory.linearCombo S freq f -
                      AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))‖ ≤
                    2 * (M : ℝ) ^ m := by
                  refine (norm_intervalIntegral_exp_I_mul_le hω).trans ?_
                  rw [div_le_iff₀ (abs_pos.2 hω)]
                  have hmul := mul_le_mul_of_nonneg_left hsep (by positivity : 0 ≤ 2 * (M : ℝ) ^ m)
                  have hcan : 2 * (M : ℝ) ^ m * (1 / (M : ℝ) ^ m) = 2 := by
                    field_simp [(pow_pos hM_posR m).ne']
                  linarith
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            have hsum_ef : (∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
                ‖if e = f then (0 : ℂ) else Coeff e * starRingEnd ℂ (Coeff f) *
                  ∫ t in T..(2 * T), Complex.exp (Complex.I * (t : ℂ) *
                    ((AnalyticNumberTheory.linearCombo S freq f -
                      AnalyticNumberTheory.linearCombo S freq e : ℝ) : ℂ))‖) ≤
                (∑ e ∈ S.piAntidiag ℓ, ‖Coeff e‖) *
                  (∑ f ∈ S.piAntidiag (m - ℓ), ‖Coeff f‖) * (2 * (M : ℝ) ^ m) := by
              calc ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ), _
                  ≤ ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ),
                      ‖Coeff e‖ * ‖Coeff f‖ * (2 * (M : ℝ) ^ m) :=
                    Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hterm e he f hf
                _ = (∑ e ∈ S.piAntidiag ℓ, ‖Coeff e‖) *
                      (∑ f ∈ S.piAntidiag (m - ℓ), ‖Coeff f‖) * (2 * (M : ℝ) ^ m) := by
                    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
                    rw [← Finset.sum_mul]
            have hCe : ∑ e ∈ S.piAntidiag ℓ, ‖Coeff e‖ ≤ (C₀ * (M : ℝ)) ^ ℓ := by
              have hrw : ∀ e : ℕ → ℕ, ‖Coeff e‖ =
                  (Nat.multinomial S e : ℝ) * ‖∏ p ∈ S, c p ^ e p‖ := fun e ↦ by
                dsimp only [Coeff]; rw [norm_mul, Complex.norm_natCast]
              simp_rw [hrw]
              exact sum_piAntidiag_norm_coeff_le hC₀ hc hM fun p hp ↦ (hs p hp).one_le
            have hCf : ∑ f ∈ S.piAntidiag (m - ℓ), ‖Coeff f‖ ≤ (C₀ * (M : ℝ)) ^ (m - ℓ) := by
              have hrw : ∀ f : ℕ → ℕ, ‖Coeff f‖ =
                  (Nat.multinomial S f : ℝ) * ‖∏ p ∈ S, c p ^ f p‖ := fun f ↦ by
                dsimp only [Coeff]; rw [norm_mul, Complex.norm_natCast]
              simp_rw [hrw]
              exact sum_piAntidiag_norm_coeff_le hC₀ hc hM fun p hp ↦ (hs p hp).one_le
            calc ∑ e ∈ S.piAntidiag ℓ, ∑ f ∈ S.piAntidiag (m - ℓ), _
                ≤ (C₀ * (M : ℝ)) ^ ℓ * (C₀ * (M : ℝ)) ^ (m - ℓ) * (2 * (M : ℝ) ^ m) :=
                  hsum_ef.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul hCe hCf (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                      (pow_nonneg (mul_nonneg hC₀ (Nat.cast_nonneg _)) _)) (by positivity))
              _ = (C₀ * (M : ℝ)) ^ m * (2 * (M : ℝ) ^ m) := by
                  rw [← pow_add, Nat.add_sub_of_le hℓm]
              _ = 2 * C₀ ^ m * (M : ℝ) ^ (2 * m) := by rw [mul_pow, pow_mul]; ring
        _ = (2 : ℝ) ^ m * (2 * C₀ ^ m * (M : ℝ) ^ (2 * m)) := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose m
    have h1 : T⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ‖∑ ℓ ∈ Finset.range (m + 1), _‖ ≤
        T⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (2 * C₀ ^ m * (M : ℝ) ^ (2 * m))) :=
      mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    refine h1.trans_eq ?_
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp [hT.ne', h2m]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]
    have hzero_fn : (fun t : ℝ ↦ (primeDirichletRe ∅ c t) ^ m) =
        if m = 0 then fun _ ↦ (1 : ℝ) else fun _ ↦ (0 : ℝ) := by
      funext t
      cases m <;> simp [primeDirichletRe]
    cases m with
    | zero =>
        have h0 : (0 : ℝ) ≤ 2 * C₀ ^ 0 * ((M : ℝ) ^ (2 * 0) / T) := by positivity
        simpa [primeDirichletRe, diagMoment_empty] using h0
    | succ n =>
        rw [hzero_fn, ite_eq_right (Nat.succ_ne_zero n), integral_zero]
        split_ifs with hev
        · have hdiv : (n + 1) / 2 ≠ 0 := by rcases hev with ⟨k, hk⟩; omega
          have h0 : (0 : ℝ) ≤ 2 * C₀ ^ (n + 1) * ((M : ℝ) ^ (2 * (n + 1)) / T) := by positivity
          simpa [diagMoment_empty, hdiv] using h0
        · simp only [sub_zero, abs_zero]
          positivity

private lemma coeff_combo_norm_le {σ h h' u u' : ℝ} (hσ : 0 ≤ σ) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
      (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ≤ |u| + |u'| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hnorm_σ : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hnorm_ih : ∀ a : ℝ, ‖(p : ℂ) ^ (-(Complex.I * (a : ℂ)))‖ = 1 := fun a ↦ by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp [Real.rpow_zero]
  rw [norm_mul]
  calc ‖(p : ℂ) ^ (-(σ : ℂ))‖ * ‖(u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
        (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h'))‖
      ≤ 1 * (‖(u : ℂ) * (p : ℂ) ^ (-(Complex.I * h))‖ +
          ‖(u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h'))‖) :=
        mul_le_mul hnorm_σ (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ = |u| + |u'| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_ih]
        ring

private lemma primeComboSum_eq_primeDirichletRe (K K' T h h' u u' t : ℝ) :
    primeComboSum K K' T h h' u u' t =
      primeDirichletRe ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
        (fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
          ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
            (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))) t := by
  rw [primeComboSum_def, primeDirichletRe]
  simp_rw [complexPrimeSum_def]
  have hfilt : ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < p) =
      (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp; exact Nat.cast_pos.2 hp.2.pos
  simp_rw [hfilt, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.mem_filter.1 hp).2.ne_zero
  have hadd1 : -((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) =
      -(sigmaZero K T : ℂ) + -(Complex.I * (h : ℂ)) + -(Complex.I * (t : ℂ)) := by ring
  have hadd2 : -((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h' : ℂ))) =
      -(sigmaZero K T : ℂ) + -(Complex.I * (h' : ℂ)) + -(Complex.I * (t : ℂ)) := by ring
  rw [hadd1, hadd2, Complex.cpow_add _ _ hp_ne, Complex.cpow_add _ _ hp_ne,
    Complex.cpow_add _ _ hp_ne, Complex.cpow_add _ _ hp_ne]
  ring

private lemma coeff_combo_norm_sq_eq {σ h h' u u' : ℝ} {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
      (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 =
      (p : ℝ) ^ (-(2 * σ)) *
        (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hnorm_σ : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.ofReal_re,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hcos_abs : Real.cos ((h' - h) * Real.log p) = Real.cos (|h - h'| * Real.log p) := by
    rcases le_or_gt 0 (h - h') with hle | hlt
    · rw [abs_of_nonneg hle, ← Real.cos_neg ((h - h') * Real.log p)]
      congr 1; ring
    · rw [abs_of_neg hlt]; congr 1; ring
  let z1 : ℂ := (u : ℂ) * (p : ℂ) ^ (-(Complex.I * h))
  let z2 : ℂ := (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h'))
  have hz1 : ‖z1‖ ^ 2 = u ^ 2 := by
    dsimp only [z1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hp.pos]
    simp [sq_abs]
  have hz2 : ‖z2‖ ^ 2 = u' ^ 2 := by
    dsimp only [z2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hp.pos]
    simp [sq_abs]
  have hz12 : (z1 * starRingEnd ℂ z2).re = u * u' * Real.cos (|h - h'| * Real.log p) := by
    dsimp only [z1, z2]
    rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hp_ne,
      Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_conj, ← Complex.natCast_log]
    have hconj : starRingEnd ℂ ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h' : ℂ))) =
        (Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, show ((u : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h : ℂ)))) *
        ((u' : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)))) =
        ((u * u' : ℝ) : ℂ) * Complex.exp (((h' - h) * Real.log (p : ℝ) : ℝ) * Complex.I) by
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      push_cast; congr 2; ring]
    rw [Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos_abs]
    ring
  have hsum_norm : ‖z1 + z2‖ ^ 2 =
      u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p) := by
    have hc : ((‖z1 + z2‖ ^ 2 : ℝ) : ℂ) = (z1 + z2) * starRingEnd ℂ (z1 + z2) := by
      rw [Complex.mul_conj']; push_cast; rfl
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, map_add, add_mul, mul_add, Complex.add_re] at hre
    have h1 : (z1 * starRingEnd ℂ z1).re = u ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hz1]
    have h2 : (z2 * starRingEnd ℂ z2).re = u' ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hz2]
    have h21 : (z2 * starRingEnd ℂ z1).re = (z1 * starRingEnd ℂ z2).re := by
      rw [← Complex.conj_re (z2 * starRingEnd ℂ z1), map_mul, RingHomCompTriple.comp_apply]
      simp [RingHom.id_apply, mul_comm]
    rw [h1, h2, h21, hz12] at hre
    linarith
  rw [norm_mul, mul_pow, hnorm_σ, hsum_norm]

private lemma half_sum_norm_sq_combo_eq (K K' T h h' u u' : ℝ) :
    (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ‖(p : ℂ) ^ (-(sigmaZero K T : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
          (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 =
      primeSumVar1 K K' T h h' u u' := by
  rw [primeSumVar1_def, primeSumVar_def]
  have hfilt : ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < p) =
      (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp; exact Nat.cast_pos.2 hp.2.pos
  rw [hfilt]
  congr 1
  exact Finset.sum_congr rfl fun p hp ↦ coeff_combo_norm_sq_eq (Finset.mem_filter.1 hp).2

/-! ### Part 2: Moment Expansions (Lemma 5) and `diagMoment` Bounds -/

/-- Deterministic odd-moment bound for `primeComboSum` valid whenever `0 < T`, `0 ≤ σ₀`, and
`0 ≤ Y`. -/
theorem abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
    {K K' T : ℝ} (hT : 0 < T) (hσ : 0 ≤ sigmaZero K T) (hY : 0 ≤ paramY K' T)
    {m : ℕ} (hm : Odd m) (u u' h h' : ℝ) :
    |∫ t, (primeComboSum K K' T h h' u u' t) ^ m
        ∂(TauCeti.Probability.uniformMeasure T (2 * T))| ≤
      2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T) := by
  set S₁ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp ↦ (Finset.mem_filter.1 hp).2
  have hM : ∀ p ∈ S₁, p ≤ ⌊paramY K' T⌋₊ := fun p hp ↦ Finset.mem_Iic.1 (Finset.mem_filter.1 hp).1
  have hc : ∀ p ∈ S₁, ‖c p‖ ≤ |u| + |u'| := fun p hp ↦ coeff_combo_norm_le hσ (hS₁ p hp)
  have hbd := abs_integral_uniformMeasure_primeDirichletRe_pow_sub_le hS₁ hM c
    (by positivity) hc hT m
  rw [ite_eq_right (Nat.not_even_iff_odd.2 hm), sub_zero] at hbd
  simp_rw [primeComboSum_eq_primeDirichletRe]
  refine hbd.trans ?_
  have hfloor : (⌊paramY K' T⌋₊ : ℝ) ≤ paramY K' T := Nat.floor_le hY
  have hpow : ((⌊paramY K' T⌋₊ : ℝ) ^ (2 * m)) / T ≤ (paramY K' T) ^ (2 * m) / T :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor _) hT.le
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Odd moments of `primeComboSum` under `uniformMeasure T (2 * T)` are at most
`2 * (|u| + |u'|) ^ m * (Y ^ (2 * m) / T)`. -/
theorem abs_integral_uniformMeasure_primeComboSum_pow_odd_le
    {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') {m : ℕ} (hm : Odd m) (u u' h h' : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      |∫ t, (primeComboSum K K' T h h' u u' t) ^ m
          ∂(TauCeti.Probability.uniformMeasure T (2 * T))| ≤
        2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'] with T hT ⟨hσ, _⟩ ⟨h2Y, _⟩
  exact abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
    hT (by linarith) (by linarith) hm u u' h h'

/-- Deterministic even-moment diagonal expansion for `primeComboSum` valid whenever `0 < T`,
`0 ≤ σ₀`, and `0 ≤ Y`. -/
theorem abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
    {K K' T : ℝ} (hT : 0 < T) (hσ : 0 ≤ sigmaZero K T) (hY : 0 ≤ paramY K' T)
    (k : ℕ) (u u' h h' : ℝ) :
    |(∫ t, (primeComboSum K K' T h h' u u' t) ^ (2 * k)
        ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
      diagMoment ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
        (fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
          ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
           (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))) k| ≤
      2 * (|u| + |u'|) ^ (2 * k) * ((paramY K' T) ^ (4 * k) / T) := by
  set S₁ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp ↦ (Finset.mem_filter.1 hp).2
  have hM : ∀ p ∈ S₁, p ≤ ⌊paramY K' T⌋₊ := fun p hp ↦ Finset.mem_Iic.1 (Finset.mem_filter.1 hp).1
  have hc : ∀ p ∈ S₁, ‖c p‖ ≤ |u| + |u'| := fun p hp ↦ coeff_combo_norm_le hσ (hS₁ p hp)
  have hbd := abs_integral_uniformMeasure_primeDirichletRe_pow_sub_le hS₁ hM c
    (by positivity) hc hT (2 * k)
  rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega] at hbd
  simp_rw [primeComboSum_eq_primeDirichletRe]
  refine hbd.trans ?_
  have hfloor : (⌊paramY K' T⌋₊ : ℝ) ≤ paramY K' T := Nat.floor_le hY
  have hpow : ((⌊paramY K' T⌋₊ : ℝ) ^ (2 * (2 * k))) / T ≤ (paramY K' T) ^ (4 * k) / T := by
    rw [show 2 * (2 * k) = 4 * k by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor _) hT.le
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Even moments of `primeComboSum` under `uniformMeasure T (2 * T)` equal `diagMoment` up to
`2 * (|u| + |u'|) ^ (2 * k) * (Y ^ (4 * k) / T)`. -/
theorem abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le
    {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') (k : ℕ) (u u' h h' : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      |(∫ t, (primeComboSum K K' T h h' u u' t) ^ (2 * k)
          ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
        diagMoment ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
          (fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
            ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
             (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))) k| ≤
        2 * (|u| + |u'|) ^ (2 * k) * ((paramY K' T) ^ (4 * k) / T) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'] with T hT ⟨hσ, _⟩ ⟨h2Y, _⟩
  exact abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
    hT (by linarith) (by linarith) k u u' h h'

private lemma sum_piAntidiag_prod_div_factorial (S : Finset ℕ) (a : ℕ → ℝ) (q : ℕ) :
    ∑ e ∈ S.piAntidiag q, ∏ p ∈ S, a p ^ e p / ((e p).factorial : ℝ) =
      (∑ p ∈ S, a p) ^ q / (q.factorial : ℝ) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hspec : (∏ p ∈ S, ((e p).factorial : ℝ)) * (Nat.multinomial S e : ℝ) =
      (q.factorial : ℝ) := by
    have hm := Nat.multinomial_spec S e
    rw [(Finset.mem_piAntidiag.1 he).1] at hm
    exact_mod_cast hm
  have hq_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)
  have hprod_ne : (∏ p ∈ S, ((e p).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, div_eq_div_iff hprod_ne hq_ne, mul_assoc, mul_left_comm _ _ _,
    ← hspec]
  ring

private lemma gaussian_moment_eq_sum_piAntidiag (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k =
      (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
        ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) := by
  rw [sum_piAntidiag_prod_div_factorial S (fun p ↦ ‖c p‖ ^ 2) k, mul_pow,
    show (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
  have h2 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(2 * k : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero]
    congr 1; omega
  calc (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((2 : ℝ) ^ (-(k : ℤ)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k)
      = ((2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-(k : ℤ))) * ((2 * k).factorial : ℝ) *
          ((∑ p ∈ S, ‖c p‖ ^ 2) ^ k / (k.factorial : ℝ)) := by ring
    _ = _ := by rw [h2]

/-- Uniform Gaussian-moment upper bound on `diagMoment`. -/
theorem diagMoment_le_factorial_mul_pow (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    diagMoment S c k ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
  rw [diagMoment_def, gaussian_moment_eq_sum_piAntidiag]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
  refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p _ ↦ ?_
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ((e p).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (e p))
  nlinarith

/-- Explicit difference bound between `diagMoment` and the Gaussian `2k`-th moment: exact `0` for
`k < 2`, and `O_k((∑ ‖c p‖^4) * V^{k-2})` for `k ≥ 2`. -/
theorem abs_diagMoment_sub_gaussian_moment_le (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    |diagMoment S c k -
      (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k| ≤
      if k < 2 then 0 else
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          ((k * (k - 1) : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 4)) *
          ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) := by
  classical
  have hle := diagMoment_le_factorial_mul_pow S c k
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), diagMoment_def,
    gaussian_moment_eq_sum_piAntidiag, ← mul_sub, ← Finset.sum_sub_distrib]
  by_cases hk : k < 2
  · rw [ite_eq_left hk]
    have hzero : ∀ e ∈ S.piAntidiag k,
        (∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)) -
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2) = 0 := fun e he ↦ by
      have hsum := (Finset.mem_piAntidiag.1 he).1
      have hle1 : ∀ p ∈ S, e p ≤ 1 := fun p hp ↦ by
        have hp_le := Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) hp
        rw [hsum] at hp_le
        omega
      have hfact : ∀ p ∈ S, ((e p).factorial : ℝ) ^ 2 = ((e p).factorial : ℝ) := fun p hp ↦ by
        have := hle1 p hp
        interval_cases e p <;> norm_num
      have heq_prod : (∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2)) =
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) :=
        Finset.prod_congr rfl fun p hp ↦ by rw [hfact p hp]
      rw [heq_prod, sub_self]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · rw [ite_eq_right hk]
    have hk2 : 2 ≤ k := le_of_not_gt hk
    let F := (S.piAntidiag k).filter (fun e : ℕ → ℕ ↦ ∃ p₀ ∈ S, 2 ≤ e p₀)
    have hterm_le : ∀ e ∈ S.piAntidiag k,
        (∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)) -
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2) ≤
          if e ∈ F then ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) else 0 := by
      intro e he
      by_cases heF : e ∈ F
      · rw [ite_eq_left heF]
        linarith [Finset.prod_nonneg (s := S) (fun p _ ↦
          div_nonneg (pow_nonneg (sq_nonneg ‖c p‖) (e p)) (sq_nonneg ((e p).factorial : ℝ)))]
      · rw [ite_eq_right heF]
        have hle1 : ∀ p ∈ S, e p ≤ 1 := fun p hp ↦ by
          by_contra hgt
          exact heF (Finset.mem_filter.2 ⟨he, ⟨p, hp, by omega⟩⟩)
        have hfact : ∀ p ∈ S, ((e p).factorial : ℝ) ^ 2 = ((e p).factorial : ℝ) := fun p hp ↦ by
          have := hle1 p hp
          interval_cases e p <;> norm_num
        have heq_prod : (∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2)) =
            ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) :=
          Finset.prod_congr rfl fun p hp ↦ by rw [hfact p hp]
        rw [heq_prod, sub_self]
    have hsum_F : ∑ e ∈ S.piAntidiag k, ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)) -
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2)) ≤
        ∑ p₀ ∈ S, ∑ e ∈ (S.piAntidiag k).filter (fun e ↦ 2 ≤ e p₀),
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) := by
      calc ∑ e ∈ S.piAntidiag k, _ ≤
            ∑ e ∈ S.piAntidiag k,
              (if e ∈ F then ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ e ∈ F, ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext e; simp [F]) fun _ _ ↦ rfl
        _ ≤ ∑ e ∈ F, ∑ p₀ ∈ S,
              if 2 ≤ e p₀ then ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) else 0 := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            obtain ⟨p₀, hp₀, h2e⟩ := (Finset.mem_filter.1 he).2
            have h1 := Finset.single_le_sum (s := S) (f := fun p ↦
              if 2 ≤ e p then ∏ q ∈ S, (‖c q‖ ^ 2) ^ e q / ((e q).factorial : ℝ) else 0)
              (fun p _ ↦ by split_ifs <;> positivity) hp₀
            rwa [ite_eq_left h2e] at h1
        _ ≤ ∑ e ∈ S.piAntidiag k, ∑ p₀ ∈ S,
              if 2 ≤ e p₀ then ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ p₀ ∈ S, ∑ e ∈ (S.piAntidiag k).filter (fun e ↦ 2 ≤ e p₀),
              ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
            rw [← Finset.sum_filter]
    have hp₀_bound : ∀ p₀ ∈ S,
        ∑ e ∈ (S.piAntidiag k).filter (fun e ↦ 2 ≤ e p₀),
          ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) ≤
        ‖c p₀‖ ^ 4 * ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
      intro p₀ hp₀
      rw [← sum_piAntidiag_prod_div_factorial S (fun p ↦ ‖c p‖ ^ 2) (k - 2), Finset.mul_sum]
      calc ∑ e ∈ (S.piAntidiag k).filter (fun e ↦ 2 ≤ e p₀),
            ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)
          ≤ ∑ e ∈ (S.piAntidiag k).filter (fun e ↦ 2 ≤ e p₀),
              ‖c p₀‖ ^ 4 * ∏ p ∈ S,
                (‖c p‖ ^ 2) ^ Function.update e p₀ (e p₀ - 2) p /
                  ((Function.update e p₀ (e p₀ - 2) p).factorial : ℝ) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            have h2 := (Finset.mem_filter.1 he).2
            rw [← Finset.mul_prod_erase S _ hp₀, ← Finset.mul_prod_erase S _ hp₀]
            have hprod_rest : (∏ p ∈ S.erase p₀,
                (‖c p‖ ^ 2) ^ Function.update e p₀ (e p₀ - 2) p /
                  ((Function.update e p₀ (e p₀ - 2) p).factorial : ℝ)) =
                ∏ p ∈ S.erase p₀, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) :=
              Finset.prod_congr rfl fun p hp ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
            rw [Function.update_self, hprod_rest,
              show ‖c p₀‖ ^ 4 * ((‖c p₀‖ ^ 2) ^ (e p₀ - 2) / ((e p₀ - 2).factorial : ℝ) *
                ∏ p ∈ S.erase p₀, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)) =
                (‖c p₀‖ ^ 4 * (‖c p₀‖ ^ 2) ^ (e p₀ - 2) / ((e p₀ - 2).factorial : ℝ)) *
                ∏ p ∈ S.erase p₀, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ) by ring]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
            rw [show ‖c p₀‖ ^ 4 * (‖c p₀‖ ^ 2) ^ (e p₀ - 2) =
                (‖c p₀‖ ^ 2) ^ 2 * (‖c p₀‖ ^ 2) ^ (e p₀ - 2) by ring,
              ← pow_add, show 2 + (e p₀ - 2) = e p₀ by omega]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact_mod_cast Nat.factorial_le (Nat.sub_le (e p₀) 2)
        _ = ∑ e' ∈ S.piAntidiag (k - 2),
              ‖c p₀‖ ^ 4 * ∏ p ∈ S, (‖c p‖ ^ 2) ^ e' p / ((e' p).factorial : ℝ) := by
            refine Finset.sum_nbij' (fun e ↦ Function.update e p₀ (e p₀ - 2))
              (fun e' ↦ Function.update e' p₀ (e' p₀ + 2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
            · intro e he
              rcases Finset.mem_filter.1 he with ⟨he_anti, h2⟩
              rcases Finset.mem_piAntidiag.1 he_anti with ⟨hsum, hsupp⟩
              rw [Finset.mem_piAntidiag]
              refine ⟨?_, fun p hp ↦ ?_⟩
              · change ∑ p ∈ S, Function.update e p₀ (e p₀ - 2) p = k - 2
                change ∑ p ∈ S, e p = k at hsum
                have hsplit := Finset.add_sum_erase S e hp₀
                have hsplit' := Finset.add_sum_erase S (Function.update e p₀ (e p₀ - 2)) hp₀
                have hupd_eq : ∑ p ∈ S.erase p₀, Function.update e p₀ (e p₀ - 2) p =
                    ∑ p ∈ S.erase p₀, e p := Finset.sum_congr rfl fun p hp ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hp) _ e
                rw [Function.update_self, hupd_eq] at hsplit'
                omega
              · by_cases hpp₀ : p = p₀
                · subst hpp₀; exact hp₀
                · rw [Function.update_of_ne hpp₀] at hp; exact hsupp p hp
            · intro e' he'
              rcases Finset.mem_piAntidiag.1 he' with ⟨hsum, hsupp⟩
              refine Finset.mem_filter.2 ⟨Finset.mem_piAntidiag.2 ⟨?_, fun p hp ↦ ?_⟩, ?_⟩
              · change ∑ p ∈ S, Function.update e' p₀ (e' p₀ + 2) p = k
                change ∑ p ∈ S, e' p = k - 2 at hsum
                have hsplit := Finset.add_sum_erase S e' hp₀
                have hsplit' := Finset.add_sum_erase S (Function.update e' p₀ (e' p₀ + 2)) hp₀
                have hupd_eq : ∑ p ∈ S.erase p₀, Function.update e' p₀ (e' p₀ + 2) p =
                    ∑ p ∈ S.erase p₀, e' p := Finset.sum_congr rfl fun p hp ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hp) _ e'
                rw [Function.update_self, hupd_eq] at hsplit'
                omega
              · by_cases hpp₀ : p = p₀
                · subst hpp₀; exact hp₀
                · rw [Function.update_of_ne hpp₀] at hp; exact hsupp p hp
              · rw [Function.update_self]; omega
            · intro e he
              have h2 := (Finset.mem_filter.1 he).2
              ext p; by_cases hpp₀ : p = p₀
              · subst hpp₀; simp [Function.update_self]; omega
              · simp [Function.update_of_ne hpp₀]
            · intro e' _
              ext p; by_cases hpp₀ : p = p₀
              · subst hpp₀; simp [Function.update_self]
              · simp [Function.update_of_ne hpp₀]
    have htotal : (∑ e ∈ S.piAntidiag k,
          ((∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / ((e p).factorial : ℝ)) -
            ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p / (((e p).factorial : ℝ) ^ 2))) ≤
        (∑ p₀ ∈ S, ‖c p₀‖ ^ 4) * ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
      calc ∑ e ∈ S.piAntidiag k, _ ≤ ∑ p₀ ∈ S,
            ‖c p₀‖ ^ 4 * ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)) :=
          hsum_F.trans (Finset.sum_le_sum hp₀_bound)
        _ = (∑ p₀ ∈ S, ‖c p₀‖ ^ 4) *
              ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
            rw [← Finset.sum_mul]
    have hmul_tot := mul_le_mul_of_nonneg_left htotal
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ))
    have hpow2 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) =
        4 * (2 : ℝ) ^ (-(2 * k : ℤ)) := by
      have hsub : -((k - 2 : ℕ) : ℤ) = -(k : ℤ) + 2 := by omega
      rw [← zpow_add₀ two_ne_zero, hsub, show -(k : ℤ) + (-(k : ℤ) + 2) = 2 + -(2 * k : ℤ) by ring,
        zpow_add₀ two_ne_zero]
      norm_num
    have hfact_k : (k.factorial : ℝ) = (k * (k - 1) : ℝ) * ((k - 2).factorial : ℝ) := by
      have hnat : k.factorial = k * (k - 1) * (k - 2).factorial := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
        simp [Nat.factorial_succ, mul_assoc]
      have hcast : (k.factorial : ℝ) = ((k * (k - 1) : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hne_km2 : ((k - 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - 2))
    have hrhs_eq :
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
            ((k * (k - 1) : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 4)) *
            ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) =
          4 * ((2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
            ((∑ p₀ ∈ S, ‖c p₀‖ ^ 4) *
              ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)))) := by
      rw [mul_pow, show (1 / 2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
      calc (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
            ((k * (k - 1) : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 4)) *
            ((2 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2))
          = ((2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k - 2 : ℕ) : ℤ))) *
              ((2 * k).factorial : ℝ) *
              ((∑ p ∈ S, ‖c p‖ ^ 4) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) *
                ((k * (k - 1) : ℝ) / (k.factorial : ℝ))) := by ring
        _ = 4 * ((2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
              ((∑ p₀ ∈ S, ‖c p₀‖ ^ 4) *
                ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ)))) := by
            rw [hpow2, hfact_k]
            have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
              have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
              linarith
            field_simp [hne_km2, hk_ne, hk1_ne]
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) *
        ((∑ p₀ ∈ S, ‖c p₀‖ ^ 4) * ((∑ p ∈ S, ‖c p‖ ^ 2) ^ (k - 2) / ((k - 2).factorial : ℝ))) := by
      positivity
    linarith


end
end SelbergCLT
end Papers.arxiv_2212_01411
