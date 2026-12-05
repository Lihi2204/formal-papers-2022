module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.BivariateGamma
public import Papers.arxiv_2206_02201.LaguerrePolynomials

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Laguerre–Gamma Moments and Bivariate Gamma MGF and Difference Moments

Formalization of the Laguerre–Gamma cross-moments `H_{j, n}`,
exponential Laguerre moments `m_n(t)`, bivariate Gamma joint moment generating function `g(t)`,
and difference moments `E[(X - Y)^n]` for Paweł J. Szabłowski, *Polynomial
identities that involve binomial coefficients, double and rising factorials and their probabilistic
interpretations and proofs* (`arXiv:2206.02201`, Section 3.1 Case 2), in Lean with standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_02201

open Filter MeasureTheory Polynomial ProbabilityTheory Set

open scoped ENNReal Nat NNReal Topology

/-! ### 1. Laguerre–Gamma cross-moments `H_{j, n}` and exponential Laguerre moments `m_n(t)` -/

/-- The `(j, n)` Laguerre–Gamma cross-moment `H_{j, n} = E[X ^ j * lₙ(X | β)]` (`\label{defH}`,
lines 623–625) under the unit-rate Gamma measure `gammaMeasure β 1`. -/
def gammaMomentLaguerre (β : ℝ) (j n : ℕ) : ℝ :=
  ∫ x, x ^ j * normGenLaguerre β n x ∂(gammaMeasure β 1)

/-- Definitional expansion of `gammaMomentLaguerre`. -/
theorem gammaMomentLaguerre_def (β : ℝ) (j n : ℕ) :
    gammaMomentLaguerre β j n = ∫ x, x ^ j * normGenLaguerre β n x ∂(gammaMeasure β 1) := by
  rfl

/-- Closed-form evaluation `H_{j, n} = (-1)^n * j.choose n * (β)^{(j)} * √(n! / (β)^{(n)})`
(`\label{HjnG}`, line 635) for `0 < β`, proved directly from the monomial Laguerre expansion
`\label{xL}` and Laguerre orthogonality `\label{ortL}`. -/
theorem gammaMomentLaguerre_eq {β : ℝ} (hβ : 0 < β) (j n : ℕ) :
    gammaMomentLaguerre β j n =
      (-1 : ℝ) ^ n * (j.choose n : ℝ) * (ascPochhammer ℝ j).eval β *
        Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) := by
  have hPne : ∀ k ≤ j, (ascPochhammer ℝ k).eval β ≠ 0 :=
    fun k _ ↦ (ascPochhammer_eval_pos_of_pos hβ k).ne'
  have hsqrt : (fun x : ℝ ↦ x ^ j * normGenLaguerre β n x) =
      fun x : ℝ ↦ Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        ((j.factorial : ℝ) * ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ k * ((ascPochhammer ℝ j).eval β /
            (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
            ((genLaguerre β k).eval x * (genLaguerre β n).eval x)) := by
    ext x
    rw [normGenLaguerre_def, pow_eq_sum_genLaguerre x j hPne,
      show ((j.factorial : ℝ) * ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k * ((ascPochhammer ℝ j).eval β /
          (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
          (genLaguerre β k).eval x) *
        (Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) * (genLaguerre β n).eval x) =
        Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) * ((j.factorial : ℝ) *
          ((∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * ((ascPochhammer ℝ j).eval β /
            (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
            (genLaguerre β k).eval x) * (genLaguerre β n).eval x)) by ring,
      Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint_prod : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ (genLaguerre β k).eval x * (genLaguerre β n).eval x)
        (gammaMeasure β 1) := fun k ↦ by
    simpa only [eval_mul] using
      integrable_poly_eval_gammaMeasure_one hβ (genLaguerre β k * genLaguerre β n)
  rw [gammaMomentLaguerre_def, hsqrt, integral_const_mul, integral_const_mul]
  rw [integral_finsetSum (Finset.range (j + 1)) fun k _ ↦ (hint_prod k).const_mul _]
  have hterms :
      (∑ k ∈ Finset.range (j + 1),
        ∫ x, (-1 : ℝ) ^ k * ((ascPochhammer ℝ j).eval β /
          (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
          ((genLaguerre β k).eval x * (genLaguerre β n).eval x) ∂(gammaMeasure β 1)) =
      ∑ k ∈ Finset.range (j + 1),
        if k = n then
          (-1 : ℝ) ^ n * ((ascPochhammer ℝ j).eval β /
            (((j - n).factorial : ℝ) * (n.factorial : ℝ)))
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_genLaguerre_mul_genLaguerre_gammaMeasure_one hβ k n]
    split_ifs with hkn
    · subst hkn
      have hPn : (ascPochhammer ℝ k).eval β ≠ 0 := (ascPochhammer_eval_pos_of_pos hβ k).ne'
      field_simp
    · rw [mul_zero]
  rw [hterms, Finset.sum_ite_eq' (Finset.range (j + 1)) n]
  by_cases hnj : n ≤ j
  · have hmem : n ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnj)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
    have hchoose : (j.choose n : ℝ) * (n.factorial : ℝ) * ((j - n).factorial : ℝ) =
        (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnj
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjnf : ((j - n).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - n))
    rw [← hchoose]
    field_simp
  · have hnot : n ∉ Finset.range (j + 1) := by
      rw [Finset.mem_range]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnj), Nat.cast_zero]
    ring

/-- Orthogonality vanishing `H_{j, n} = 0` whenever `j < n` (line 542). -/
theorem gammaMomentLaguerre_eq_zero_of_lt {β : ℝ} (hβ : 0 < β) {j n : ℕ} (hjn : j < n) :
    gammaMomentLaguerre β j n = 0 := by
  rw [gammaMomentLaguerre_eq hβ j n, Nat.choose_eq_zero_of_lt hjn, Nat.cast_zero]; ring

private lemma gammaWeight_one_mul_pow_mul_exp {β t x : ℝ} (hx : 0 < x) (k : ℕ) :
    1 ^ β / Real.Gamma β * x ^ (β - 1) * Real.exp (-(1 * x)) * (x ^ k * Real.exp (t * x)) =
      (1 / Real.Gamma β) * (x ^ (β + (k : ℝ) - 1) * Real.exp (-((1 - t) * x))) := by
  have hpow : x ^ (β - 1) * x ^ k = x ^ (β + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
  have hexp : Real.exp (-(1 * x)) * Real.exp (t * x) = Real.exp (-((1 - t) * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.one_rpow]
  calc
    1 / Real.Gamma β * x ^ (β - 1) * Real.exp (-(1 * x)) * (x ^ k * Real.exp (t * x))
      = (1 / Real.Gamma β) * ((x ^ (β - 1) * x ^ k) *
          (Real.exp (-(1 * x)) * Real.exp (t * x))) := by ring
    _ = (1 / Real.Gamma β) * (x ^ (β + (k : ℝ) - 1) * Real.exp (-((1 - t) * x))) := by
        rw [hpow, hexp]

private lemma integrable_pow_mul_exp_gammaMeasure_one {β t : ℝ} (hβ : 0 < β) (ht : t < 1)
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (t * x)) (gammaMeasure β 1) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hβ zero_lt_one]
  simp only [smul_eq_mul]
  refine IntegrableOn.congr_fun ?_
    (fun x hx ↦ (gammaWeight_one_mul_pow_mul_exp hx k).symm) measurableSet_Ioi
  have hkernel :
      IntegrableOn (fun x : ℝ ↦ x ^ (β + (k : ℝ) - 1) * Real.exp (-((1 - t) * x))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
        (s := β + (k : ℝ) - 1) (b := 1 - t) (by linarith) one_pos (sub_pos.mpr ht))
  exact hkernel.const_mul _

private lemma integral_pow_mul_exp_gammaMeasure_one {β t : ℝ} (hβ : 0 < β) (ht : t < 1)
    (k : ℕ) :
    ∫ x, x ^ k * Real.exp (t * x) ∂(gammaMeasure β 1) =
      (ascPochhammer ℝ k).eval β / (1 - t) ^ (β + k) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hβ zero_lt_one]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ gammaWeight_one_mul_pow_mul_exp hx k),
    integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < β + (k : ℝ)) h1t]
  conv_lhs => simp only [one_div]; rw [Real.inv_rpow h1t.le]
  rw [ascPochhammer_eval_eq_Gamma_div_real hβ k]; ring

/-- **Exponential Laguerre moments `m_n(t)` (lines 641–681).** For `0 < β` and `t < 1`,
`∫ x, lₙ(x | β) * exp (t * x) ∂(gammaMeasure β 1)` equals
`(-1) ^ n * √(n! / (β)^{(n)}) * (t ^ n * (β)^{(n)} / (n! * (1 - t) ^ (β + n)))`. -/
theorem integral_normGenLaguerre_mul_exp_gammaMeasure_one {β t : ℝ} (hβ : 0 < β) (ht : t < 1)
    (n : ℕ) :
    ∫ x, normGenLaguerre β n x * Real.exp (t * x) ∂(gammaMeasure β 1) =
      (-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        (t ^ n * (ascPochhammer ℝ n).eval β / ((n.factorial : ℝ) * (1 - t) ^ (β + n))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hpull : (fun x : ℝ ↦ normGenLaguerre β n x * Real.exp (t * x)) =
      fun x : ℝ ↦ Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        ((genLaguerre β n).eval x * Real.exp (t * x)) := by
    ext x; rw [normGenLaguerre_def]; ring
  rw [hpull, integral_const_mul]
  have hexp : (fun x : ℝ ↦ (genLaguerre β n).eval x * Real.exp (t * x)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) *
          (x ^ k * Real.exp (t * x)) := by
    ext x
    rw [genLaguerre_eval_eq_sum_ascPochhammer β n x fun k _ ↦
        (ascPochhammer_eval_pos_of_pos hβ k).ne', Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
    (integrable_pow_mul_exp_gammaMeasure_one hβ ht k).const_mul _]
  have hterm :
      (∑ k ∈ Finset.range (n + 1),
          ∫ x, (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
            (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) *
            (x ^ k * Real.exp (t * x)) ∂(gammaMeasure β 1)) =
        ((ascPochhammer ℝ n).eval β / ((n.factorial : ℝ) * (1 - t) ^ β)) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-(1 / (1 - t))) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_const_mul, integral_pow_mul_exp_gammaMeasure_one hβ ht k,
      Real.rpow_add h1t, Real.rpow_natCast]
    have hPk : (ascPochhammer ℝ k).eval β ≠ 0 := (ascPochhammer_eval_pos_of_pos hβ k).ne'
    have hchoose : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have h1tβ : (1 - t) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1t β).ne'
    have h1tk : (1 - t) ^ k ≠ 0 := (pow_pos h1t k).ne'
    have hnegpow : (-(1 / (1 - t))) ^ k = (-1 : ℝ) ^ k / (1 - t) ^ k := by
      rw [show -(1 / (1 - t)) = (-1 : ℝ) * (1 - t)⁻¹ by ring, mul_pow, inv_pow, div_eq_mul_inv]
    rw [hnegpow]; field_simp; rw [← hchoose]; ring
  rw [hterm]
  have hbin : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-(1 / (1 - t))) ^ k) =
      (-1 : ℝ) ^ n * (t ^ n / (1 - t) ^ n) := by
    have h := add_pow (-(1 / (1 - t))) (1 : ℝ) n
    simp only [one_pow, mul_one, mul_comm _ ((n.choose _ : ℝ))] at h
    rw [← h, show -(1 / (1 - t)) + 1 = (-1 : ℝ) * (t / (1 - t)) by field_simp [h1t.ne']; ring,
      mul_pow, div_pow]
  rw [hbin, Real.rpow_add h1t, Real.rpow_natCast]; ring

/-- Negative binomial series `∑_j (β)^{(j)} x^j / j! = (1 - x)^{-β}` for `|x| < 1`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_pow (β : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * x ^ n)
      ((1 - x) ^ (-β)) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hnn : ‖x‖₊ < 1 := NNReal.coe_lt_coe.mp (by simpa [Real.norm_eq_abs] using hx)
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum (y := x)
    (by simpa [eNorm_eq_nnNorm] using hnn)
  rw [zero_add, one_div, ← Real.rpow_neg hx1.le] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hchoose : (n.factorial : ℝ) * Ring.choose (β + (n : ℝ) - 1) n =
      (ascPochhammer ℝ n).eval β := by
    have hsmeval : (descPochhammer ℤ n).smeval (β + (n : ℝ) - 1) =
        (descPochhammer ℝ n).eval (β + (n : ℝ) - 1) := by
      rw [eval_eq_smeval, ← descPochhammer_map (Int.castRingHom ℝ)]
      induction (descPochhammer ℤ n) using Polynomial.induction_on' with
      | add p q hp hq => simp [smeval_add, hp, hq]
      | monomial k c => simp [Polynomial.map_monomial, smeval_monomial, zsmul_eq_mul]
    rw [show β = (β + (n : ℝ) - 1) - (n : ℝ) + 1 by ring, ← descPochhammer_eval_eq_ascPochhammer,
      ← hsmeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
    congr 2; ring
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hchoose]; field_simp

/-- **Hardy–Hille / Lancaster MGF series `g(t)` (lines 685–703).** For `0 < β`, `|ρ| < 1`,
`|t| < 1`, and `|t| ^ 2 * (1 + |ρ|) < 1`, the Laguerre–exponential moment series
`∑ n, ρ ^ n * m_n(t) * m_n(-t)` converges to `(1 - t ^ 2 * (1 - ρ)) ^ (-β)`. -/
theorem hasSum_pow_mul_exp_laguerre_moment {β ρ t : ℝ} (hβ : 0 < β) (hρ : |ρ| < 1) (ht : |t| < 1)
    (htρ : |t| ^ 2 * (1 + |ρ|) < 1) :
    HasSum
      (fun n : ℕ ↦
        ρ ^ n *
          (∫ x, normGenLaguerre β n x * Real.exp (t * x) ∂(gammaMeasure β 1)) *
          (∫ y, normGenLaguerre β n y * Real.exp (-t * y) ∂(gammaMeasure β 1)))
      ((1 - t ^ 2 * (1 - ρ)) ^ (-β)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (abs_lt.mp hρ).2
  have ht1 : t < 1 := (abs_lt.mp ht).2
  have hnt1 : -t < 1 := neg_lt.mp (abs_lt.mp ht).1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t]
  have htρ' : t ^ 2 * (1 + |ρ|) < 1 := by simpa only [sq_abs] using htρ
  have h1t2ρ : 0 < 1 - t ^ 2 * (1 - ρ) := by
    have hle : 1 - ρ ≤ 1 + |ρ| := by linarith [neg_le_abs ρ]
    nlinarith [sq_nonneg t]
  set u : ℝ := -(ρ * t ^ 2 / (1 - t ^ 2))
  have hu : |u| < 1 := by
    dsimp only [u]
    rw [abs_neg, abs_div, abs_mul, abs_of_pos h1t2, div_lt_one h1t2, abs_pow, sq_abs]; linarith
  have h1u : 0 < 1 - u := by
    dsimp only [u]
    rw [sub_neg_eq_add, one_add_div h1t2.ne',
      show 1 - t ^ 2 + ρ * t ^ 2 = 1 - t ^ 2 * (1 - ρ) by ring]
    exact div_pos h1t2ρ h1t2
  have hprod : (1 - t ^ 2) ^ (-β) * (1 - u) ^ (-β) = (1 - t ^ 2 * (1 - ρ)) ^ (-β) := by
    rw [← Real.mul_rpow h1t2.le h1u.le]; congr 1; dsimp only [u]; field_simp [h1t2.ne']; ring
  rw [← hprod]
  refine ((hasSum_ascPochhammer_div_factorial_mul_pow β hu).mul_left
    ((1 - t ^ 2) ^ (-β))).congr_fun fun n ↦ ?_
  rw [integral_normGenLaguerre_mul_exp_gammaMeasure_one hβ ht1 n,
    integral_normGenLaguerre_mul_exp_gammaMeasure_one hβ hnt1 n]
  have hPn_pos : 0 < (ascPochhammer ℝ n).eval β := ascPochhammer_eval_pos_of_pos hβ n
  have hsqrt :
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) =
      (n.factorial : ℝ) / (ascPochhammer ℝ n).eval β := Real.mul_self_sqrt (by positivity)
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hden : (1 - t) ^ (β + n) * (1 - -t) ^ (β + n) = (1 - t ^ 2) ^ β * (1 - t ^ 2) ^ n := by
    rw [sub_neg_eq_add, ← Real.mul_rpow h1t.le h1pt.le,
      show (1 - t) * (1 + t) = 1 - t ^ 2 by ring, Real.rpow_add h1t2, Real.rpow_natCast]
  have h1t2β : (1 - t ^ 2) ^ (-β) = ((1 - t ^ 2) ^ β)⁻¹ := Real.rpow_neg h1t2.le β
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hPn : (ascPochhammer ℝ n).eval β ≠ 0 := hPn_pos.ne'
  have h1t2β_ne : (1 - t ^ 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1t2 β).ne'
  have h1t2n_ne : (1 - t ^ 2) ^ n ≠ 0 := (pow_pos h1t2 n).ne'
  have hupow : u ^ n = (-1 : ℝ) ^ n * ρ ^ n * t ^ (2 * n) / (1 - t ^ 2) ^ n := by
    dsimp only [u]
    rw [show -(ρ * t ^ 2 / (1 - t ^ 2)) = (-1 : ℝ) * ρ * t ^ 2 / (1 - t ^ 2) by ring,
      div_pow, mul_pow, mul_pow, ← pow_mul]
  calc
    ρ ^ n *
        ((-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
          (t ^ n * (ascPochhammer ℝ n).eval β / ((n.factorial : ℝ) * (1 - t) ^ (β + n)))) *
        ((-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
          ((-t) ^ n * (ascPochhammer ℝ n).eval β / ((n.factorial : ℝ) * (1 - -t) ^ (β + n))))
      = ρ ^ n * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
            Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β)) *
          (t ^ n * (-t) ^ n * ((ascPochhammer ℝ n).eval β) ^ 2 /
            (((n.factorial : ℝ) ^ 2) * ((1 - t) ^ (β + n) * (1 - -t) ^ (β + n)))) := by ring
    _ = ρ ^ n * 1 * ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
          (t ^ n * (-t) ^ n * ((ascPochhammer ℝ n).eval β) ^ 2 /
            (((n.factorial : ℝ) ^ 2) * ((1 - t ^ 2) ^ β * (1 - t ^ 2) ^ n))) := by
        rw [hsign, hsqrt, hden]
    _ = (1 - t ^ 2) ^ (-β) * ((ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * u ^ n) := by
        rw [h1t2β, hupow, show (-t : ℝ) = (-1 : ℝ) * t by ring, mul_pow, pow_mul]
        field_simp; ring

/-- **Binomial series expansion of `(1 - t ^ 2 * (1 - ρ)) ^ (-β)` (line 702).** For `|ρ| < 1`
and `|t| ^ 2 * (1 - ρ) < 1`,
`HasSum (fun n ↦ t ^ (2 * n) * (1 - ρ) ^ n * (β)^{(n)} / n!) ((1 - t ^ 2 * (1 - ρ)) ^ (-β))`. -/
theorem hasSum_pow_one_sub_mul_ascPochhammer_div_factorial {β ρ t : ℝ} (hρ : |ρ| < 1)
    (htρ : |t| ^ 2 * (1 - ρ) < 1) :
    HasSum
      (fun n : ℕ ↦
        t ^ (2 * n) * (1 - ρ) ^ n * (ascPochhammer ℝ n).eval β / (n.factorial : ℝ))
      ((1 - t ^ 2 * (1 - ρ)) ^ (-β)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (abs_lt.mp hρ).2
  have hx : |t ^ 2 * (1 - ρ)| < 1 := by rw [abs_mul, abs_pow, abs_of_pos h1ρ]; exact htρ
  refine (hasSum_ascPochhammer_div_factorial_mul_pow β hx).congr_fun fun n ↦ ?_
  rw [mul_pow, ← pow_mul]; ring

/-- The `n`-th bivariate Gamma difference moment `E[(X - Y)^n]` (`\label{EXYG}`, lines 707–713),
vanishing for odd `n` and equaling `(n! / (n / 2)!) * (β)^{(n / 2)} * (1 - ρ) ^ (n / 2)` for even
`n`. -/
def gammaDiffMoment (β ρ : ℝ) (n : ℕ) : ℝ :=
  if Odd n then 0
  else (n.factorial : ℝ) / ((n / 2).factorial : ℝ) *
    (ascPochhammer ℝ (n / 2)).eval β * (1 - ρ) ^ (n / 2)

/-- Definitional expansion of `gammaDiffMoment`. -/
theorem gammaDiffMoment_def (β ρ : ℝ) (n : ℕ) :
    gammaDiffMoment β ρ n =
      if Odd n then 0
      else (n.factorial : ℝ) / ((n / 2).factorial : ℝ) *
        (ascPochhammer ℝ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  rfl

/-- For odd `n`, `gammaDiffMoment β ρ n` vanishes. -/
@[simp]
theorem gammaDiffMoment_of_odd (β ρ : ℝ) {n : ℕ} (hn : Odd n) :
    gammaDiffMoment β ρ n = 0 := by
  rw [gammaDiffMoment_def, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]

/-- For even indices `2 * k`, `gammaDiffMoment β ρ (2 * k)` equals
`((2 * k)! / k!) * (β)^{(k)} * (1 - ρ) ^ k`. -/
@[simp]
theorem gammaDiffMoment_two_mul (β ρ : ℝ) (k : ℕ) :
    gammaDiffMoment β ρ (2 * k) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) *
        (ascPochhammer ℝ k).eval β * (1 - ρ) ^ k := by
  rw [gammaDiffMoment_def,
    ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩ h).elim,
    Nat.mul_div_cancel_left k two_pos]

/-- **Exponential generating series of `gammaDiffMoment` (lines 702–713).** For `|ρ| < 1` and
`|t| ^ 2 * (1 - ρ) < 1`,
`HasSum (fun n ↦ t ^ n * gammaDiffMoment β ρ n / n!) ((1 - t ^ 2 * (1 - ρ)) ^ (-β))`. -/
theorem hasSum_gammaDiffMoment_div_factorial {β ρ t : ℝ} (hρ : |ρ| < 1)
    (htρ : |t| ^ 2 * (1 - ρ) < 1) :
    HasSum
      (fun n : ℕ ↦ t ^ n * gammaDiffMoment β ρ n / (n.factorial : ℝ))
      ((1 - t ^ 2 * (1 - ρ)) ^ (-β)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp at hab; omega
  rw [← hinj.hasSum_iff]
  · refine (hasSum_pow_one_sub_mul_ascPochhammer_div_factorial hρ htρ).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [gammaDiffMoment_two_mul]
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    field_simp
  · intro n hn
    have hodd : Odd n := by
      by_contra hev
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hev
      exact hn ⟨k, two_mul k⟩
    rw [gammaDiffMoment_of_odd β ρ hodd]; ring

/-! ### 2. Genuine bivariate Gamma joint MGF, difference moments, and cross-moments -/

/-- Negative-binomial mixture weight `(1 - ρ)^β (β)^{(j)} ρ^j / j!`. -/
def negBinWeight (β ρ : ℝ) (j : ℕ) : ℝ :=
  (1 - ρ) ^ β * (ascPochhammer ℝ j).eval β * ρ ^ j / (j.factorial : ℝ)

/-- Definitional expansion of `negBinWeight`. -/
theorem negBinWeight_def (β ρ : ℝ) (j : ℕ) :
    negBinWeight β ρ j = (1 - ρ) ^ β * (ascPochhammer ℝ j).eval β * ρ ^ j / (j.factorial : ℝ) := by
  rfl

/-- Nonnegativity of `negBinWeight β ρ j` for `0 < β` and `0 ≤ ρ < 1`. -/
theorem negBinWeight_nonneg {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j : ℕ) :
    0 ≤ negBinWeight β ρ j := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hP : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
  dsimp only [negBinWeight]; positivity

/-- Tonelli factorization of `∫⁻ p, bivariateGammaPDF β ρ p.1 p.2 * (g₁ p.1 * g₂ p.2)` via the
Negative-Binomial–Gamma mixture series. -/
theorem lintegral_bivariateGammaPDF_mul_sep {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {g₁ g₂ : ℝ → ℝ} (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ y, 0 ≤ g₂ y) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * (g₁ p.1 * g₂ p.2)) =
      ∑' j : ℕ,
        ENNReal.ofReal (negBinWeight β ρ j) *
          ((∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x * g₁ x)) *
            (∫⁻ y : ℝ, ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) y * g₂ y))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpt :
      EqOn
        (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * (g₁ p.1 * g₂ p.2)))
        (fun p : ℝ × ℝ ↦ ∑' j : ℕ,
          ENNReal.ofReal (negBinWeight β ρ j) *
            (ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.1 * g₁ p.1) *
              ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.2 * g₂ p.2)))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only
    have hs :
        HasSum
          (fun j : ℕ ↦ negBinWeight β ρ j *
            ((gammaPDFReal (β + j) (1 / (1 - ρ)) x * g₁ x) *
              (gammaPDFReal (β + j) (1 / (1 - ρ)) y * g₂ y)))
          (bivariateGammaPDF β ρ x y * (g₁ x * g₂ y)) := by
      refine ((hasSum_bivariateGammaPDF_gammaPDF hβ hρ0 hρ1 hx hy).mul_right
        (g₁ x * g₂ y)).congr_fun fun j ↦ ?_
      rw [negBinWeight_def]
      ring
    have hnn : ∀ j : ℕ, 0 ≤ negBinWeight β ρ j *
        ((gammaPDFReal (β + j) (1 / (1 - ρ)) x * g₁ x) *
          (gammaPDFReal (β + j) (1 / (1 - ρ)) y * g₂ y)) := fun j ↦
      mul_nonneg (negBinWeight_nonneg hβ hρ0 hρ1 j)
        (mul_nonneg (mul_nonneg (gammaPDFReal_nonneg (by positivity) (by positivity) x) (hg₁_nn x))
          (mul_nonneg (gammaPDFReal_nonneg (by positivity) (by positivity) y) (hg₂_nn y)))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
    exact tsum_congr fun j ↦ by
      rw [ENNReal.ofReal_mul (negBinWeight_nonneg hβ hρ0 hρ1 j),
        ENNReal.ofReal_mul (mul_nonneg (gammaPDFReal_nonneg (by positivity) (by positivity) x)
          (hg₁_nn x))]
  have hm1 : ∀ j : ℕ, Measurable (fun x : ℝ ↦
      ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x * g₁ x)) := fun j ↦
    ENNReal.measurable_ofReal.comp ((ProbabilityTheory.measurable_gammaPDFReal _ _).mul hg₁_meas)
  have hm2 : ∀ j : ℕ, Measurable (fun y : ℝ ↦
      ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) y * g₂ y)) := fun j ↦
    ENNReal.measurable_ofReal.comp ((ProbabilityTheory.measurable_gammaPDFReal _ _).mul hg₂_meas)
  have hmeas_term : ∀ j : ℕ,
      Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (negBinWeight β ρ j) *
          (ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.1 * g₁ p.1) *
            ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.2 * g₂ p.2))) := fun j ↦
    measurable_const.mul
      (((hm1 j).comp (measurable_fst (α := ℝ) (β := ℝ))).mul
        ((hm2 j).comp (measurable_snd (α := ℝ) (β := ℝ))))
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne 0)).and
      (Measure.quasiMeasurePreserving_snd.ae ((volume : Measure ℝ).ae_ne 0))
  have hae :
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * (g₁ p.1 * g₂ p.2))) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ ∑' j : ℕ,
        ENNReal.ofReal (negBinWeight β ρ j) *
          (ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.1 * g₁ p.1) *
            ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) p.2 * g₂ p.2)) := by
    filter_upwards [hae_ne] with p hp
    by_cases hxy : 0 < p.1 ∧ 0 < p.2
    · exact hpt hxy
    · rw [bivariateGammaPDF_of_not_pos β ρ hxy, zero_mul, ENNReal.ofReal_zero]
      symm
      rw [tsum_eq_zero_iff]
      intro j
      rcases not_and_or.mp hxy with hx | hy
      · have hxlt : p.1 < 0 := lt_of_le_of_ne (not_lt.mp hx) hp.1
        have h0 : gammaPDFReal (β + j) (1 - ρ)⁻¹ p.1 = 0 := by
          simp [gammaPDFReal, not_le.mpr hxlt]
        simp [h0]
      · have hylt : p.2 < 0 := lt_of_le_of_ne (not_lt.mp hy) hp.2
        have h0 : gammaPDFReal (β + j) (1 - ρ)⁻¹ p.2 = 0 := by
          simp [gammaPDFReal, not_le.mpr hylt]
        simp [h0]
  rw [lintegral_congr_ae hae, lintegral_tsum (μ := volume) fun j ↦ (hmeas_term j).aemeasurable]
  refine tsum_congr fun j ↦ ?_
  have hmeas_prod : Measurable (fun a : ℝ × ℝ ↦
      ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) a.1 * g₁ a.1) *
        ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) a.2 * g₂ a.2)) :=
    ((hm1 j).comp measurable_fst).mul ((hm2 j).comp measurable_snd)
  rw [lintegral_const_mul _ hmeas_prod, Measure.volume_eq_prod,
    lintegral_prod_mul (hm1 j).aemeasurable (hm2 j).aemeasurable]

private lemma lintegral_gammaPDFReal_mul_exp {a ρ s : ℝ} (ha : 0 < a) (hρ1 : ρ < 1)
    (hs : |s| * (1 - ρ) < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal a (1 / (1 - ρ)) x * Real.exp (s * x)) =
      ENNReal.ofReal ((1 - s * (1 - ρ)) ^ (-a)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1s : 0 < 1 - s * (1 - ρ) := by
    have hle : s * (1 - ρ) ≤ |s| * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (le_abs_self s) h1ρ.le
    linarith
  have hr_sub : 0 < 1 / (1 - ρ) - s := by
    rw [show 1 / (1 - ρ) - s = (1 - s * (1 - ρ)) / (1 - ρ) by field_simp [h1ρ.ne']]
    exact div_pos h1s h1ρ
  set f : ℝ → ℝ := fun x ↦ gammaPDFReal a (1 / (1 - ρ)) x * Real.exp (s * x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (gammaPDFReal_nonneg ha (by positivity) x) (Real.exp_nonneg _)
  have hf_eq : EqOn f
      (fun x ↦ ((1 / (1 - ρ)) ^ a / Real.Gamma a) *
        (x ^ (a - 1) * Real.exp (-((1 / (1 - ρ) - s) * x)))) (Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only [f]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
    have hexp : Real.exp (-(1 / (1 - ρ) * x)) * Real.exp (s * x) =
        Real.exp (-((1 / (1 - ρ) - s) * x)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      (1 / (1 - ρ)) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 / (1 - ρ) * x)) *
          Real.exp (s * x)
        = ((1 / (1 - ρ)) ^ a / Real.Gamma a) *
            (x ^ (a - 1) * (Real.exp (-(1 / (1 - ρ) * x)) * Real.exp (s * x))) := by ring
      _ = ((1 / (1 - ρ)) ^ a / Real.Gamma a) *
            (x ^ (a - 1) * Real.exp (-((1 / (1 - ρ) - s) * x))) := by rw [hexp]
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun x hx ↦ (hf_eq hx).symm) measurableSet_Ioi
    have hk : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-((1 / (1 - ρ) - s) * x)))
        (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
          (s := a - 1) (b := 1 / (1 - ρ) - s) (by linarith) one_pos hr_sub)
    exact hk.const_mul _
  have hint : (∫ x in Ioi (0 : ℝ), f x) = (1 - s * (1 - ρ)) ^ (-a) := by
    have hpow2 : (1 / (1 / (1 - ρ) - s)) ^ a = (1 / (1 - ρ) - s) ^ (-a) := by
      rw [one_div, Real.inv_rpow hr_sub.le, Real.rpow_neg hr_sub.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr_sub, hpow2]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
    have hpow1 : (1 / (1 - ρ)) ^ a = (1 - ρ) ^ (-a) := by
      rw [one_div, Real.inv_rpow h1ρ.le, Real.rpow_neg h1ρ.le]
    rw [hpow1]
    have hcancel : (1 - ρ) ^ (-a) / Real.Gamma a * ((1 / (1 - ρ) - s) ^ (-a) * Real.Gamma a) =
        (1 - ρ) ^ (-a) * (1 / (1 - ρ) - s) ^ (-a) := by field_simp [hGa]
    rw [hcancel, ← Real.mul_rpow h1ρ.le hr_sub.le]; congr 1; field_simp [h1ρ_ne]
  have hsupp_ofReal : (fun x ↦ ENNReal.ofReal (f x)).support ⊆ Ici (0 : ℝ) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ici] at hx ⊢
    by_contra hxn
    dsimp only [f] at hx
    rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hxn h).elim, zero_mul] at hx
    exact lt_irrefl 0 hx
  rw [← setLIntegral_eq_of_support_subset hsupp_ofReal, ← setLIntegral_congr Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn), hint]

private lemma lintegral_exp_mul_add_mul_bivariateGammaPDF {β ρ s₁ s₂ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hs₁ : |s₁| < 1 - ρ) (hs₂ : |s₂| < 1 - ρ)
    (hD_gt : ρ < (1 - s₁ * (1 - ρ)) * (1 - s₂ * (1 - ρ))) :
    ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * Real.exp (s₁ * p.1 + s₂ * p.2)) =
      ENNReal.ofReal
        ((1 - ρ) ^ β * (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ)) ^ (-β) *
          (1 - ρ / ((1 - s₁ * (1 - ρ)) * (1 - s₂ * (1 - ρ)))) ^ (-β)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_le : 1 - ρ ≤ 1 := by linarith
  have h1s₁ : 0 < 1 - s₁ * (1 - ρ) := by
    have hle : s₁ * (1 - ρ) ≤ |s₁| * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (le_abs_self s₁) h1ρ.le
    nlinarith
  have h1s₂ : 0 < 1 - s₂ * (1 - ρ) := by
    have hle : s₂ * (1 - ρ) ≤ |s₂| * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (le_abs_self s₂) h1ρ.le
    nlinarith
  set D : ℝ := (1 - s₁ * (1 - ρ)) * (1 - s₂ * (1 - ρ))
  have hD : 0 < D := mul_pos h1s₁ h1s₂
  set u : ℝ := ρ / D
  have hu_lt : u < 1 := (div_lt_one hD).mpr hD_gt
  have hu : |u| < 1 := by rw [abs_of_nonneg (div_nonneg hρ0 hD.le)]; exact hu_lt
  have hsep :
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * Real.exp (s₁ * p.1 + s₂ * p.2))) =
      fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 *
          ((fun x : ℝ ↦ Real.exp (s₁ * x)) p.1 * (fun y : ℝ ↦ Real.exp (s₂ * y)) p.2)) := by
    ext p; dsimp only; rw [Real.exp_add]
  rw [hsep,
    lintegral_bivariateGammaPDF_mul_sep (g₁ := fun x : ℝ ↦ Real.exp (s₁ * x))
      (g₂ := fun y : ℝ ↦ Real.exp (s₂ * y)) hβ hρ0 hρ1
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)]
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal (negBinWeight β ρ j) *
        ((∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x * Real.exp (s₁ * x))) *
          (∫⁻ y : ℝ, ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) y * Real.exp (s₂ * y)))) =
      ENNReal.ofReal
        ((1 - ρ) ^ β * (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ)) ^ (-β) *
          ((ascPochhammer ℝ j).eval β / (j.factorial : ℝ) * u ^ j)) := by
    intro j
    have hs₁' : |s₁| * (1 - ρ) < 1 := by
      have h1 : |s₁| * (1 - ρ) < (1 - ρ) * (1 - ρ) := mul_lt_mul_of_pos_right hs₁ h1ρ
      nlinarith
    have hs₂' : |s₂| * (1 - ρ) < 1 := by
      have h1 : |s₂| * (1 - ρ) < (1 - ρ) * (1 - ρ) := mul_lt_mul_of_pos_right hs₂ h1ρ
      nlinarith
    rw [lintegral_gammaPDFReal_mul_exp (by positivity) hρ1 hs₁',
      lintegral_gammaPDFReal_mul_exp (by positivity) hρ1 hs₂',
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h1s₁.le _),
      ← ENNReal.ofReal_mul (negBinWeight_nonneg hβ hρ0 hρ1 j)]
    congr 1
    have hpow :
        (1 - s₁ * (1 - ρ)) ^ (-(β + (j : ℝ))) * (1 - s₂ * (1 - ρ)) ^ (-(β + (j : ℝ))) =
          (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ)) ^ (-β) * (D⁻¹) ^ j := by
      rw [show -(β + (j : ℝ)) = (-β) + (-(j : ℝ)) by ring,
        Real.rpow_add h1s₁, Real.rpow_add h1s₂,
        show -(j : ℝ) = (-1 : ℝ) * (j : ℝ) by ring,
        Real.rpow_mul h1s₁.le, Real.rpow_mul h1s₂.le,
        Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_natCast, Real.rpow_natCast,
        show (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₁ * (1 - ρ))⁻¹ ^ j *
            ((1 - s₂ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ))⁻¹ ^ j) =
            (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ)) ^ (-β) *
            ((1 - s₁ * (1 - ρ))⁻¹ ^ j * (1 - s₂ * (1 - ρ))⁻¹ ^ j) by ring,
        ← mul_pow, ← mul_inv]
    dsimp only [negBinWeight, u]; rw [mul_assoc, hpow, div_pow]; ring
  simp_rw [hterm]
  have hs_final := (hasSum_ascPochhammer_div_factorial_mul_pow β hu).mul_left
    ((1 - ρ) ^ β * (1 - s₁ * (1 - ρ)) ^ (-β) * (1 - s₂ * (1 - ρ)) ^ (-β))
  have hnn_term : ∀ j : ℕ, 0 ≤ (1 - ρ) ^ β * (1 - s₁ * (1 - ρ)) ^ (-β) *
      (1 - s₂ * (1 - ρ)) ^ (-β) *
      ((ascPochhammer ℝ j).eval β / (j.factorial : ℝ) * u ^ j) := fun j ↦ by
    have hP : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
    have hu_nn : 0 ≤ u := div_nonneg hρ0 hD.le
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hs_final.summable, hs_final.tsum_eq]

/-- **Joint moment generating function of `bivariateGammaMeasure β ρ` (line 702).** For `0 < β`,
`0 ≤ ρ < 1`, and `|t| < 1 - ρ`,
`∫ p, Real.exp (t * (p.1 - p.2)) ∂(bivariateGammaMeasure β ρ) = (1 - t ^ 2 * (1 - ρ)) ^ (-β)`. -/
theorem integral_exp_mul_sub_bivariateGammaMeasure {β ρ t : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ht : |t| < 1 - ρ) :
    ∫ p, Real.exp (t * (p.1 - p.2)) ∂(bivariateGammaMeasure β ρ) =
      (1 - t ^ 2 * (1 - ρ)) ^ (-β) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have habs2 : t ^ 2 < (1 - ρ) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos h1ρ]; exact ht)
  have h1t2ρ : 0 < 1 - t ^ 2 * (1 - ρ) := by nlinarith [sq_nonneg ρ]
  have h1t2ρ2 : 0 < 1 - t ^ 2 * (1 - ρ) ^ 2 := by nlinarith [sq_pos_of_pos h1ρ, sq_nonneg ρ]
  have hD_gt : ρ < (1 - t * (1 - ρ)) * (1 - (-t) * (1 - ρ)) := by
    have hD : (1 - t * (1 - ρ)) * (1 - (-t) * (1 - ρ)) = 1 - t ^ 2 * (1 - ρ) ^ 2 := by ring
    rw [hD]
    have h4 : t ^ 2 * (1 - ρ) ^ 2 < (1 - ρ) ^ 4 := by nlinarith [sq_pos_of_pos h1ρ]
    have hle : (1 - ρ) ^ 4 ≤ 1 - ρ := by
      have hid : (1 - ρ) - (1 - ρ) ^ 4 = ρ * (1 - ρ) * (3 * (1 - ρ) + ρ ^ 2) := by ring
      have hpos : 0 ≤ ρ * (1 - ρ) * (3 * (1 - ρ) + ρ ^ 2) := by positivity
      linarith
    linarith
  have h1t1ρ : 0 < 1 - t * (1 - ρ) := by
    have hle : t * (1 - ρ) ≤ |t| * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) h1ρ.le
    have h1ρ_le : 1 - ρ ≤ 1 := by linarith
    nlinarith
  have h1nt1ρ : 0 < 1 - (-t) * (1 - ρ) := by
    have hle : (-t) * (1 - ρ) ≤ |-t| * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (le_abs_self (-t)) h1ρ.le
    have h1ρ_le : 1 - ρ ≤ 1 := by linarith
    nlinarith [abs_neg t]
  rw [integral_bivariateGammaMeasure_eq hβ hρ0 hρ1]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ bivariateGammaPDF β ρ p.1 p.2 * Real.exp (t * (p.1 -
    p.2))) :=
    (measurable_bivariateGammaPDF β ρ).mul
      (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_fst (α := ℝ) (β := ℝ)).sub measurable_snd)))
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ bivariateGammaPDF β ρ p.1 p.2 * Real.exp (t * (p.1 - p.2)) := fun p ↦
    mul_nonneg (bivariateGammaPDF_nonneg hβ hρ0 hρ1 p.1 p.2) (Real.exp_nonneg _)
  have hsub_eq :
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * Real.exp (t * (p.1 - p.2)))) =
      fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2 * Real.exp (t * p.1 + (-t) * p.2)) := by
    ext p; congr 3; ring
  have h1u_pos : 0 < 1 - ρ / ((1 - t * (1 - ρ)) * (1 - (-t) * (1 - ρ))) :=
    sub_pos.mpr ((div_lt_one (mul_pos h1t1ρ h1nt1ρ)).mpr hD_gt)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      hmeas.aestronglyMeasurable,
    hsub_eq, lintegral_exp_mul_add_mul_bivariateGammaPDF hβ hρ0 hρ1 ht (by rwa [abs_neg]) hD_gt,
    ENNReal.toReal_ofReal (by positivity)]
  have hD : (1 - t * (1 - ρ)) * (1 - (-t) * (1 - ρ)) = 1 - t ^ 2 * (1 - ρ) ^ 2 := by ring
  have hprod : (1 - t * (1 - ρ)) ^ (-β) * (1 - (-t) * (1 - ρ)) ^ (-β) =
      (1 - t ^ 2 * (1 - ρ) ^ 2) ^ (-β) := by
    rw [← Real.mul_rpow h1t1ρ.le h1nt1ρ.le, hD]
  have h1u : 1 - ρ / ((1 - t * (1 - ρ)) * (1 - (-t) * (1 - ρ))) =
      (1 - ρ) * (1 - t ^ 2 * (1 - ρ)) / (1 - t ^ 2 * (1 - ρ) ^ 2) := by
    rw [hD]; field_simp [h1t2ρ2.ne']; ring
  rw [mul_assoc ((1 - ρ) ^ β), hprod, h1u, Real.div_rpow (by positivity) h1t2ρ2.le,
    Real.mul_rpow h1ρ.le h1t2ρ.le, div_eq_mul_inv, ← Real.rpow_neg h1t2ρ2.le, neg_neg]
  have hρ_c : (1 - ρ) ^ β * (1 - ρ) ^ (-β) = 1 := by
    rw [← Real.rpow_add h1ρ, add_neg_cancel, Real.rpow_zero]
  have h2_c : (1 - t ^ 2 * (1 - ρ) ^ 2) ^ (-β) * (1 - t ^ 2 * (1 - ρ) ^ 2) ^ β = 1 := by
    rw [← Real.rpow_add h1t2ρ2, neg_add_cancel, Real.rpow_zero]
  calc
    (1 - ρ) ^ β * (1 - t ^ 2 * (1 - ρ) ^ 2) ^ (-β) *
        ((1 - ρ) ^ (-β) * (1 - t ^ 2 * (1 - ρ)) ^ (-β) * (1 - t ^ 2 * (1 - ρ) ^ 2) ^ β)
      = ((1 - ρ) ^ β * (1 - ρ) ^ (-β)) *
          ((1 - t ^ 2 * (1 - ρ) ^ 2) ^ (-β) * (1 - t ^ 2 * (1 - ρ) ^ 2) ^ β) *
          (1 - t ^ 2 * (1 - ρ)) ^ (-β) := by ring
    _ = (1 - t ^ 2 * (1 - ρ)) ^ (-β) := by rw [hρ_c, h2_c, one_mul, one_mul]

/-- Exponential integrability `E[exp(t(X + Y))] < ∞` under `bivariateGammaMeasure β ρ` for
`t < 1 / 2`. -/
theorem integrable_exp_mul_add_bivariateGammaMeasure {β ρ t : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ht : t < 1 / 2) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 + p.2))) (bivariateGammaMeasure β ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h2t : 2 * t < 1 := by linarith
  have hexp_1d : Integrable (fun x : ℝ ↦ Real.exp (2 * t * x)) (gammaMeasure β 1) := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_gammaMeasure_one hβ h2t 0
  have hfst : Integrable (fun p : ℝ × ℝ ↦ Real.exp (2 * t * p.1)) (bivariateGammaMeasure β ρ) := by
    have hmap := map_fst_bivariateGammaMeasure hβ hρ0 hρ1
    rw [← hmap] at hexp_1d
    exact (integrable_map_measure
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (measurable_fst (α := ℝ) (β := ℝ)).aemeasurable).mp hexp_1d
  have hsnd : Integrable (fun p : ℝ × ℝ ↦ Real.exp (2 * t * p.2)) (bivariateGammaMeasure β ρ) := by
    have hmap := map_snd_bivariateGammaMeasure hβ hρ0 hρ1
    rw [← hmap] at hexp_1d
    exact (integrable_map_measure
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (measurable_snd (α := ℝ) (β := ℝ)).aemeasurable).mp hexp_1d
  refine (hfst.add hsnd).mono'
    (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_fst (α := ℝ) (β :=
        ℝ)).add measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), mul_add, Real.exp_add]
  dsimp only [Pi.add_apply]
  have hsq : 0 ≤ (Real.exp (t * p.1) - Real.exp (t * p.2)) ^ 2 := sq_nonneg _
  have h1 : Real.exp (t * p.1) ^ 2 = Real.exp (2 * t * p.1) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (t * p.2) ^ 2 = Real.exp (2 * t * p.2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpos : 0 ≤ Real.exp (t * p.1) * Real.exp (t * p.2) :=
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  nlinarith

/-- Almost every point under `bivariateGammaMeasure β ρ` lies in `(0, ∞) × (0, ∞)`. -/
theorem ae_pos_bivariateGammaMeasure (β ρ : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(bivariateGammaMeasure β ρ), 0 < p.1 ∧ 0 < p.2 := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_bivariateGammaPDF β ρ)
  rw [bivariateGammaMeasure_def, ae_withDensity_iff hmeas]
  filter_upwards with p hp
  by_contra hnot
  rw [bivariateGammaPDF_of_not_pos β ρ hnot] at hp
  simp at hp

private lemma hasSum_integral_sub_pow_div_factorial {β ρ t : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ht : |t| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦ t ^ n * (∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ)) / (n.factorial : ℝ))
      (∫ p, Real.exp (t * (p.1 - p.2)) ∂(bivariateGammaMeasure β ρ)) := by
  set r : ℝ := 1 / 4
  have hr : 0 < r := by norm_num [r]
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (t * (p.1 - p.2)) ^ n / (n.factorial : ℝ)
  let bound : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (r * (|p.1| + |p.2|)) ^ n / (n.factorial : ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (bivariateGammaMeasure β ρ) := fun n ↦
    (((measurable_const.mul
      ((measurable_fst (α := ℝ) (β := ℝ)).sub measurable_snd)).pow_const n).div_const
      _).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ p ∂(bivariateGammaMeasure β ρ), ‖F n p‖ ≤ bound n p := fun n ↦
    Filter.Eventually.of_forall fun p ↦ by
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
      have hmul_le : |t| * |p.1 - p.2| ≤ r * (|p.1| + |p.2|) :=
        mul_le_mul ht.le (abs_sub p.1 p.2) (abs_nonneg _) hr.le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul_le n)
        (Nat.cast_nonneg _)
  have h_summ : ∀ᵐ p : ℝ × ℝ ∂(bivariateGammaMeasure β ρ), Summable (fun n : ℕ ↦ bound n p) :=
    Filter.Eventually.of_forall fun p ↦ by
      simpa only [bound, Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (r * (|p.1| + |p.2|))).summable
  have h_bind : Integrable (fun p : ℝ × ℝ ↦ ∑' n : ℕ, bound n p) (bivariateGammaMeasure β ρ) := by
    refine (integrable_exp_mul_add_bivariateGammaMeasure hβ hρ0 hρ1 (t := r)
      (by norm_num [r])).congr ?_
    filter_upwards [ae_pos_bivariateGammaMeasure β ρ] with p hp
    have habs_eq : |p.1| + |p.2| = p.1 + p.2 := by rw [abs_of_pos hp.1, abs_of_pos hp.2]
    simpa only [bound, habs_eq, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (r * (|p.1| + |p.2|))).tsum_eq.symm
  have h_lim : ∀ᵐ p ∂(bivariateGammaMeasure β ρ),
      HasSum (fun n : ℕ ↦ F n p) (Real.exp (t * (p.1 - p.2))) :=
    Filter.Eventually.of_forall fun p ↦ by
      simpa only [F, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t * (p.1 - p.2))
  refine (hasSum_integral_of_dominated_convergence bound hF_meas h_bound h_summ h_bind
    h_lim).congr_fun fun n ↦ ?_
  have hrew : (fun p : ℝ × ℝ ↦ F n p) =
      fun p : ℝ × ℝ ↦ (t ^ n / (n.factorial : ℝ)) * (p.1 - p.2) ^ n := by
    ext p; dsimp only [F]; rw [mul_pow]; ring
  rw [hrew, integral_const_mul]; ring

/-- **Bivariate Gamma difference moments `E[(X - Y)^n]` (`\label{EXYG}`, lines 707–713).** For
`0 < β`, `0 ≤ ρ < 1`, and `n : ℕ`,
`∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ) = gammaDiffMoment β ρ n`. -/
theorem integral_sub_pow_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (n : ℕ) :
    ∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ) = gammaDiffMoment β ρ n := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set r : ℝ := min ((1 - ρ) / 2) (1 / 8)
  have hr : 0 < r := lt_min (half_pos h1ρ) (by norm_num)
  have hr_lt_14 : r < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_lt_1ρ : r < 1 - ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_abs : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; exact hρ1
  set r_nn : ℝ≥0 := ⟨r, hr.le⟩
  have hr_nn : (r_nn : ℝ) = r := rfl
  set c₁ : ℕ → ℝ := fun k ↦
    (∫ p, (p.1 - p.2) ^ k ∂(bivariateGammaMeasure β ρ)) / (k.factorial : ℝ)
  set c₂ : ℕ → ℝ := fun k ↦ gammaDiffMoment β ρ k / (k.factorial : ℝ)
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 * (1 - ρ)) ^ (-β)
  have hrad₁ : ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℝ c₁).radius := by
    have hr_abs : |r| < 1 / 4 := by rwa [abs_of_pos hr]
    have hs := (hasSum_integral_sub_pow_div_factorial hβ hρ0 hρ1 hr_abs).summable.norm
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    refine FormalMultilinearSeries.le_radius_of_summable_norm
      (p := FormalMultilinearSeries.ofScalars ℝ c₁) (r := r_nn) (hs.congr fun k ↦ ?_)
    simp only [FormalMultilinearSeries.ofScalars_norm, c₁, Real.norm_eq_abs, abs_div, abs_mul,
      abs_pow, abs_of_pos hr, hr_nn]; ring
  have hrad₂ : ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℝ c₂).radius := by
    have hr_sq : |r| ^ 2 * (1 - ρ) < 1 := by
      rw [abs_of_pos hr]
      have h1 : r ≤ 1 / 8 := min_le_right _ _
      have h2 : 1 - ρ ≤ 1 := by linarith
      nlinarith
    have hs := (hasSum_gammaDiffMoment_div_factorial (β := β) hρ_abs hr_sq).summable.norm
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    refine FormalMultilinearSeries.le_radius_of_summable_norm
      (p := FormalMultilinearSeries.ofScalars ℝ c₂) (r := r_nn) (hs.congr fun k ↦ ?_)
    simp only [FormalMultilinearSeries.ofScalars_norm, c₂, Real.norm_eq_abs, abs_div, abs_mul,
      abs_pow, abs_of_pos hr, hr_nn]; ring
  have hps₁ : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c₁) 0 (ENNReal.ofReal r)
    :=
    { r_le := hrad₁, r_pos := ENNReal.ofReal_pos.mpr hr
      hasSum := fun {y} hy ↦ by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
          ENNReal.ofReal_eq_coe_nnreal hr.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
          coe_nnNorm, Real.norm_eq_abs] at hy
        change |y| < r at hy
        have hs := hasSum_integral_sub_pow_div_factorial hβ hρ0 hρ1 (lt_trans hy hr_lt_14)
        rw [integral_exp_mul_sub_bivariateGammaMeasure hβ hρ0 hρ1 (lt_trans hy hr_lt_1ρ)] at hs
        rw [zero_add]
        refine hs.congr_fun fun k ↦ ?_
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c₁]; ring }
  have hps₂ : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c₂) 0 (ENNReal.ofReal r)
    :=
    { r_le := hrad₂, r_pos := ENNReal.ofReal_pos.mpr hr
      hasSum := fun {y} hy ↦ by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
          ENNReal.ofReal_eq_coe_nnreal hr.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
          coe_nnNorm, Real.norm_eq_abs] at hy
        change |y| < r at hy
        have hy_sq : |y| ^ 2 * (1 - ρ) < 1 := by
          have h1 : |y| < 1 / 4 := lt_trans hy hr_lt_14
          have h2 : 1 - ρ ≤ 1 := by linarith
          nlinarith [abs_nonneg y]
        rw [zero_add]
        refine (hasSum_gammaDiffMoment_div_factorial (β := β) hρ_abs hy_sq).congr_fun fun k ↦ ?_
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c₂]; ring }
  have hcoeff := congrFun (congrArg (fun p ↦ p n)
    (hps₁.hasFPowerSeriesAt.eq_formalMultilinearSeries hps₂.hasFPowerSeriesAt)) (fun _ ↦ (1 : ℝ))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, c₁, c₂]
    at hcoeff
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ)
      = ((∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ)) / (n.factorial : ℝ)) *
          (n.factorial : ℝ) := (div_mul_cancel₀ _ hnf).symm
    _ = gammaDiffMoment β ρ n / (n.factorial : ℝ) * (n.factorial : ℝ) := by rw [hcoeff]
    _ = gammaDiffMoment β ρ n := div_mul_cancel₀ _ hnf


/-! ### 3. Shared Gamma moment and triangular summation helpers -/

/-- Lebesgue integral of `gammaPDFReal a r x * x^d` equals `(a)^{(d)} / r^d`. -/
theorem lintegral_gammaPDFReal_mul_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : ℕ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal a r x * x ^ d) =
      ENNReal.ofReal ((ascPochhammer ℝ d).eval a / r ^ d) := by
  have hd_nn : ∀ x : ℝ, 0 ≤ gammaPDFReal a r x * x ^ d := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h0 : gammaPDFReal a r x = 0 := by simp [gammaPDFReal, not_le.mpr hx]
      simp [h0]
    · exact mul_nonneg (gammaPDFReal_nonneg ha hr 0) (pow_nonneg le_rfl d)
    · exact mul_nonneg (gammaPDFReal_nonneg ha hr x) (pow_nonneg hx.le d)
  have hint_eq : (∫ x : ℝ, gammaPDFReal a r x * x ^ d) = (ascPochhammer ℝ d).eval a / r ^ d := by
    have h1 := TauCeti.Probability.integral_pow_gammaMeasure ha hr d
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      TauCeti.Probability.integral_withDensity_ofReal
        (ProbabilityTheory.measurable_gammaPDFReal a r).aemeasurable
        (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr)) (fun x ↦ x ^ d)] at h1
    simp only [smul_eq_mul] at h1
    rw [h1, ascPochhammer_eval_eq_Gamma_div_real ha d, div_div]
  have hint : Integrable (fun x : ℝ ↦ gammaPDFReal a r x * x ^ d) := by
    have h1 := TauCeti.Probability.integrable_pow_gammaMeasure ha hr d
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gammaPDFReal a r x)) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal a r)
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      integrable_withDensity_iff hmeas (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      at h1
    simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)] at h1
    simpa only [mul_comm] using h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hd_nn), hint_eq]

/-- Chu–Vandermonde shift expansion of `(β + j)^{(k)}` in binomial coefficients `j.choose s`. -/
theorem ascPochhammer_eval_add_natCast (β : ℝ) (k j : ℕ) :
    (ascPochhammer ℝ k).eval (β + (j : ℝ)) =
      ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * (ascPochhammer ℝ (k - s)).eval (β + s) *
          ((s.factorial : ℝ) * (j.choose s : ℝ)) := by
  induction j generalizing β with
  | zero =>
    rw [Finset.sum_range_succ' _ k]
    have hzero :
        (∑ i ∈ Finset.range k,
            (k.choose (i + 1) : ℝ) * (ascPochhammer ℝ (k - (i + 1))).eval (β + ((i + 1 : ℕ) : ℝ)) *
              (((i + 1).factorial : ℝ) * ((0 : ℕ).choose (i + 1) : ℝ))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hzero, zero_add]; simp
  | succ j ih =>
    have harg : β + ((j + 1 : ℕ) : ℝ) = (β + 1) + (j : ℝ) := by push_cast; ring
    rw [harg, ih (β + 1)]
    conv_rhs => rw [Finset.sum_range_succ' _ k]
    have hsplit :
        (∑ i ∈ Finset.range k,
            (k.choose (i + 1) : ℝ) * (ascPochhammer ℝ (k - (i + 1))).eval (β + ((i + 1 : ℕ) : ℝ)) *
              (((i + 1).factorial : ℝ) * ((j + 1).choose (i + 1) : ℝ))) =
          (∑ i ∈ Finset.range k,
              (k.choose (i + 1) : ℝ) *
                (ascPochhammer ℝ (k - (i + 1))).eval (β + ((i + 1 : ℕ) : ℝ)) *
                (((i + 1).factorial : ℝ) * (j.choose (i + 1) : ℝ))) +
            ∑ i ∈ Finset.range k,
              (k.choose (i + 1) : ℝ) *
                (ascPochhammer ℝ (k - (i + 1))).eval (β + ((i + 1 : ℕ) : ℝ)) *
                (((i + 1).factorial : ℝ) * (j.choose i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]; ring
    rw [hsplit]
    have hrew_sum :
        (∑ i ∈ Finset.range k,
            (k.choose (i + 1) : ℝ) * (ascPochhammer ℝ (k - (i + 1))).eval (β + ((i + 1 : ℕ) : ℝ)) *
              (((i + 1).factorial : ℝ) * (j.choose (i + 1) : ℝ))) +
          (k.choose 0 : ℝ) * (ascPochhammer ℝ (k - 0)).eval (β + (0 : ℕ)) *
            ((Nat.factorial 0 : ℝ) * ((j + 1).choose 0 : ℝ)) =
        ∑ s ∈ Finset.range (k + 1),
          (k.choose s : ℝ) * (ascPochhammer ℝ (k - s)).eval (β + (s : ℝ)) *
            ((s.factorial : ℝ) * (j.choose s : ℝ)) := by
      rw [Finset.sum_range_succ' _ k]; simp
    rw [add_right_comm, hrew_sum, Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
    simp only [Nat.sub_self, ascPochhammer_zero, eval_one, mul_one, Nat.choose_self, Nat.cast_one,
      one_mul]
    rw [add_right_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    have hsub : k - s = (k - (s + 1)) + 1 := by omega
    have hP1 : (ascPochhammer ℝ (k - s)).eval (β + (s : ℝ)) =
        (β + (s : ℝ)) * (ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ)) := by
      rw [hsub]; simpa [Nat.add_comm, add_assoc] using
        ascPochhammer_eval_add_right (β + (s : ℝ)) 1 (k - (s + 1))
    have hP2 : (ascPochhammer ℝ (k - s)).eval (β + 1 + (s : ℝ)) =
        (ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ)) *
          (β + ((s + 1 : ℕ) : ℝ) + ((k - (s + 1) : ℕ) : ℝ)) := by
      rw [hsub, show β + 1 + (s : ℝ) = β + ((s + 1 : ℕ) : ℝ) by push_cast; ring]
      exact ascPochhammer_succ_eval (k - (s + 1)) (β + ((s + 1 : ℕ) : ℝ))
    have hch : (k.choose (s + 1) : ℝ) * (((s + 1).factorial : ℝ)) =
        (k.choose s : ℝ) * ((k - (s + 1) : ℕ) + 1 : ℝ) * (s.factorial : ℝ) := by
      have hnat : k.choose (s + 1) * (s + 1)! = k.choose s * (k - s) * s ! := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - (s + 1)))
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : s + 1 ≤ k)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ k)
        have hfac : (k - s)! = (k - s) * (k - (s + 1))! := by
          rw [show k - s = (k - (s + 1)) + 1 by omega, Nat.factorial_succ]
        calc
          k.choose (s + 1) * (s + 1)! * (k - (s + 1))! = k ! := h1
          _ = k.choose s * s ! * (k - s)! := h2.symm
          _ = k.choose s * s ! * ((k - s) * (k - (s + 1))!) := by rw [hfac]
          _ = k.choose s * (k - s) * s ! * (k - (s + 1))! := by ring
      have hcast : (k.choose (s + 1) : ℝ) * (((s + 1).factorial : ℝ)) =
          (k.choose s : ℝ) * ((k - s : ℕ) : ℝ) * (s.factorial : ℝ) := by exact_mod_cast hnat
      rw [hcast, show k - s = (k - (s + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hsum_arg : (β + (s : ℝ)) + ((k - (s + 1) : ℕ) + 1 : ℝ) =
        β + ((s + 1 : ℕ) : ℝ) + ((k - (s + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hP1, hP2]
    symm
    calc
      (k.choose s : ℝ) *
          ((β + (s : ℝ)) * (ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ))) *
          ((s.factorial : ℝ) * (j.choose s : ℝ)) +
        (k.choose (s + 1) : ℝ) *
          (ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ)) *
          (((s + 1).factorial : ℝ) * (j.choose s : ℝ))
        = (ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ)) * (j.choose s : ℝ) *
            ((k.choose s : ℝ) * (s.factorial : ℝ) * (β + (s : ℝ)) +
              (k.choose (s + 1) : ℝ) * (((s + 1).factorial : ℝ))) := by ring
      _ = (k.choose s : ℝ) *
            ((ascPochhammer ℝ (k - (s + 1))).eval (β + ((s + 1 : ℕ) : ℝ)) *
              (β + ((s + 1 : ℕ) : ℝ) + ((k - (s + 1) : ℕ) : ℝ))) *
            ((s.factorial : ℝ) * (j.choose s : ℝ)) := by rw [hch, ← hsum_arg]; ring


/-- Triangular double-sum index swap
`∑_{k ≤ n} ∑_{m ≤ k} f k m = ∑_{m ≤ n} ∑_{s ≤ n - m} f (m + s) m`. -/
theorem sum_range_sum_range_swap_real (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 1), f k m) =
      ∑ m ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - m + 1), f (m + s) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 1), Nat.sub_self, Finset.sum_range_one, add_zero, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show n + 1 - m = (n - m) + 1 by omega, Finset.sum_range_succ _ (n - m + 1),
      show m + (n - m + 1) = n + 1 by omega]

/-- Triangular double-sum swap `∑_{s ≤ n} ∑_{m ≤ n - s} g s m = ∑_{t ≤ n} ∑_{s ≤ t} g s (t - s)`. -/
theorem sum_range_sum_range_swap_sub (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1), g s m) =
      ∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (t + 1), g s (t - s) := by
  rw [sum_range_sum_range_swap_real n (fun t s ↦ g s (t - s))]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [Nat.add_sub_cancel_left]

/-- Commutativity of triangular double sums `∑_{m ≤ n} ∑_{s ≤ n - m} g m s`. -/
theorem sum_range_sum_range_sub_comm (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - m + 1), g m s) =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1), g m s := by
  have h1 :
      (∑ m ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - m + 1), g m s) =
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 1), g m (k - m) := by
    rw [sum_range_sum_range_swap_real n (fun k m ↦ g m (k - m))]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [Nat.add_sub_cancel_left]
  have h2 :
      (∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1), g m s) =
        ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (k + 1), g (k - s) s := by
    rw [sum_range_sum_range_swap_real n (fun k s ↦ g (k - s) s)]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [Nat.add_sub_cancel_left]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_range_reflect (fun m ↦ g m (k - m)) (k + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hsk]

end Papers.arxiv_2206_02201
