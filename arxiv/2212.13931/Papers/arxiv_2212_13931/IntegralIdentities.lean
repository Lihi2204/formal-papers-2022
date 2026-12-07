module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical and Combinatorial Identities for Backhaul Secrecy Analysis

This module develops the multinomial index-set expansions, improper exponential and
exponential-integral evaluations, and rational partial-fraction decompositions used throughout
the formalization of `arXiv:2212.13931v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Nat Topology

/-! ### Multinomial Index Sets and Expansions -/

/-- Membership characterization for `multiIndexSet`. -/
@[simp, grind =]
lemma mem_multiIndexSet {K n : ℕ} {i : Fin K → ℕ} :
    i ∈ multiIndexSet K n ↔ ∑ k : Fin K, i k = n := by
  simp [multiIndexSet_def]

/-- Multinomial expansion of $(\sum_{k=1}^K f(k))^n$ over `multiIndexSet K n`. -/
theorem sum_pow_eq_sum_multiIndexSet (K n : ℕ) (f : Fin K → ℝ) :
    (∑ k : Fin K, f k) ^ n =
      ∑ i ∈ multiIndexSet K n, (multiCoeff i : ℝ) * ∏ k : Fin K, f k ^ i k := by
  simpa [multiIndexSet_def, multiCoeff_def] using
    (Finset.sum_pow_eq_sum_piAntidiag Finset.univ f n)

/-- Factorial ratio formula for `multiCoeff` on `multiIndexSet K n`. -/
theorem multiCoeff_eq_factorial_div {K n : ℕ} {i : Fin K → ℕ} (hi : i ∈ multiIndexSet K n) :
    (multiCoeff i : ℝ) = (n ! : ℝ) / ∏ k : Fin K, ((i k)! : ℝ) := by
  have hsum : ∑ k : Fin K, i k = n := mem_multiIndexSet.mp hi
  have hspec : (∏ k : Fin K, (i k)!) * multiCoeff i = n ! := by
    simpa [multiCoeff_def, hsum] using Nat.multinomial_spec Finset.univ i
  have hprod_ne : (∏ k : Fin K, ((i k)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i k))
  have hspecR : (∏ k : Fin K, ((i k)! : ℝ)) * (multiCoeff i : ℝ) = (n ! : ℝ) := by
    exact_mod_cast hspec
  rw [mul_comm] at hspecR
  exact eq_div_of_mul_eq hprod_ne hspecR

/-- Positivity of $\tilde{\lambda}_{\mathrm{E}}(\mathbf{i})$ whenever
$\mathbf{i} \in \mathcal{M}^{(n)}$ with $n \ge 1$ and $\lambda_{\mathrm{E}}^{(k)} > 0$
for all $k$. -/
theorem tildeLamE_pos {K n : ℕ} {lamE : Fin K → ℝ} (hlamE : ∀ k, 0 < lamE k)
    (hn : 0 < n) {i : Fin K → ℕ} (hi : i ∈ multiIndexSet K n) :
    0 < tildeLamE lamE i := by
  have hsum : ∑ k : Fin K, i k = n := mem_multiIndexSet.mp hi
  obtain ⟨k0, -, hk0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hn.ne')
  have hk0_pos : 0 < (i k0 : ℝ) * lamE k0 :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0_ne)) (hlamE k0)
  have hle : (i k0 : ℝ) * lamE k0 ≤ ∑ k : Fin K, (i k : ℝ) * lamE k :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlamE k).le)
      (Finset.mem_univ k0)
  exact lt_of_lt_of_le hk0_pos hle

/-- Normalization identity $\sum_{\mathbf{i} \in \mathcal{M}^{(n)}}
\mathrm{hypoMinWeight}(\lambda_{\mathrm{E}}, \mathbf{i}) = 1$ for pairwise distinct positive
eavesdropper rates. -/
theorem sum_hypoMinWeight_eq_one {K : ℕ} [NeZero K] {lamE : Fin K → ℝ}
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) (n : ℕ) :
    ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i = 1 := by
  have hpow := sum_pow_eq_sum_multiIndexSet K n (hypoDistinctWeight lamE)
  rw [sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj, one_pow] at hpow
  exact hpow.symm

/-! ### Improper Exponential and Exponential-Integral Evaluations -/

/-- Improper integral of a decaying exponential on `(c, ∞)`:
$\int_c^\infty e^{-a x}\,dx = \frac{e^{-a c}}{a}$ for $a > 0$. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x in Ioi c, Real.exp (-(a * x)) = Real.exp (-(a * c)) / a := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) c
  simp only [neg_mul, neg_div_neg_eq] at h
  exact h

/-- Improper integral appearing in the SNR-ratio CDF evaluation:
$\int_0^\infty (1 - e^{-a(y(x+1) - 1)}) b e^{-b x}\,dx =
1 - \frac{b e^{-a(y-1)}}{a y + b}$ for $a > 0$, $b > 0$, and $y \ge 1$. -/
theorem integral_Ioi_one_sub_exp_mul_exp {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : 1 ≤ y) :
    ∫ x in Ioi (0 : ℝ),
        (1 - Real.exp (-(a * (y * (x + 1) - 1)))) * (b * Real.exp (-(b * x))) =
      1 - b * Real.exp (-(a * (y - 1))) / (a * y + b) := by
  have hab : 0 < a * y + b := by nlinarith
  have hint1 : IntegrableOn (fun x : ℝ ↦ b * Real.exp (-(b * x))) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ ↦ b * Real.exp (-b * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b
    exact h.congr_fun (fun x _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ b * Real.exp (-(a * (y - 1))) * Real.exp (-((a * y + b) * x))) (Ioi 0) := by
    have h : IntegrableOn
        (fun x : ℝ ↦ b * Real.exp (-(a * (y - 1))) * Real.exp (-(a * y + b) * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hab) 0).const_mul
        (b * Real.exp (-(a * (y - 1))))
    exact h.congr_fun (fun x _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hsplit : (fun x : ℝ ↦
      (1 - Real.exp (-(a * (y * (x + 1) - 1)))) * (b * Real.exp (-(b * x)))) =
      fun x : ℝ ↦ b * Real.exp (-(b * x)) -
        b * Real.exp (-(a * (y - 1))) * Real.exp (-((a * y + b) * x)) := by
    ext x
    have hexp : -(a * (y * (x + 1) - 1)) + -(b * x) = -(a * (y - 1)) + -((a * y + b) * x) := by
      ring
    rw [sub_mul, one_mul, ← mul_assoc, mul_comm (Real.exp _) b, mul_assoc b,
      ← Real.exp_add, hexp, Real.exp_add, ← mul_assoc]
  rw [hsplit, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_mul hb 0, integral_Ioi_exp_neg_mul hab 0]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_div_cancel₀ _ hb.ne', mul_one_div]

/-- Gamma-type exponential moment integral on `(0, ∞)`:
$\int_0^\infty x^n e^{-b x}\,dx = \frac{n!}{b^{n+1}}$ for $b > 0$ and $n \in \mathbb{N}$. -/
theorem integral_Ioi_pow_mul_exp_neg {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(b * x)) = (n ! : ℝ) / b ^ (n + 1) := by
  have hexp := TauCeti.Probability.integral_pow_expMeasure hb n
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hb] at hexp
  have hmul : ∫ x in Ioi (0 : ℝ), (b * Real.exp (-(b * x))) • x ^ n =
      b * ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(b * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hmul] at hexp
  have hdiv : ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(b * x)) =
      ((n ! : ℝ) / b ^ n) / b := eq_div_of_mul_eq hb.ne' (mul_comm _ b ▸ hexp)
  rw [hdiv, div_div, pow_succ]

/-- Shifted exponential-integral evaluation on `(1, ∞)`:
$\int_1^\infty \frac{e^{-a x}}{x + c}\,dx = e^{a c} E_1(a(1 + c))$ for $a > 0$ and $c > 0$. -/
theorem integral_Ioi_exp_neg_div_add {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ x in Ioi (1 : ℝ), Real.exp (-(a * x)) / (x + c) =
      Real.exp (a * c) * Real.expIntegralE1 (a * (1 + c)) := by
  let F : ℝ → ℝ := fun x ↦ -Real.exp (a * c) * Real.expIntegralE1 (a * (x + c))
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x)) / (x + c)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).div_const (1 + c)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hpos : 0 < x + c := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le), neg_mul]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith)
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-(a * x)) / (x + c)) x := by
    intro x (hx : 1 ≤ x)
    have haxc : 0 < a * (x + c) := mul_pos ha (by linarith)
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t + c)) a x := by
      simpa using ((hasDerivAt_id x).add_const c).const_mul a
    have he1 := (Real.hasDerivAt_expIntegralE1 haxc).comp x hlin
    have hF := he1.const_mul (-Real.exp (a * c))
    refine hF.congr_deriv ?_
    have hne : x + c ≠ 0 := by linarith
    have hexp : -(a * (x + c)) + a * c = -(a * x) := by ring
    calc (-Real.exp (a * c)) * (-Real.exp (-(a * (x + c))) / (a * (x + c)) * a)
        = (Real.exp (-(a * (x + c))) * Real.exp (a * c)) / (x + c) := by
          field_simp [ha.ne', hne]
      _ = Real.exp (-(a * x)) / (x + c) := by rw [← Real.exp_add, hexp]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim_arg : Tendsto (fun x : ℝ ↦ a * (x + c)) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop ha (tendsto_atTop_add_const_right _ c tendsto_id)
    have hzero : Tendsto (fun x : ℝ ↦ Real.expIntegralE1 (a * (x + c))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_exp_neg_atTop_nhds_zero.comp hlim_arg).div_atTop hlim_arg)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
      have hpos : 0 < a * (x + c) := mul_pos ha (by linarith)
      rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hpos).le]
      exact Real.expIntegralE1_le_exp_neg_div hpos
    simpa [F] using hzero.const_mul (-Real.exp (a * c))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hftc

/-- Partial-fraction exponential integral evaluation on `(1, ∞)` in terms of `Real.expIntegralE1`:
$\int_1^\infty \frac{b e^{-a(x-1)}}{x(a x + b)}\,dx = e^a E_1(a) - e^{a+b} E_1(a+b)$
for $a > 0$ and $b > 0$. -/
theorem integral_Ioi_one_exp_neg_div_mul_add_eq_E1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (1 : ℝ), (b * Real.exp (-(a * (x - 1)))) / (x * (a * x + b)) =
      Real.exp a * Real.expIntegralE1 a - Real.exp (a + b) * Real.expIntegralE1 (a + b) := by
  have hba : 0 < b / a := div_pos hb ha
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp a * (Real.exp (-(a * x)) / x)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul (Real.exp a)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    calc Real.exp a * (Real.exp (-(a * x)) / x)
        ≤ Real.exp a * (Real.exp (-(a * x)) / 1) := by
          gcongr
      _ = Real.exp a * Real.exp (-(a * x)) := by rw [div_one]
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ Real.exp a * (Real.exp (-(a * x)) / (x + b / a))) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul (Real.exp a)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hpos : 0 < x + b / a := by linarith
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    calc Real.exp a * (Real.exp (-(a * x)) / (x + b / a))
        ≤ Real.exp a * (Real.exp (-(a * x)) / 1) := by
          gcongr; linarith
      _ = Real.exp a * Real.exp (-(a * x)) := by rw [div_one]
  have hcongr : ∫ x in Ioi (1 : ℝ), (b * Real.exp (-(a * (x - 1)))) / (x * (a * x + b)) =
      ∫ x in Ioi (1 : ℝ), (Real.exp a * (Real.exp (-(a * x)) / x) -
        Real.exp a * (Real.exp (-(a * x)) / (x + b / a))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hx0 : x ≠ 0 := by linarith
    have haxb : a * x + b ≠ 0 := by positivity
    have hxb : x + b / a ≠ 0 := by positivity
    have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [ha.ne', hx0, haxb, hxb]
    ring
  rw [hcongr, integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
  have hI1 : ∫ x in Ioi (1 : ℝ), Real.exp (-(a * x)) / x = Real.expIntegralE1 a := by
    have hcomp := Measure.integral_comp_mul_left
      (Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t)) a
    rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hcomp
    have hcomp' : ∫ x, a * Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t) (a * x) =
        ∫ y, Set.indicator (Ioi a) (fun t : ℝ ↦ Real.exp (-t) / t) y := by
      rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    have hind : (fun x : ℝ ↦ a * Set.indicator (Ioi a) (fun t ↦ Real.exp (-t) / t) (a * x)) =
        Set.indicator (Ioi 1) (fun x : ℝ ↦ Real.exp (-(a * x)) / x) := by
      ext x
      by_cases hx : 1 < x
      · have hax : a < a * x := lt_mul_of_one_lt_right ha hx
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hax)]
        field_simp [ha.ne']
      · have hax : ¬(a < a * x) := fun h ↦ hx ((lt_mul_iff_one_lt_right ha).mp h)
        simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hx)),
          Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hax))]
    rw [← integral_indicator measurableSet_Ioi, ← hind, hcomp',
      integral_indicator measurableSet_Ioi, Real.expIntegralE1_apply]
  have hI2 := integral_Ioi_exp_neg_div_add ha hba
  have ha1ba : a * (1 + b / a) = a + b := by field_simp [ha.ne']
  have haba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  rw [hI1, hI2, ha1ba, haba]
  calc Real.exp a * Real.expIntegralE1 a -
        Real.exp a * (Real.exp b * Real.expIntegralE1 (a + b))
      = Real.exp a * Real.expIntegralE1 a -
        (Real.exp a * Real.exp b) * Real.expIntegralE1 (a + b) := by ring
    _ = Real.exp a * Real.expIntegralE1 a - Real.exp (a + b) * Real.expIntegralE1 (a + b) := by
        rw [← Real.exp_add]

/-- Partial-fraction exponential integral evaluation on `(1, ∞)` in terms of
`Real.cauchyExpIntegral` ($\mathrm{Ei}$), matching the closed-form ESR expressions in
`arXiv:2212.13931v3`:
$\int_1^\infty \frac{b e^{-a(x-1)}}{x(a x + b)}\,dx =
e^{a+b} \mathrm{Ei}(-(a+b)) - e^a \mathrm{Ei}(-a)$ for $a > 0$ and $b > 0$. -/
theorem integral_Ioi_one_exp_neg_div_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (1 : ℝ), (b * Real.exp (-(a * (x - 1)))) / (x * (a * x + b)) =
      Real.exp (a + b) * Real.cauchyExpIntegral (-(a + b)) -
        Real.exp a * Real.cauchyExpIntegral (-a) := by
  rw [integral_Ioi_one_exp_neg_div_mul_add_eq_E1 ha hb,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 ha,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (add_pos ha hb)]
  ring

private lemma hasDerivAt_exp_neg_mul_sum_inv_pow (m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt
      (fun u : ℝ ↦ Real.exp (-u) * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / u ^ (j + 1))
      (-Real.exp (-z) / z + (-1 : ℝ) ^ m * (m ! : ℝ) * Real.exp (-z) / z ^ (m + 1)) z := by
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have hd_term : ∀ j ∈ Finset.range m,
      HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ j * (j ! : ℝ) / u ^ (j + 1))
        ((-1 : ℝ) ^ (j + 1) * ((j + 1)! : ℝ) / z ^ (j + 2)) z := by
    intro j _
    have hpow := (hasDerivAt_pow (j + 1) z).inv (pow_ne_zero (j + 1) hz.ne')
    have hmul := hpow.const_mul ((-1 : ℝ) ^ j * (j ! : ℝ))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ)]
      field_simp [hz.ne', hj1]
      ring
  have hd_sum := HasDerivAt.fun_sum hd_term
  have hprod := hd_exp.mul hd_sum
  refine hprod.congr_deriv ?_
  let g : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (j ! : ℝ) / z ^ (j + 1)
  have htelesc : (∑ j ∈ Finset.range m, (g j - g (j + 1))) =
      1 / z - (-1 : ℝ) ^ m * (m ! : ℝ) / z ^ (m + 1) := by
    rw [Finset.sum_range_sub' g m]
    simp [g]
  calc (-Real.exp (-z)) * (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / z ^ (j + 1)) +
        Real.exp (-z) * (∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * ((j + 1)! : ℝ) / z ^ (j + 2))
      = -Real.exp (-z) * ∑ j ∈ Finset.range m, (g j - g (j + 1)) := by
          simp only [g]
          rw [Finset.sum_sub_distrib, mul_sub]
          ring
    _ = -Real.exp (-z) * (1 / z - (-1 : ℝ) ^ m * (m ! : ℝ) / z ^ (m + 1)) := by rw [htelesc]
    _ = -Real.exp (-z) / z + (-1 : ℝ) ^ m * (m ! : ℝ) * Real.exp (-z) / z ^ (m + 1) := by ring

/-- Evaluation of the higher-order pole integral on `(1, ∞)`:
$\int_1^\infty \frac{e^{-a(x-1)}}{(x + c)^{m+1}}\,dx = \mathrm{expPoleTail}\,a\,c\,m$
for all $a > 0$, $c > 0$, and $m \in \mathbb{N}$. -/
theorem integral_Ioi_one_exp_neg_div_add_pow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (m : ℕ) :
    ∫ x in Ioi (1 : ℝ), Real.exp (-(a * (x - 1))) / (x + c) ^ (m + 1) =
      expPoleTail a c m := by
  let C : ℝ := ((-1 : ℝ) ^ m / (m ! : ℝ)) * a ^ m * Real.exp (a * (1 + c))
  let G : ℝ → ℝ := fun u ↦ Real.expIntegralE1 u -
    Real.exp (-u) * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / u ^ (j + 1)
  let F : ℝ → ℝ := fun x ↦ -C * G (a * (x + c))
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * (x - 1))) / (x + c) ^ (m + 1)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1).const_mul
      (Real.exp a / (1 + c) ^ (m + 1))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hpos : 0 < x + c := by linarith
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    have hexp : Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hpow : (1 + c) ^ (m + 1) ≤ (x + c) ^ (m + 1) := by gcongr
    calc Real.exp a * Real.exp (-(a * x)) / (x + c) ^ (m + 1)
        ≤ Real.exp a * Real.exp (-(a * x)) / (1 + c) ^ (m + 1) := by gcongr
      _ = Real.exp a / (1 + c) ^ (m + 1) * Real.exp (-(a * x)) := by ring
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt F (Real.exp (-(a * (x - 1))) / (x + c) ^ (m + 1)) x := by
    intro x (hx : 1 ≤ x)
    have haxc : 0 < a * (x + c) := mul_pos ha (by linarith)
    have hG : HasDerivAt G
        (-((-1 : ℝ) ^ m * (m ! : ℝ) * Real.exp (-(a * (x + c))) / (a * (x + c)) ^ (m + 1)))
        (a * (x + c)) := by
      have hd1 := Real.hasDerivAt_expIntegralE1 haxc
      have hd2 := hasDerivAt_exp_neg_mul_sum_inv_pow m haxc
      refine (hd1.sub hd2).congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t + c)) a x := by
      simpa using ((hasDerivAt_id x).add_const c).const_mul a
    have hF := (hG.comp x hlin).const_mul (-C)
    refine hF.congr_deriv ?_
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hxc : x + c ≠ 0 := by linarith
    have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hexp : Real.exp (a * (1 + c)) * Real.exp (-(a * (x + c))) =
        Real.exp (-(a * (x - 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [C]
    rw [mul_pow, pow_succ a m]
    field_simp [hfac, ha.ne', hxc]
    rw [hsign, one_mul, hexp]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim_arg : Tendsto (fun x : ℝ ↦ a * (x + c)) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop ha (tendsto_atTop_add_const_right _ c tendsto_id)
    have he1_lim : Tendsto (fun x : ℝ ↦ Real.expIntegralE1 (a * (x + c))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_exp_neg_atTop_nhds_zero.comp hlim_arg).div_atTop hlim_arg)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
      have hpos : 0 < a * (x + c) := mul_pos ha (by linarith)
      rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hpos).le]
      exact Real.expIntegralE1_le_exp_neg_div hpos
    have hsum_lim : Tendsto (fun u : ℝ ↦
        Real.exp (-u) * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j ! : ℝ) / u ^ (j + 1))
        atTop (𝓝 0) := by
      have hfin : Tendsto (fun u : ℝ ↦ ∑ j ∈ Finset.range m,
          ((-1 : ℝ) ^ j * (j ! : ℝ)) * (Real.exp (-u) / u ^ (j + 1))) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range m, 0 := by simp
        rw [h0]
        refine tendsto_finsetSum (Finset.range m) fun j _ ↦ ?_
        have hterm : Tendsto (fun u : ℝ ↦ Real.exp (-u) / u ^ (j + 1)) atTop (𝓝 0) :=
          tendsto_exp_neg_atTop_nhds_zero.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero j))
        simpa using hterm.const_mul ((-1 : ℝ) ^ j * (j ! : ℝ))
      refine hfin.congr fun u ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hG_lim : Tendsto (fun x : ℝ ↦ G (a * (x + c))) atTop (𝓝 0) := by
      simpa [G] using he1_lim.sub (hsum_lim.comp hlim_arg)
    simpa [F] using hG_lim.const_mul (-C)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F, C, G, expPoleTail_def] using hftc

/-! ### Rational Partial Fractions for OTS Ergodic Secrecy Rate -/

/-- Partial-fraction expansion of $\frac{1}{x(x+a)^m}$ for $a \ne 0$, $x \ne 0$,
and $x + a \ne 0$. -/
theorem inv_mul_add_pow_eq_partial_fraction {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0)
    (hxa : x + a ≠ 0) (m : ℕ) :
    1 / (x * (x + a) ^ m) =
      1 / (a ^ m * x) - ∑ j ∈ Finset.Icc 1 m, 1 / (a ^ (m + 1 - j) * (x + a) ^ j) := by
  have ham : a ^ m ≠ 0 := pow_ne_zero m ha
  have hxam : (x + a) ^ m ≠ 0 := pow_ne_zero m hxa
  have hgeom : (∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j)) * x =
      (x + a) ^ m - a ^ m := by
    have hreidx : ∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j) =
        ∑ r ∈ Finset.range m, a ^ r * (x + a) ^ (m - 1 - r) := by
      refine Finset.sum_nbij' (fun j ↦ j - 1) (fun r ↦ r + 1)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun r _ ↦ by omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 2; omega)
    rw [hreidx]
    have hgs := congrArg Neg.neg (geom_sum₂_mul a (x + a) m)
    linear_combination hgs
  have hsum_eq : ∑ j ∈ Finset.Icc 1 m, 1 / (a ^ (m + 1 - j) * (x + a) ^ j) =
      (∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j)) / (a ^ m * (x + a) ^ m) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have haj : a ^ (m + 1 - j) ≠ 0 := pow_ne_zero _ ha
    have hxaj : (x + a) ^ j ≠ 0 := pow_ne_zero _ hxa
    have ha_exp : a ^ m = a ^ (m + 1 - j) * a ^ (j - 1) := by
      rw [← pow_add]; congr 1; omega
    have hxa_exp : (x + a) ^ m = (x + a) ^ j * (x + a) ^ (m - j) := by
      rw [← pow_add]; congr 1; omega
    rw [ha_exp, hxa_exp]
    field_simp [haj, pow_ne_zero (j - 1) ha, hxaj, pow_ne_zero (m - j) hxa]
  rw [hsum_eq]
  have hnum : (x + a) ^ m - (∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j)) * x =
      a ^ m := by
    linear_combination -hgeom
  calc 1 / (x * (x + a) ^ m)
      = a ^ m / (a ^ m * (x * (x + a) ^ m)) := by
          rw [← mul_div_mul_left 1 (x * (x + a) ^ m) ham, mul_one]
    _ = ((x + a) ^ m - (∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j)) * x) /
          (a ^ m * (x * (x + a) ^ m)) := by rw [hnum]
    _ = 1 / (a ^ m * x) -
          (∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (x + a) ^ (m - j)) / (a ^ m * (x + a) ^ m) := by
        rw [sub_div]
        congr 1 <;> field_simp [ha, hx, hxa, ham, hxam]

/-- Partial-fraction decomposition of $\frac{1}{x \prod_{k : \mathrm{Fin}\,K} (x + a_k)^{i_k}}$
for pairwise distinct positive poles $a_k > 0$ and multi-index $i$ with $\sum_k i_k \ge 1$. -/
theorem ots_partial_fraction {K : ℕ} {a : Fin K → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_inj : Function.Injective a) {i : Fin K → ℕ} (hi_pos : 0 < ∑ k : Fin K, i k)
    {x : ℝ} (hx : 0 < x) :
    1 / (x * ∏ k : Fin K, (x + a k) ^ i k) =
      otsZeroRes a i / x +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j / (x + a k) ^ j := by
  let ι := Σ k : Fin K, Fin (i k)
  let r : ι → ℝ := fun p ↦ a p.1
  have hnonempty : Nonempty ι := by
    by_contra hempty
    have hzero : ∑ k : Fin K, i k = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_contra hik
      exact hempty ⟨⟨k, ⟨0, Nat.pos_of_ne_zero hik⟩⟩⟩
    omega
  have hz : ∀ p : ι, x + algebraMap ℝ ℝ (r p) ≠ 0 := fun p ↦ by
    simp only [Algebra.algebraMap_self, RingHom.id_apply, r]
    linarith [ha_pos p.1]
  have hpf := TauCeti.Probability.prod_div_add_eq_sum_hypoexponentialCoeff r hz
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpf
  have hprod_lhs : ∏ p : ι, r p / (x + r p) =
      (∏ k : Fin K, a k ^ i k) / ∏ k : Fin K, (x + a k) ^ i k := by
    rw [Finset.prod_div_distrib, Fintype.prod_sigma, Fintype.prod_sigma]
    congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ by simp [r]
  have hcard : ∀ k : Fin K, #{p : ι | r p = a k} = i k := fun k ↦ by
    have hfilt : Finset.univ.filter (fun p : ι ↦ r p = a k) =
        (Finset.univ : Finset (Fin (i k))).map
          ⟨fun q : Fin (i k) ↦ (⟨k, q⟩ : ι),
            fun q₁ q₂ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2⟩ := by
      ext ⟨k', q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, r]
      constructor
      · intro h
        obtain rfl := ha_inj h
        exact ⟨q, rfl⟩
      · rintro ⟨q', h⟩
        change (⟨k, q'⟩ : ι) = ⟨k', q⟩ at h
        obtain rfl : k = k' := congrArg Sigma.fst h
        obtain rfl : q' = q := eq_of_heq (Sigma.ext_iff.mp h).2
        rfl
    rw [hfilt, Finset.card_map, Finset.card_fin]
  have himg : ∑ ρ ∈ Finset.univ.image r, ∑ m ∈ Finset.Icc 1 #{p : ι | r p = ρ},
      TauCeti.Probability.hypoexponentialCoeff r ρ m / (x + ρ) ^ m =
      ∑ k : Fin K, ∑ m ∈ Finset.Icc 1 (i k),
        TauCeti.Probability.hypoexponentialCoeff r (a k) m / (x + a k) ^ m := by
    have hsub : Finset.univ.image r ⊆ Finset.univ.image a := by
      intro ρ hρ
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hρ
      exact Finset.mem_image_of_mem a (Finset.mem_univ p.1)
    rw [Finset.sum_subset hsub (fun ρ _ hnot ↦ by
      have h0 : #{p : ι | r p = ρ} = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun p _ h ↦
          hnot (h ▸ Finset.mem_image_of_mem r (Finset.mem_univ p)))
      simp [h0])]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ ha_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hcard k]
  rw [hprod_lhs, himg] at hpf
  have hP_pos : 0 < ∏ k : Fin K, a k ^ i k :=
    Finset.prod_pos fun k _ ↦ pow_pos (ha_pos k) (i k)
  have hden_pos : 0 < ∏ k : Fin K, (x + a k) ^ i k :=
    Finset.prod_pos fun k _ ↦ pow_pos (add_pos hx (ha_pos k)) (i k)
  have hinv_prod : 1 / (x * ∏ k : Fin K, (x + a k) ^ i k) =
      (∏ k : Fin K, a k ^ i k)⁻¹ *
        ∑ k : Fin K, ∑ m ∈ Finset.Icc 1 (i k),
          TauCeti.Probability.hypoexponentialCoeff r (a k) m *
            (1 / (x * (x + a k) ^ m)) := by
    have hdiv_x : 1 / (x * ∏ k : Fin K, (x + a k) ^ i k) =
        (∏ k : Fin K, a k ^ i k)⁻¹ *
          ((∏ k : Fin K, a k ^ i k) / ∏ k : Fin K, (x + a k) ^ i k) / x := by
      field_simp [hP_pos.ne', hden_pos.ne', hx.ne']
    rw [hdiv_x, hpf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hinv_prod]
  have hexpand : ∑ k : Fin K, ∑ m ∈ Finset.Icc 1 (i k),
      TauCeti.Probability.hypoexponentialCoeff r (a k) m * (1 / (x * (x + a k) ^ m)) =
      (∑ k : Fin K, ∑ m ∈ Finset.Icc 1 (i k),
        TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ m) / x -
      ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k),
        (∑ m ∈ Finset.Icc j (i k),
          TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
            (x + a k) ^ j := by
    have hterm : ∀ k : Fin K, ∀ m ∈ Finset.Icc 1 (i k),
        TauCeti.Probability.hypoexponentialCoeff r (a k) m * (1 / (x * (x + a k) ^ m)) =
          (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ m) / x -
          ∑ j ∈ Finset.Icc 1 m,
            (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
              (x + a k) ^ j := by
      intro k m _
      rw [inv_mul_add_pow_eq_partial_fraction (ha_pos k).ne' hx.ne'
        (add_pos hx (ha_pos k)).ne' m, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl (hterm k)]
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∀ m ∈ Finset.Icc 1 (i k),
        (∑ j ∈ Finset.Icc 1 m,
          (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
            (x + a k) ^ j) =
        ∑ j ∈ Finset.Icc 1 (i k), if j ≤ m then
          (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
            (x + a k) ^ j else 0 := by
      intro m hm
      have hm_le : m ≤ i k := (Finset.mem_Icc.mp hm).2
      have hsub : Finset.Icc 1 m = (Finset.Icc 1 (i k)).filter (fun j ↦ j ≤ m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    have h2 : ∀ j ∈ Finset.Icc 1 (i k),
        (∑ m ∈ Finset.Icc j (i k),
          (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
            (x + a k) ^ j) =
        ∑ m ∈ Finset.Icc 1 (i k), if j ≤ m then
          (TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ (m + 1 - j)) /
            (x + a k) ^ j else 0 := by
      intro j hj
      have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hsub : Finset.Icc j (i k) = (Finset.Icc 1 (i k)).filter (fun m ↦ j ≤ m) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_div _ _ _).symm
  have hsum_weights : (∑ k : Fin K, ∑ m ∈ Finset.Icc 1 (i k),
      TauCeti.Probability.hypoexponentialCoeff r (a k) m / a k ^ m) = 1 := by
    have h0 := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow
      (r := r) (fun p ↦ (ha_pos p.1).ne')
    have hsub : Finset.univ.image r ⊆ Finset.univ.image a := by
      intro ρ hρ
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hρ
      exact Finset.mem_image_of_mem a (Finset.mem_univ p.1)
    rw [← h0, Finset.sum_subset hsub (fun ρ _ hnot ↦ by
      have h0' : #{p : ι | r p = ρ} = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun p _ h ↦
          hnot (h ▸ Finset.mem_image_of_mem r (Finset.mem_univ p)))
      simp [h0'])]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ ha_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hcard k]
  rw [hexpand, hsum_weights, mul_sub, sub_eq_add_neg]
  simp only [otsZeroRes_def, otsPoleRes_def, r]
  congr 1
  · ring
  · rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

end Papers.arxiv_2212_13931
