module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.BicriticalAndWhittakerPGF

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Large-Time Extinction Asymptotics in the Non-Critical $A$, Critical $B$ Regime (Theorem 2(b))

Formalizes Theorem 2(b) of Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem Cells and
Their Descendants under Different Criticality Assumptions* (`arXiv:2204.11941`), Section 4.3 and
Supplement (`Proof of Theorem 2b`), extending the Whittaker $M$ positive-real asymptotic to
$-1 < \mathrm{Re}(\mu - \kappa + 1 / 2)$ and proving the extinction probability limits and
$O(1 / t)$ rates without any extraneous real-part restriction on $\theta_2 - \theta_1 - 1 / 2$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.noncriticalACriticalBExtinctionProb`,
  `Papers.arxiv_2204_11941.noncriticalACriticalBExtinctionProb_def`
- `Papers.arxiv_2204_11941.tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun_of_neg_one_lt_re`,
  `Papers.arxiv_2204_11941.tendsto_whittakerM_ofReal_div_asymptotic_of_neg_one_lt_re`,
  `Papers.arxiv_2204_11941.neg_one_lt_theta2_sub_theta1_sub_half_re`
- `Papers.arxiv_2204_11941.theorem2b_supercriticalA_asymptotics`,
  `Papers.arxiv_2204_11941.theorem2b_subcriticalA_asymptotics`,
  `Papers.arxiv_2204_11941.theorem2b_noncriticalA_criticalB_asymptotics`,
  `Papers.arxiv_2204_11941.theorem2b_noncriticalA_criticalB_backward_asymptotics`

## Source correspondence

- `arxiv.tex`:
  - Section 4.3, Theorem 2(b) and Supplement (`Proof of Theorem 2b`):
    `noncriticalACriticalBExtinctionProb`, `theorem2b_supercriticalA_asymptotics`,
    `theorem2b_subcriticalA_asymptotics`, `theorem2b_noncriticalA_criticalB_asymptotics`,
    `theorem2b_noncriticalA_criticalB_backward_asymptotics`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory Polynomial
open scoped Interval Nat Topology

namespace Papers.arxiv_2204_11941

/-! ### 1. Extension of regularized Kummer and Whittaker $M$ asymptotics -/

private lemma cexp_neg_mul_cexp (z : ℂ) : Complex.exp (-z) * Complex.exp z = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma cpow_neg_mul_cpow {z : ℂ} (hz : z ≠ 0) (s : ℂ) : z ^ (-s) * z ^ s = 1 := by
  rw [← Complex.cpow_add _ _ hz, neg_add_cancel, Complex.cpow_zero]

private lemma tendsto_cexp_neg_mul_cpow (s : ℂ) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(x : ℂ)) * (x : ℂ) ^ s) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let n : ℕ := Nat.ceil (max 0 s.re)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx1), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1
    ((le_max_right 0 s.re).trans (Nat.le_ceil _))

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  (Complex.ofRealCLM.hasDerivAt (x := t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_ofReal_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t :=
  (((hasDerivAt_id (t : ℂ)).cpow_const
    (Or.inl (by change 0 < ((t : ℂ)).re; simpa using ht))).comp t
    (hasDerivAt_ofReal_complex t)).congr_deriv (by simp)

private lemma continuousOn_cexp_mul_cpow (s : ℂ) {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s) S :=
  ((Complex.continuous_exp.comp Complex.continuous_ofReal).continuousOn).mul
    (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ Or.inl (by simpa using hS t ht))

private lemma continuousOn_real_exp_mul_rpow (r : ℝ) {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ ↦ Real.exp t * t ^ r) S :=
  Real.continuous_exp.continuousOn.mul
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hS t ht).ne')

private lemma integral_real_exp_mul_rpow_le (r : ℝ) {M x : ℝ} (hM1 : 1 ≤ M)
    (hMr : 2 * |r| ≤ M) (hMx : M ≤ x) :
    ∫ t in M..x, Real.exp t * t ^ r ≤ 2 * (Real.exp x * x ^ r) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hpos : ∀ t ∈ Icc M x, 0 < t := fun _ ht ↦ hM0.trans_le ht.1
  let w : ℝ → ℝ := fun t ↦ Real.exp t * t ^ r
  let w' : ℝ → ℝ := fun t ↦ Real.exp t * t ^ r + Real.exp t * (r * t ^ (r - 1))
  have hw_cont : ContinuousOn w (Icc M x) := continuousOn_real_exp_mul_rpow r hpos
  have hw'_cont : ContinuousOn w' (Icc M x) :=
    hw_cont.add (Real.continuous_exp.continuousOn.mul (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hpos t ht).ne')))
  have hftc : ∫ t in M..x, (2 * w' t) = 2 * (w x - w M) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (f' := w')
        (fun t ht ↦ by
          have ht0 := hpos t (uIcc_of_le hMx ▸ ht)
          exact (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_rpow_const (x := t) (Or.inl ht0.ne')))
        (hw'_cont.intervalIntegrable_of_Icc hMx)]
  have hmono : ∫ t in M..x, w t ≤ ∫ t in M..x, (2 * w' t) := by
    refine intervalIntegral.integral_mono_on hMx (hw_cont.intervalIntegrable_of_Icc hMx)
      ((hw'_cont.const_mul 2).intervalIntegrable_of_Icc hMx) fun t ht ↦ ?_
    have ht0 : 0 < t := hpos t ht
    have hfac : w' t = w t * (1 + r / t) := by
      dsimp only [w', w]; rw [Real.rpow_sub_one ht0.ne' r]; field_simp [ht0.ne']
    have habs : |r| / t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht0 zero_lt_two]; linarith [hMr.trans ht.1]
    have hneg : -(|r| / t) ≤ r / t := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le r) ht0.le
    have hlow : 1 / 2 ≤ 1 + r / t := by linarith [neg_le_neg habs]
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ Real.exp t * t ^ r)
    rw [hfac]; dsimp only [w] at *; linarith
  have hwM : 0 < w M := by dsimp only [w]; positivity
  linarith [show w x = Real.exp x * x ^ r from rfl]

private lemma tendsto_cexp_neg_mul_cpow_neg_mul_integral_cexp_mul_cpow_mul_o
    (s : ℂ) {ε : ℝ → ℂ} (hε_cont : ContinuousOn ε (Ici 1)) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto
      (fun x : ℝ ↦ Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) *
        ∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  set δ : ℝ := η / 4; have hδ : 0 < δ := by positivity
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hε_lim δ hδ
  set M : ℝ := max (max 1 (2 * |s.re|)) M₁
  have hM1 : 1 ≤ M := (le_max_left 1 _).trans (le_max_left _ _)
  have hMr : 2 * |s.re| ≤ M := (le_max_right 1 _).trans (le_max_left _ _)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let f : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t
  have hf_cont : ContinuousOn f (Ici 1) :=
    (continuousOn_cexp_mul_cpow s fun _ ht ↦ zero_lt_one.trans_le ht).mul hε_cont
  set C₀ : ℝ := ∫ t in (1 : ℝ)..M, ‖f t‖
  have hC₀ : 0 ≤ C₀ := intervalIntegral.integral_nonneg hM1 fun _ _ ↦ norm_nonneg _
  have hlim_C₀ : Tendsto (fun x : ℝ ↦ Real.exp (-x) * x ^ (-s.re) * C₀) atTop (𝓝 0) := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_cexp_neg_mul_cpow (-s))).mul_const C₀
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hlim_C₀ (η / 2) (half_pos hη)
  refine ⟨max M M₂, fun x hx ↦ ?_⟩
  have hMx : M ≤ x := (le_max_left M M₂).trans hx
  have hx0 : 0 < x := hM0.trans_le hMx
  have hsub_Mx : Icc M x ⊆ Ici 1 := fun (_ : ℝ) ht ↦ hM1.trans ht.1
  have hsplit : ∫ t in (1 : ℝ)..x, f t = (∫ t in (1 : ℝ)..M, f t) + (∫ t in M..x, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hM1)
      ((hf_cont.mono hsub_Mx).intervalIntegrable_of_Icc hMx)).symm
  have hpart2 : ‖∫ t in M..x, f t‖ ≤ δ * (2 * (Real.exp x * x ^ s.re)) := by
    have hpt : ∀ t ∈ Icc M x, ‖f t‖ ≤ δ * (Real.exp t * t ^ s.re) := fun t ht ↦ by
      have ht0 : 0 < t := hM0.trans_le ht.1
      have hεt : ‖ε t‖ ≤ δ := by
        simpa [Real.dist_eq] using (hM₁ t ((le_max_right _ _).trans ht.1)).le
      dsimp only [f]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, mul_comm δ]
      exact mul_le_mul_of_nonneg_left hεt (by positivity)
    have hint := intervalIntegral.integral_mono_on hMx
      (((hf_cont.mono hsub_Mx).norm).intervalIntegrable_of_Icc (μ := volume) hMx)
      (((continuousOn_real_exp_mul_rpow s.re fun (t : ℝ) (ht : t ∈ Icc M x) ↦
        hM0.trans_le ht.1).const_mul δ).intervalIntegrable_of_Icc hMx) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    exact (intervalIntegral.norm_integral_le_integral_norm hMx).trans (hint.trans
      (mul_le_mul_of_nonneg_left (integral_real_exp_mul_rpow_le s.re hM1 hMr hMx) hδ.le))
  have hscale : ‖Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s)‖ = Real.exp (-x) * x ^ (-s.re) := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
  have h1_lt : Real.exp (-x) * x ^ (-s.re) * C₀ < η / 2 := by
    have hdist := hM₂ x ((le_max_right M M₂).trans hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist; exact hdist
  have h2_eq : (Real.exp (-x) * x ^ (-s.re)) * (δ * (2 * (Real.exp x * x ^ s.re))) = η / 2 := by
    have he : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : x ^ (-s.re) * x ^ s.re = 1 := by
      rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
    calc (Real.exp (-x) * x ^ (-s.re)) * (δ * (2 * (Real.exp x * x ^ s.re)))
        = 2 * (η / 4) * ((Real.exp (-x) * Real.exp x) * (x ^ (-s.re) * x ^ s.re)) := by ring
      _ = η / 2 := by rw [he, hp]; ring
  rw [dist_zero_right, norm_mul, hscale, hsplit]
  have htri : ‖(∫ t in (1 : ℝ)..M, f t) + (∫ t in M..x, f t)‖ ≤
      C₀ + δ * (2 * (Real.exp x * x ^ s.re)) :=
    (norm_add_le _ _).trans
      (add_le_add (intervalIntegral.norm_integral_le_integral_norm hM1) hpart2)
  have hmul_le := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ Real.exp (-x) * x ^ (-s.re))
  linarith

private lemma tendsto_cexp_neg_mul_cpow_neg_mul_integral_cexp_mul_cpow (s : ℂ) :
    Tendsto
      (fun x : ℝ ↦ Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) *
        ∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s)
      atTop (𝓝 1) := by
  have hε_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Ici 1) :=
    Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht).ne'
  have hε_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.congr
      fun t ↦ Complex.ofReal_inv t).trans (le_of_eq (by simp))
  have hcomb := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (((tendsto_cexp_neg_mul_cpow (-s)).mul_const (Complex.exp 1)).add
      ((tendsto_cexp_neg_mul_cpow_neg_mul_integral_cexp_mul_cpow_mul_o s
        hε_cont hε_lim).const_mul s))
  rw [zero_mul, mul_zero, add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
  let f : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s
  let g : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s * (t : ℂ)⁻¹
  have hf_cont : ContinuousOn f (Icc 1 x) :=
    continuousOn_cexp_mul_cpow s fun _ ht ↦ zero_lt_one.trans_le ht.1
  have hg_cont : ContinuousOn g (Icc 1 x) :=
    hf_cont.mul (Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne')
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt f (f t + s * g t) t := fun t ht ↦ by
    have ht0 := zero_lt_one.trans_le (uIcc_of_le hx ▸ ht).1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    refine ((hasDerivAt_ofReal_complex t).cexp.mul (hasDerivAt_ofReal_cpow s ht0)).congr_deriv ?_
    have hpow : (t : ℂ) ^ (s - 1) = (t : ℂ) ^ s * (t : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ htC, Complex.cpow_neg_one]
    dsimp only [f, g]; rw [hpow]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hf_cont.add (hg_cont.const_mul s)).intervalIntegrable_of_Icc hx)
  rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable_of_Icc hx)
    ((hg_cont.const_mul s).intervalIntegrable_of_Icc hx),
    intervalIntegral.integral_const_mul] at hftc
  set I₁ : ℂ := ∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s
  set I₂ : ℂ := ∫ t in (1 : ℝ)..x, g t
  have hf1 : f 1 = Complex.exp 1 := by simp [f]
  have hftc' : I₁ + s * I₂ = f x - Complex.exp 1 := by
    simpa [I₁, I₂, f, hf1] using hftc
  have hsum : Complex.exp 1 + s * I₂ = f x - I₁ := by
    rw [eq_sub_of_add_eq' hftc']; ring
  dsimp only [f] at hsum
  calc 1 - (Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) * Complex.exp 1 +
          s * (Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) * I₂))
      = 1 - Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) * (Complex.exp 1 + s * I₂) := by ring
    _ = 1 - (Complex.exp (-(x : ℂ)) * Complex.exp (x : ℂ)) * ((x : ℂ) ^ (-s) * (x : ℂ) ^ s) +
          Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) * I₁ := by
          rw [hsum]; ring
    _ = Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-s) * I₁ := by
          rw [cexp_neg_mul_cexp, cpow_neg_mul_cpow hxC]; ring

private lemma mul_deriv_regularizedHGFun_singleton_add (a b z : ℂ) :
    z * deriv (Complex.regularizedHGFun {a} {b}) z + a * Complex.regularizedHGFun {a} {b} z =
      a * Complex.regularizedHGFun {a + 1} {b} z := by
  let g : ℕ → ℂ := fun n ↦ (n : ℂ) * Complex.regularizedHGFunCoeff {a} {b} n * z ^ n
  have hg : HasSum g (z * deriv (Complex.regularizedHGFun {a} {b}) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using ((Complex.hasSum_deriv_regularizedHGFun (a := {a}) (b := {b}) (by simp)
      z).mul_left z).congr_fun fun k ↦ by rw [pow_succ]; ring
  refine (hg.add ((Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left
    a)).unique (((Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b}) (by simp) z).mul_left
    a).congr_fun fun n ↦ ?_)
  dsimp only [g, Complex.regularizedHGFunCoeff]
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  have hpoch : ((n : ℂ) + a) * (ascPochhammer ℂ n).eval a =
      a * (ascPochhammer ℂ n).eval (a + 1) := by
    rw [add_comm, mul_comm, ← ascPochhammer_succ_eval, ascPochhammer_succ_left,
      eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
  calc (n : ℂ) * ((ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + ↑n))) * z ^ n +
        a * ((ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + ↑n)) * z ^ n)
      = (((n : ℂ) + a) * (ascPochhammer ℂ n).eval a) /
          ((n ! : ℂ) * Complex.Gamma (b + ↑n)) * z ^ n := by ring
    _ = a * ((ascPochhammer ℂ n).eval (a + 1) /
          ((n ! : ℂ) * Complex.Gamma (b + ↑n)) * z ^ n) := by rw [hpoch]; ring

/-- Extension of `Complex.tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun` to `-1 < a.re` (including
$a = 0$, where $(\Gamma(0))^{-1} = 0$). -/
theorem tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun_of_neg_one_lt_re {a : ℂ} (ha : -1 < a.re)
    (b : ℂ) :
    Tendsto
      (fun x : ℝ ↦ Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - a) *
        Complex.regularizedHGFun {a} {b} (x : ℂ))
      atTop (𝓝 (Complex.Gamma a)⁻¹) := by
  have ha1 : 0 < (a + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (b - (a + 1)) * Complex.regularizedHGFun {a + 1} {b} (t : ℂ)
  let L₁ : ℂ := (Complex.Gamma (a + 1))⁻¹
  let ε : ℝ → ℂ := fun t ↦ g t - L₁
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, L₁] using (Complex.tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun ha1 b).sub_const L₁
  have hε_cont : ContinuousOn ε (Ici 1) :=
    ((((Complex.continuous_exp.comp (continuous_neg.comp
      Complex.continuous_ofReal)).continuousOn).mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
        Or.inl (by simpa using zero_lt_one.trans_le ht))).mul
      ((Complex.analyticOnNhd_regularizedHGFun_singleton (a + 1) b).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun _ _ ↦ mem_univ _)).sub continuousOn_const
  let s : ℂ := 2 * a - b
  have hGa_eq : a * L₁ = (Complex.Gamma a)⁻¹ := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [L₁, Complex.Gamma_zero]
    · dsimp only [L₁]; rw [Complex.Gamma_add_one a ha0, mul_inv, mul_inv_cancel_left₀ ha0]
  have hcomb := (((tendsto_cexp_neg_mul_cpow (b - 2 * a)).mul_const
      (Complex.regularizedHGFun {a} {b} 1)).add
    ((tendsto_cexp_neg_mul_cpow_neg_mul_integral_cexp_mul_cpow s).const_mul (a * L₁))).add
    ((tendsto_cexp_neg_mul_cpow_neg_mul_integral_cexp_mul_cpow_mul_o s hε_cont hε_lim).const_mul a)
  rw [zero_mul, mul_one, mul_zero, zero_add, add_zero, hGa_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
  let k : ℝ → ℂ := fun t ↦ a * (t : ℂ) ^ (a - 1) * Complex.regularizedHGFun {a + 1} {b} (t : ℂ)
  have hk_cont : ContinuousOn k (Icc 1 x) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
      Or.inl (by simpa using zero_lt_one.trans_le ht.1))).mul
      ((Complex.analyticOnNhd_regularizedHGFun_singleton (a + 1) b).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun _ _ ↦ mem_univ _)
  have hderiv_k : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt
      (fun u : ℝ ↦ (u : ℂ) ^ a * Complex.regularizedHGFun {a} {b} (u : ℂ)) (k t) t := fun t ht ↦ by
    have ht0 := zero_lt_one.trans_le (uIcc_of_le hx ▸ ht).1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hd_reg : HasDerivAt (fun u : ℝ ↦ Complex.regularizedHGFun {a} {b} (u : ℂ))
        (deriv (Complex.regularizedHGFun {a} {b}) (t : ℂ)) t := by
      simpa [Function.comp_def] using ((Complex.analyticOnNhd_regularizedHGFun_singleton a b (t : ℂ)
        (mem_univ _)).differentiableAt.hasDerivAt).comp t (hasDerivAt_ofReal_complex t)
    refine ((hasDerivAt_ofReal_cpow a ht0).mul hd_reg).congr_deriv ?_
    have hpow : (t : ℂ) ^ a = (t : ℂ) ^ (a - 1) * (t : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ htC, Complex.cpow_neg_one, mul_assoc,
        inv_mul_cancel₀ htC, mul_one]
    dsimp only [k]; rw [hpow]
    linear_combination (t : ℂ) ^ (a - 1) * mul_deriv_regularizedHGFun_singleton_add a b t
  have hftc : ∫ t in (1 : ℝ)..x, k t =
      (x : ℂ) ^ a * Complex.regularizedHGFun {a} {b} (x : ℂ) -
        Complex.regularizedHGFun {a} {b} 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k
      (hk_cont.intervalIntegrable_of_Icc hx)
  have hk_eq : ∀ t ∈ Icc (1 : ℝ) x,
      k t = a * L₁ * (Complex.exp (t : ℂ) * (t : ℂ) ^ s) +
        a * (Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t) := fun t ht ↦ by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne'
    have hexp : Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hpow : (t : ℂ) ^ s * (t : ℂ) ^ (b - (a + 1)) = (t : ℂ) ^ (a - 1) := by
      rw [← Complex.cpow_add _ _ htC]; congr 1; dsimp only [s]; ring
    have hg_id : Complex.exp (t : ℂ) * (t : ℂ) ^ s * g t =
        (t : ℂ) ^ (a - 1) * Complex.regularizedHGFun {a + 1} {b} (t : ℂ) := by
      dsimp only [g]
      calc Complex.exp (t : ℂ) * (t : ℂ) ^ s *
              (Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (b - (a + 1)) *
                Complex.regularizedHGFun {a + 1} {b} (t : ℂ))
          = (Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ))) *
              ((t : ℂ) ^ s * (t : ℂ) ^ (b - (a + 1))) *
              Complex.regularizedHGFun {a + 1} {b} (t : ℂ) := by ring
        _ = (t : ℂ) ^ (a - 1) * Complex.regularizedHGFun {a + 1} {b} (t : ℂ) := by
            rw [hexp, hpow, one_mul]
    have hgt : g t = L₁ + ε t := by dsimp only [ε]; ring
    dsimp only [k]; rw [mul_assoc a, ← hg_id, hgt]; ring
  have h1_c : ContinuousOn (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s) (Icc 1 x) :=
    continuousOn_cexp_mul_cpow s fun _ ht ↦ zero_lt_one.trans_le ht.1
  have h2_c : ContinuousOn (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t) (Icc 1 x) :=
    h1_c.mul (hε_cont.mono fun _ ht ↦ ht.1)
  have hint_split : ∫ t in (1 : ℝ)..x, k t =
      a * L₁ * (∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s) +
        a * (∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t) := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hx ▸ hk_eq),
      intervalIntegral.integral_add ((h1_c.const_mul (a * L₁)).intervalIntegrable_of_Icc hx)
        ((h2_c.const_mul a).intervalIntegrable_of_Icc hx),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hs_neg : -s = b - 2 * a := by dsimp only [s]; ring
  have hpow_ba : (x : ℂ) ^ (b - 2 * a) * (x : ℂ) ^ a = (x : ℂ) ^ (b - a) := by
    rw [← Complex.cpow_add _ _ hxC]; congr 1; ring
  rw [← hGa_eq, hs_neg]
  calc Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - 2 * a) * Complex.regularizedHGFun {a} {b} 1 +
          a * L₁ * (Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - 2 * a) *
            ∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s) +
          a * (Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - 2 * a) *
            ∫ t in (1 : ℝ)..x, Complex.exp (t : ℂ) * (t : ℂ) ^ s * ε t)
      = Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - 2 * a) *
          (Complex.regularizedHGFun {a} {b} 1 + ∫ t in (1 : ℝ)..x, k t) := by
          rw [hint_split]; ring
    _ = Complex.exp (-(x : ℂ)) * ((x : ℂ) ^ (b - 2 * a) * (x : ℂ) ^ a) *
          Complex.regularizedHGFun {a} {b} (x : ℂ) := by rw [hftc]; ring
    _ = Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (b - a) *
          Complex.regularizedHGFun {a} {b} (x : ℂ) := by rw [hpow_ba]

private lemma tendsto_whittakerM_ofReal_div_Gamma_asymptotic_of_neg_one_lt_re {κ μ : ℂ}
    (ha : -1 < (μ - κ + 1 / 2).re) (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ Complex.whittakerM κ μ (x : ℂ) /
        (Complex.Gamma (1 + 2 * μ) * Complex.exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ)))
      atTop (𝓝 (Complex.Gamma (μ - κ + 1 / 2))⁻¹) := by
  have hGb : Complex.Gamma (1 + 2 * μ) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hμ k (by linear_combination hk)
  refine (tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun_of_neg_one_lt_re ha (1 + 2 * μ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hden : Complex.Gamma (1 + 2 * μ) * Complex.exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGb (Complex.exp_ne_zero _))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hx0))
  have hexp_eq : Complex.exp (-(x : ℂ)) * Complex.exp ((x : ℂ) / 2) =
      Complex.exp (-(x : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
  have hpow_eq : (x : ℂ) ^ (1 + 2 * μ - (μ - κ + 1 / 2)) * (x : ℂ) ^ (-κ) =
      (x : ℂ) ^ (μ + 1 / 2) := by rw [← Complex.cpow_add _ _ hx0]; congr 1; ring
  rw [Complex.whittakerM_def, Complex.kummerM_eq_Gamma_mul_regularizedHGFun _ hμ, eq_div_iff hden]
  calc Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (1 + 2 * μ - (μ - κ + 1 / 2)) *
          Complex.regularizedHGFun {μ - κ + 1 / 2} {1 + 2 * μ} (x : ℂ) *
          (Complex.Gamma (1 + 2 * μ) * Complex.exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ))
      = Complex.Gamma (1 + 2 * μ) * (Complex.exp (-(x : ℂ)) * Complex.exp ((x : ℂ) / 2)) *
          ((x : ℂ) ^ (1 + 2 * μ - (μ - κ + 1 / 2)) * (x : ℂ) ^ (-κ)) *
          Complex.regularizedHGFun {μ - κ + 1 / 2} {1 + 2 * μ} (x : ℂ) := by ring
    _ = Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ (μ + 1 / 2) *
          (Complex.Gamma (1 + 2 * μ) *
            Complex.regularizedHGFun {μ - κ + 1 / 2} {1 + 2 * μ} (x : ℂ)) := by
          rw [hexp_eq, hpow_eq]; ring

/-- Extension of `Complex.tendsto_whittakerM_ofReal_div_asymptotic` to `-1 < (μ - κ + 1 / 2).re`
(away from the pole $\mu - \kappa + 1 / 2 = 0$). -/
theorem tendsto_whittakerM_ofReal_div_asymptotic_of_neg_one_lt_re {κ μ : ℂ}
    (ha : -1 < (μ - κ + 1 / 2).re) (ha0 : μ - κ + 1 / 2 ≠ 0)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ Complex.whittakerM κ μ (x : ℂ) /
        ((Complex.Gamma (1 + 2 * μ) / Complex.Gamma (μ - κ + 1 / 2)) *
          Complex.exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ)))
      atTop (𝓝 1) := by
  have ha1 : 0 < (μ - κ + 1 / 2 + 1).re := by
    have : (μ - κ + 1 / 2 + 1).re = (μ - κ + 1 / 2).re + 1 := by simp
    linarith
  have hGa1 : Complex.Gamma (μ - κ + 1 / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha1
  have hGa : Complex.Gamma (μ - κ + 1 / 2) ≠ 0 := by
    rw [Complex.Gamma_add_one _ ha0] at hGa1; exact right_ne_zero_of_mul hGa1
  have hlim := (tendsto_whittakerM_ofReal_div_Gamma_asymptotic_of_neg_one_lt_re ha hμ).mul_const
    (Complex.Gamma (μ - κ + 1 / 2))
  rw [inv_mul_cancel₀ hGa] at hlim
  refine hlim.congr fun x ↦ ?_
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-! ### 2. Unconditional parameter bound and Theorem 2(b) extinction asymptotics -/

private lemma cpow_half_re_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Complex.zero_cpow]
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [him]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩)

/-- For every `P : StemCellParams`, `-1 < (noncriticalACriticalBTheta2 P -
noncriticalACriticalBTheta1 P - 1 / 2).re` (in fact the real part is at least `-1 / 2`). -/
theorem neg_one_lt_theta2_sub_theta1_sub_half_re (P : StemCellParams) :
    -1 < (noncriticalACriticalBTheta2 P - noncriticalACriticalBTheta1 P - 1 / 2).re := by
  have hθ2 : 0 ≤ (noncriticalACriticalBTheta2 P).re := by
    rw [noncriticalACriticalBTheta2_def]
    simpa [div_eq_mul_inv] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (cpow_half_re_nonneg _)
  have hθ1 : 0 ≤ (-noncriticalACriticalBTheta1 P).re := by
    let r : ℝ := (4 * P.lamA / P.lamB) * (1 - P.alpha) * P.alpha / |1 - 2 * P.alpha|
    have hr : 0 ≤ r := by
      have := P.lamA_pos; have := P.lamB_pos; have := P.alpha_nonneg
      have : 0 ≤ 1 - P.alpha := sub_nonneg.mpr P.alpha_le_one; positivity
    have heq : -noncriticalACriticalBTheta1 P = (r : ℂ) := by
      rw [noncriticalACriticalBTheta1_def, bicriticalMu_def]; dsimp only [r]; push_cast; ring
    rw [heq, Complex.ofReal_re]; exact hr
  have hre : (noncriticalACriticalBTheta2 P - noncriticalACriticalBTheta1 P - 1 / 2).re =
      (noncriticalACriticalBTheta2 P).re + (-noncriticalACriticalBTheta1 P).re - 1 / 2 := by
    simp [sub_eq_add_neg]
  linarith

/-- Extinction probability $E(t) = F_A(0, 0, t)$ by time $t$ in the non-critical $A$-cell, critical
$B$-cell regime ($\alpha \ne 1 / 2$, $p = 1 / 2$, Theorem 2(b)). -/
@[nolint defsWithUnderscore]
def noncriticalACriticalBExtinctionProb (P : StemCellParams) (t : ℝ) : ℂ :=
  noncriticalACriticalBFA P 0 0 t

/-- Definitional unfolding of `noncriticalACriticalBExtinctionProb`. -/
theorem noncriticalACriticalBExtinctionProb_def (P : StemCellParams) (t : ℝ) :
    noncriticalACriticalBExtinctionProb P t = noncriticalACriticalBFA P 0 0 t := by rfl

private def whittakerX (P : StemCellParams) (t : ℝ) : ℝ :=
  |1 - 2 * P.alpha| * (4 * P.lamA / P.lamB) * (P.lamB * t / 4 + 1)

private lemma tendsto_whittakerX {P : StemCellParams} (hα : P.alpha ≠ 1 / 2) :
    Tendsto (whittakerX P) atTop atTop := by
  have habs : 0 < |1 - 2 * P.alpha| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hα (by linarith))
  have hB : P.lamB ≠ 0 := P.lamB_pos.ne'
  have hslope : 0 < |1 - 2 * P.alpha| * P.lamA := mul_pos habs P.lamA_pos
  exact ((tendsto_id.const_mul_atTop hslope).atTop_add
    (tendsto_const_nhds (x := |1 - 2 * P.alpha| * (4 * P.lamA / P.lamB)))).congr fun t ↦ by
      dsimp only [whittakerX, id_eq]; field_simp [hB]

private lemma theta_mul_bicriticalW_zero (P : StemCellParams) (t : ℝ) :
    noncriticalACriticalBTheta P * bicriticalW P 0 t = (whittakerX P t : ℂ) := by
  rw [noncriticalACriticalBTheta_def, bicriticalMu_def, bicriticalW_def]
  dsimp only [whittakerX]; push_cast; ring

private lemma theta2_pole_free (P : StemCellParams) (n : ℕ) :
    1 + 2 * noncriticalACriticalBTheta2 P + (n : ℂ) ≠ 0 := by
  let r : ℝ := 1 - 4 * (4 * P.lamA / P.lamB) * P.alpha + 4 * (4 * P.lamA / P.lamB) * P.alpha ^ 2
  have h2θ : 2 * noncriticalACriticalBTheta2 P = (r : ℂ) ^ (1 / 2 : ℂ) := by
    rw [noncriticalACriticalBTheta2_def, bicriticalMu_def]; dsimp only [r]; push_cast; ring
  rw [h2θ]
  have hsq : ((r : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := by
    rcases eq_or_ne (r : ℂ) 0 with hr0 | hr0
    · simp [hr0]
    · rw [sq, ← Complex.cpow_add _ _ hr0, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
        Complex.cpow_one]
  rcases le_or_gt 0 r with hr | hr
  · rw [show (r : ℂ) ^ (1 / 2 : ℂ) = (((r ^ (1 / 2 : ℝ) : ℝ)) : ℂ) by
      rw [Complex.ofReal_cpow hr]; push_cast; rfl]
    intro h0; have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Real.rpow_nonneg hr (1 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  · intro h0; have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.one_im, Complex.natCast_im, Complex.zero_im, zero_add,
      add_zero] at him
    have hre_s : (r : ℂ) ^ (1 / 2 : ℂ) = (((r : ℂ) ^ (1 / 2 : ℂ)).re : ℂ) := Complex.ext rfl him
    rw [hre_s, ← Complex.ofReal_pow] at hsq
    have hr_eq : ((r : ℂ) ^ (1 / 2 : ℂ)).re ^ 2 = r := Complex.ofReal_injective hsq
    nlinarith [sq_nonneg ((r : ℂ) ^ (1 / 2 : ℂ)).re]

private lemma tendsto_whittakerW_scaled {P : StemCellParams} (hα : P.alpha ≠ 1 / 2)
    {A₀ : ℂ} (hA₀ : A₀ ≠ 0) (k : ℕ) :
    let θ₁ := noncriticalACriticalBTheta1 P
    let θ₂ := noncriticalACriticalBTheta2 P
    Tendsto (fun t : ℝ ↦
        (whittakerX P t : ℂ) ^ k *
          (Complex.whittakerW (θ₁ + k) θ₂ (noncriticalACriticalBTheta P * bicriticalW P 0 t) /
            (A₀ * Complex.exp ((whittakerX P t : ℂ) / 2) * (whittakerX P t : ℂ) ^ (-θ₁))))
      atTop (𝓝 0) := by
  intro θ₁ θ₂
  have hx_top : Tendsto (whittakerX P) atTop atTop := tendsto_whittakerX hα
  have hWq := (Complex.tendsto_whittakerW_ofReal_div_asymptotic (θ₁ + k) θ₂).comp hx_top
  have hdec := ((tendsto_cexp_neg_mul_cpow (2 * θ₁ + 2 * k)).comp hx_top).const_mul A₀⁻¹
  rw [mul_zero] at hdec; have hlim := hWq.mul hdec; rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx_top.eventually_gt_atTop 0] with t hxt
  have hxC : (whittakerX P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
  have hexp_m : Complex.exp (-(whittakerX P t : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hp_p : (whittakerX P t : ℂ) ^ (θ₁ + k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)
  have hp_m : (whittakerX P t : ℂ) ^ (-θ₁) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)
  have hexp_id : Complex.exp (-(whittakerX P t : ℂ)) =
      Complex.exp (-(whittakerX P t : ℂ) / 2) ^ 2 := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have hpow_id : (whittakerX P t : ℂ) ^ (2 * θ₁ + 2 * k) =
      (whittakerX P t : ℂ) ^ k * (whittakerX P t : ℂ) ^ (θ₁ + k) *
        ((whittakerX P t : ℂ) ^ (-θ₁))⁻¹ := by
    rw [← Complex.cpow_natCast (whittakerX P t : ℂ) k,
      show 2 * θ₁ + 2 * (k : ℂ) = ((k : ℂ) + (θ₁ + (k : ℂ))) - -θ₁ by ring,
      Complex.cpow_sub _ _ hxC, Complex.cpow_add _ _ hxC, div_eq_mul_inv]
  dsimp only [Function.comp_def]
  rw [theta_mul_bicriticalW_zero, hexp_id, hpow_id]; field_simp [hxC, hexp_m, hp_p, hp_m, hA₀]
  rw [mul_assoc, ← Complex.exp_add]; simp

private lemma tendsto_whittakerRatio_mul_x {P : StemCellParams} (h : P.IsNoncriticalACriticalB) :
    let θ₁ := noncriticalACriticalBTheta1 P
    let θ₂ := noncriticalACriticalBTheta2 P
    let C₀ := noncriticalACriticalBConstC P 0 0
    Tendsto (fun t : ℝ ↦
        (whittakerX P t : ℂ) *
          (((1 / 2 + θ₁ + θ₂) * noncriticalACriticalBM1 P (bicriticalW P 0 t) -
              C₀ * noncriticalACriticalBW1 P (bicriticalW P 0 t)) /
            (noncriticalACriticalBM0 P (bicriticalW P 0 t) +
              C₀ * noncriticalACriticalBW0 P (bicriticalW P 0 t))))
      atTop (𝓝 ((1 / 2 + θ₁ + θ₂) * (θ₂ - θ₁ - 1 / 2))) := by
  intro θ₁ θ₂ C₀
  have hx_top : Tendsto (whittakerX P) atTop atTop := tendsto_whittakerX h.1
  have hθ2_pole : ∀ n : ℕ, 1 + 2 * θ₂ + (n : ℂ) ≠ 0 := theta2_pole_free P
  set a₁ : ℂ := θ₂ - (θ₁ + 1) + 1 / 2
  set a₀ : ℂ := θ₂ - θ₁ + 1 / 2
  have ha₀_eq : a₀ = a₁ + 1 := by dsimp only [a₀, a₁]; ring
  have ha1 : -1 < a₁.re := by
    rw [show a₁ = θ₂ - θ₁ - 1 / 2 by dsimp only [a₁]; ring]
    exact neg_one_lt_theta2_sub_theta1_sub_half_re P
  have ha0 : 0 < a₀.re := by rw [ha₀_eq]; simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ2 : Complex.Gamma (1 + 2 * θ₂) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hθ2_pole k (by linear_combination hk)
  have hΓa0 : Complex.Gamma a₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha0
  let A₀ : ℂ := Complex.Gamma (1 + 2 * θ₂) / Complex.Gamma a₀
  have hA₀ : A₀ ≠ 0 := div_ne_zero hΓ2 hΓa0
  have hM0_q : Tendsto (fun t : ℝ ↦
      noncriticalACriticalBM0 P (bicriticalW P 0 t) /
        (A₀ * Complex.exp ((whittakerX P t : ℂ) / 2) * (whittakerX P t : ℂ) ^ (-θ₁)))
      atTop (𝓝 1) := by
    refine ((Complex.tendsto_whittakerM_ofReal_div_asymptotic ha0 hθ2_pole).comp hx_top).congr
      fun t ↦ ?_
    rw [noncriticalACriticalBM0_def]; dsimp only [Function.comp_def, θ₁, θ₂, A₀, a₀]
    rw [theta_mul_bicriticalW_zero]
  have hM1_scaled : Tendsto (fun t : ℝ ↦
      (whittakerX P t : ℂ) *
        (noncriticalACriticalBM1 P (bicriticalW P 0 t) /
          (A₀ * Complex.exp ((whittakerX P t : ℂ) / 2) * (whittakerX P t : ℂ) ^ (-θ₁))))
      atTop (𝓝 (θ₂ - θ₁ - 1 / 2)) := by
    have hΓ_id : (Complex.Gamma a₁)⁻¹ * Complex.Gamma a₀ = θ₂ - θ₁ - 1 / 2 := by
      have ha1_eq : a₁ = θ₂ - θ₁ - 1 / 2 := by dsimp only [a₁]; ring
      rcases eq_or_ne a₁ 0 with h0 | hne
      · rw [h0] at ha1_eq; rw [h0, Complex.Gamma_zero, inv_zero, zero_mul, ← ha1_eq]
      · have hG : Complex.Gamma a₀ = a₁ * Complex.Gamma a₁ := by
          rw [ha₀_eq, Complex.Gamma_add_one a₁ hne]
        have hΓne : Complex.Gamma a₁ ≠ 0 := by rw [hG] at hΓa0; exact right_ne_zero_of_mul hΓa0
        calc (Complex.Gamma a₁)⁻¹ * Complex.Gamma a₀
            = a₁ * ((Complex.Gamma a₁)⁻¹ * Complex.Gamma a₁) := by rw [hG]; ring
          _ = θ₂ - θ₁ - 1 / 2 := by rw [inv_mul_cancel₀ hΓne, mul_one, ha1_eq]
    have hlim := ((tendsto_whittakerM_ofReal_div_Gamma_asymptotic_of_neg_one_lt_re ha1
      hθ2_pole).comp hx_top).mul_const (Complex.Gamma a₀)
    dsimp only [Function.comp_def, a₁] at hlim; rw [hΓ_id] at hlim
    refine hlim.congr' ?_
    filter_upwards [hx_top.eventually_gt_atTop 0] with t hxt
    have hxC : (whittakerX P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
    have hexp : Complex.exp ((whittakerX P t : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    have hpow : (whittakerX P t : ℂ) ^ (-(θ₁ + 1)) =
        (whittakerX P t : ℂ) ^ (-θ₁) * (whittakerX P t : ℂ)⁻¹ := by
      rw [show -(θ₁ + 1) = -θ₁ - 1 by ring, Complex.cpow_sub _ _ hxC, Complex.cpow_one,
        div_eq_mul_inv]
    have hp0 : (whittakerX P t : ℂ) ^ (-θ₁) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)
    rw [noncriticalACriticalBM1_def]; dsimp only [θ₁, θ₂, A₀, a₀]
    rw [theta_mul_bicriticalW_zero, hpow]; field_simp [hxC, hexp, hp0, hΓ2, hΓa0]; ring
  have hW0 := tendsto_whittakerW_scaled h.1 hA₀ 0
  have hW1 := tendsto_whittakerW_scaled h.1 hA₀ 1
  simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, add_zero, Nat.cast_one,
    ← noncriticalACriticalBW0_def, ← noncriticalACriticalBW1_def] at hW0 hW1
  have hquot := ((hM1_scaled.const_mul (1 / 2 + θ₁ + θ₂)).sub (hW1.const_mul C₀)).div
    (hM0_q.add (hW0.const_mul C₀)) (by norm_num : (1 : ℂ) + C₀ * 0 ≠ 0)
  rw [mul_zero, sub_zero, add_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hx_top.eventually_gt_atTop 0] with t hxt
  have hxC : (whittakerX P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
  have hp_m : (whittakerX P t : ℂ) ^ (-θ₁) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)
  have hscale : A₀ * Complex.exp ((whittakerX P t : ℂ) / 2) * (whittakerX P t : ℂ) ^ (-θ₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA₀ (Complex.exp_ne_zero _)) hp_m
  simp only [Pi.div_apply]; dsimp only [θ₁] at hscale hp_m ⊢; field_simp [hscale, hp_m]

private lemma tendsto_inv_bicriticalW_zero (P : StemCellParams) :
    Tendsto (fun t : ℝ ↦ (bicriticalW P 0 t)⁻¹) atTop (𝓝 0) := by
  have hw_lin : Tendsto (fun t : ℝ ↦ P.lamB / 4 * t + 1) atTop atTop :=
    ((tendsto_id.const_mul_atTop (by have := P.lamB_pos; positivity)).atTop_add tendsto_const_nhds)
  exact ((tendsto_inv_atTop_zero.comp hw_lin).ofReal).congr fun t ↦ by
    rw [bicriticalW_def]; dsimp only [Function.comp_def]; push_cast; ring

private lemma tendsto_div_bicriticalW_atTop (P : StemCellParams) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) / bicriticalW P 0 t) atTop (𝓝 (4 / (P.lamB : ℂ))) := by
  have hB : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
  have hpos : 0 < P.lamB / 4 := by have := P.lamB_pos; positivity
  have hbot : Tendsto (fun t : ℝ ↦ P.lamB / 4 * t + 1) atTop atTop :=
    (tendsto_id.const_mul_atTop hpos).atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun t : ℝ ↦ ((P.lamB / 4 * t + 1 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hbot).ofReal.congr fun t ↦ by simp
  have hlim : Tendsto (fun t : ℝ ↦
      4 / (P.lamB : ℂ) - (4 / (P.lamB : ℂ)) * ((P.lamB / 4 * t + 1 : ℝ) : ℂ)⁻¹)
      atTop (𝓝 (4 / (P.lamB : ℂ))) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (4 / (P.lamB : ℂ)))
  refine hlim.congr' ?_
  filter_upwards [tendsto_atTop.mp hbot 1] with t ht
  have ht_pos : 0 < P.lamB / 4 * t + 1 := by linarith
  have htC : ((P.lamB / 4 * t + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have h4t : (4 : ℂ) + (P.lamB : ℂ) * (t : ℂ) ≠ 0 := by
    intro h0; apply htC; push_cast; linear_combination (1 / 4 : ℂ) * h0
  have htC' : (P.lamB : ℂ) / 4 * (t : ℂ) + 1 ≠ 0 := by exact_mod_cast ht_pos.ne'
  rw [bicriticalW_def]; push_cast; simp only [sub_zero, div_one, mul_one]
  have h1 : (t : ℂ) / ((P.lamB : ℂ) * (t : ℂ) / 4 + 1) =
      4 * (t : ℂ) / (4 + (P.lamB : ℂ) * (t : ℂ)) := by field_simp [h4t]; ring
  have h2 : ((P.lamB : ℂ) / 4 * (t : ℂ) + 1)⁻¹ = 4 / (4 + (P.lamB : ℂ) * (t : ℂ)) := by
    rw [← one_div, div_eq_div_iff htC' h4t]; ring
  rw [h1, h2]; field_simp [hB, h4t]; ring

private lemma bicriticalMu_ne_zero (P : StemCellParams) : bicriticalMu P ≠ 0 := by
  rw [bicriticalMu_def]
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr P.lamA_pos.ne'))
    (Complex.ofReal_ne_zero.mpr P.lamB_pos.ne')

private lemma theorem2b_limit_of_const_slope {P : StemCellParams}
    (h : P.IsNoncriticalACriticalB) (hα_one : P.alpha ≠ 1) (L cSlope : ℂ)
    (hconst_id : (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
      ((noncriticalACriticalBTheta P -
        bicriticalMu P * (1 - 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)))) / 2) = L)
    (hslope_id : (-1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)) *
      (-noncriticalACriticalBTheta1 P -
        bicriticalMu P * (P.alpha : ℂ) * (1 - (P.alpha : ℂ))) = cSlope) :
    Tendsto (noncriticalACriticalBExtinctionProb P) atTop (𝓝 L) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) * (L - noncriticalACriticalBExtinctionProb P t))
        atTop (𝓝 (-cSlope * (4 / (P.lamB : ℂ)))) := by
  let θ₁ := noncriticalACriticalBTheta1 P; let θ₂ := noncriticalACriticalBTheta2 P
  let C₀ := noncriticalACriticalBConstC P 0 0
  let R := fun t : ℝ ↦
    ((1 / 2 + θ₁ + θ₂) * noncriticalACriticalBM1 P (bicriticalW P 0 t) -
        C₀ * noncriticalACriticalBW1 P (bicriticalW P 0 t)) /
      (noncriticalACriticalBM0 P (bicriticalW P 0 t) +
        C₀ * noncriticalACriticalBW0 P (bicriticalW P 0 t))
  have hx_top : Tendsto (whittakerX P) atTop atTop := tendsto_whittakerX h.1
  have hmain := tendsto_whittakerRatio_mul_x h
  have hx_inv : Tendsto (fun t : ℝ ↦ (whittakerX P t : ℂ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_inv_atTop_zero.comp hx_top).ofReal).congr fun t ↦ by simp
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    have hlim := hx_inv.mul hmain; rw [zero_mul] at hlim; refine hlim.congr' ?_
    filter_upwards [hx_top.eventually_gt_atTop 0] with t hxt
    have hxC : (whittakerX P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
    dsimp only [R]; field_simp [hxC]; ring
  have herr1 : Tendsto (fun t : ℝ ↦ (1 / bicriticalW P 0 t) * R t) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_bicriticalW_zero P).mul hR_lim
  have herr2 : Tendsto (fun t : ℝ ↦ (t : ℂ) * ((1 / bicriticalW P 0 t) * R t)) atTop (𝓝 0) := by
    have hlim := ((tendsto_div_bicriticalW_atTop P).mul hx_inv).mul hmain
    rw [mul_zero, zero_mul] at hlim; refine hlim.congr' ?_
    filter_upwards [hx_top.eventually_gt_atTop 0] with t hxt
    have hxC : (whittakerX P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
    dsimp only [R]; field_simp [hxC]; ring
  let cPre : ℂ := -1 / (bicriticalMu P * (1 - (P.alpha : ℂ)) ^ 2)
  have hdecomp : ∀ᶠ t : ℝ in atTop,
      noncriticalACriticalBExtinctionProb P t =
        L + cSlope * (bicriticalW P 0 t)⁻¹ + cPre * ((1 / bicriticalW P 0 t) * R t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1α : 1 - (P.alpha : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h0 ↦ hα_one (Complex.ofReal_injective h0.symm)
    have hμ : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
    have hw : bicriticalW P 0 t ≠ 0 := by
      have hw_pos : 0 < P.lamB * t / 4 + 1 := by have := P.lamB_pos; positivity
      rw [bicriticalW_def]; simpa using Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hraw : noncriticalACriticalBExtinctionProb P t =
        cPre * ((noncriticalACriticalBTheta P -
            bicriticalMu P * (1 - 2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)))) / 2 +
          (-θ₁ - bicriticalMu P * (P.alpha : ℂ) * (1 - (P.alpha : ℂ))) / bicriticalW P 0 t +
          (1 / bicriticalW P 0 t) * R t) := by
      rw [noncriticalACriticalBExtinctionProb_def, noncriticalACriticalBFA_def,
        noncriticalACriticalBFAOfConst_def]
      dsimp only [cPre, R, θ₁, θ₂, C₀]
      generalize bicriticalW P 0 t = w at hw ⊢; generalize bicriticalMu P = μ at hμ ⊢
      generalize noncriticalACriticalBTheta P = θ at *; generalize (P.alpha : ℂ) = α at h1α ⊢
      field_simp [hw, hμ, h1α]; ring
    rw [hraw, mul_add, mul_add, hconst_id, div_eq_mul_inv (-θ₁ - _), ← mul_assoc, hslope_id]
  have hE : Tendsto (noncriticalACriticalBExtinctionProb P) atTop (𝓝 L) := by
    have hlim := ((tendsto_const_nhds (x := L)).add
      ((tendsto_inv_bicriticalW_zero P).const_mul cSlope)).add (herr1.const_mul cPre)
    rw [mul_zero, mul_zero, add_zero, add_zero] at hlim
    exact hlim.congr' (hdecomp.mono fun _ ht ↦ ht.symm)
  have hR : Tendsto (fun t : ℝ ↦ (t : ℂ) * (L - noncriticalACriticalBExtinctionProb P t))
      atTop (𝓝 (-cSlope * (4 / (P.lamB : ℂ)))) := by
    have hlim := ((tendsto_div_bicriticalW_atTop P).const_mul (-cSlope)).sub (herr2.const_mul cPre)
    rw [mul_zero, sub_zero] at hlim
    refine hlim.congr' (hdecomp.mono fun t ht ↦ ?_)
    dsimp only; rw [ht]; dsimp only [cPre]; ring
  exact ⟨hE, hR⟩

/-- **Theorem 2(b) (Supercritical $A$-cells, critical $B$-cells)**: When $\alpha < 1 / 2$ and
$p = 1 / 2$, the extinction probability $E(t) = F_A(0, 0, t)$ converges to
$\alpha^2 / (1 - \alpha)^2$ at rate $O(1 / t)$ with exact $1 / t$ coefficient
$8\alpha^2 / ((1 - \alpha)(1 - 2\alpha)\lambda_B)$. -/
theorem theorem2b_supercriticalA_asymptotics {P : StemCellParams} (h : P.IsNoncriticalACriticalB)
    (hα_lt : P.alpha < 1 / 2) :
    Tendsto (noncriticalACriticalBExtinctionProb P) atTop
        (𝓝 (((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ)) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) *
          ((((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ) -
            noncriticalACriticalBExtinctionProb P t))
        atTop
        (𝓝 (((8 * P.alpha ^ 2 / ((1 - P.alpha) * (1 - 2 * P.alpha) * P.lamB) : ℝ) : ℂ))) := by
  have habs : |1 - 2 * P.alpha| = 1 - 2 * P.alpha := abs_of_pos (by linarith)
  have hB : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - P.alpha ≠ 0)
  have h12α : 1 - 2 * (P.alpha : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - 2 * P.alpha ≠ 0)
  have hμ : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  set cSlope : ℂ := -((2 * (P.alpha : ℂ) ^ 2) / ((1 - (P.alpha : ℂ)) * (1 - 2 * (P.alpha : ℂ))))
    with hcSlope
  have hres := theorem2b_limit_of_const_slope h (by linarith)
    (((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ) cSlope
    (by rw [noncriticalACriticalBTheta_def, habs]; push_cast; field_simp [hμ, h1α]; ring)
    (by
      have h12α' : (1 : ℂ) - (P.alpha : ℂ) * 2 ≠ 0 := fun h0 ↦ h12α (by linear_combination h0)
      rw [noncriticalACriticalBTheta1_def, habs, hcSlope]; push_cast
      field_simp [hμ, h1α, h12α, h12α']; ring)
  have htarget : -cSlope * (4 / (P.lamB : ℂ)) =
      (((8 * P.alpha ^ 2 / ((1 - P.alpha) * (1 - 2 * P.alpha) * P.lamB) : ℝ) : ℂ)) := by
    rw [hcSlope]; push_cast; field_simp [h1α, h12α, hB]; ring
  rw [htarget] at hres; exact hres

/-- **Theorem 2(b) (Subcritical $A$-cells, critical $B$-cells)**: When $1 / 2 < \alpha < 1$ and
$p = 1 / 2$, the extinction probability $E(t) = F_A(0, 0, t)$ converges to $1$ at rate $O(1 / t)$
with exact $1 / t$ coefficient $8\alpha / ((2\alpha - 1)\lambda_B)$. -/
theorem theorem2b_subcriticalA_asymptotics {P : StemCellParams} (h : P.IsNoncriticalACriticalB)
    (hα_gt : 1 / 2 < P.alpha) (hα_one : P.alpha ≠ 1) :
    Tendsto (noncriticalACriticalBExtinctionProb P) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - noncriticalACriticalBExtinctionProb P t)) atTop
        (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ))) := by
  have habs : |1 - 2 * P.alpha| = 2 * P.alpha - 1 := by rw [abs_of_neg (by linarith)]; ring
  have hB : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα_one.symm
  have h2α1 : 2 * (P.alpha : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : 2 * P.alpha - 1 ≠ 0)
  have hμ : bicriticalMu P ≠ 0 := bicriticalMu_ne_zero P
  set cSlope : ℂ := -((2 * (P.alpha : ℂ)) / (2 * (P.alpha : ℂ) - 1)) with hcSlope
  have hres := theorem2b_limit_of_const_slope h hα_one 1 cSlope
    (by rw [noncriticalACriticalBTheta_def, habs]; push_cast; field_simp [hμ, h1α]; ring)
    (by
      have h2α1' : (P.alpha : ℂ) * 2 - 1 ≠ 0 := fun h0 ↦ h2α1 (by linear_combination h0)
      rw [noncriticalACriticalBTheta1_def, habs, hcSlope]; push_cast
      field_simp [hμ, h1α, h2α1, h2α1']; ring)
  have htarget : -cSlope * (4 / (P.lamB : ℂ)) =
      (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ)) := by
    rw [hcSlope]; push_cast; field_simp [h2α1, hB]; ring
  rw [htarget] at hres; exact hres

/-- **Theorem 2(b) (`arXiv:2204.11941`)**: Unified asymptotic extinction probability and $O(1 / t)$
convergence rate in the non-critical $A$-cell, critical $B$-cell regime ($\alpha \ne 1 / 2$,
$\alpha \ne 1$, $p = 1 / 2$). -/
theorem theorem2b_noncriticalA_criticalB_asymptotics {P : StemCellParams}
    (h : P.IsNoncriticalACriticalB) (hα_one : P.alpha ≠ 1) :
    (P.alpha < 1 / 2 ∧
        Tendsto (noncriticalACriticalBExtinctionProb P) atTop
          (𝓝 (((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ)) ∧
        Tendsto (fun t : ℝ ↦ (t : ℂ) *
            ((((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ) -
              noncriticalACriticalBExtinctionProb P t))
          atTop
          (𝓝 (((8 * P.alpha ^ 2 / ((1 - P.alpha) * (1 - 2 * P.alpha) * P.lamB) : ℝ) : ℂ)))) ∨
      (1 / 2 < P.alpha ∧
        Tendsto (noncriticalACriticalBExtinctionProb P) atTop (𝓝 1) ∧
        Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - noncriticalACriticalBExtinctionProb P t)) atTop
          (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ)))) := by
  rcases lt_or_gt_of_ne h.1 with hα_lt | hα_gt
  · obtain ⟨h1, h2⟩ := theorem2b_supercriticalA_asymptotics h hα_lt
    exact Or.inl ⟨hα_lt, h1, h2⟩
  · obtain ⟨h1, h2⟩ := theorem2b_subcriticalA_asymptotics h hα_gt hα_one
    exact Or.inr ⟨hα_gt, h1, h2⟩

/-- **Theorem 2(b) via backward Kolmogorov ODE uniqueness**: Any solution `(FA, FB)` to
`SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB` in the non-critical $A$, critical $B$ regime
($\alpha \ne 1 / 2$, $\alpha \ne 1$, $p = 1 / 2$) satisfies the exact large-time extinction
asymptotics of Theorem 2(b). -/
theorem theorem2b_noncriticalA_criticalB_backward_asymptotics {P : StemCellParams}
    (h : P.IsNoncriticalACriticalB) (hα_one : P.alpha ≠ 1)
    {FA FB : ℝ → ℂ} (hSys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB)
    (hC_den : noncriticalACriticalBKappa P 0 0 * noncriticalACriticalBW0 P 1 +
      noncriticalACriticalBW1 P 1 ≠ 0)
    (hS_nz : ∀ t ∈ Ici (0 : ℝ),
      noncriticalACriticalBM0 P (bicriticalW P 0 t) +
        noncriticalACriticalBConstC P 0 0 * noncriticalACriticalBW0 P (bicriticalW P 0 t) ≠ 0) :
    (P.alpha < 1 / 2 ∧
        Tendsto FA atTop (𝓝 (((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ)) ∧
        Tendsto (fun t : ℝ ↦ (t : ℂ) *
            ((((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ) - FA t))
          atTop
          (𝓝 (((8 * P.alpha ^ 2 / ((1 - P.alpha) * (1 - 2 * P.alpha) * P.lamB) : ℝ) : ℂ)))) ∨
      (1 / 2 < P.alpha ∧
        Tendsto FA atTop (𝓝 1) ∧
        Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - FA t)) atTop
          (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ)))) := by
  have hw0 : bicriticalW P 0 0 = 1 := by simp [bicriticalW_def]
  have hS_re : ∀ t ∈ Ici (0 : ℝ), 0 < (bicriticalW P 0 t).re := fun t ht ↦ by
    have hpos : 0 < P.lamB * t / 4 + 1 := by
      have := P.lamB_pos; have : 0 ≤ t := ht; positivity
    rw [show bicriticalW P 0 t = ((P.lamB * t / 4 + 1 : ℝ) : ℂ) by
      rw [bicriticalW_def]; push_cast; ring, Complex.ofReal_re]
    exact hpos
  have h1b := theorem1b_noncriticalA_criticalB_pgf h hα_one 0 0 (Ici 0) (by norm_num)
    (by simpa [hw0] using hC_den) (by simpa [hw0] using hS_nz 0 self_mem_Ici) hS_re hS_nz
  have hev : FA =ᶠ[atTop] noncriticalACriticalBExtinctionProb P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (satisfiesBackwardSystem_unique_of_Ici hSys h1b ht).1
  rcases theorem2b_noncriticalA_criticalB_asymptotics h hα_one with
    ⟨hα_lt, hE, hR⟩ | ⟨hα_gt, hE, hR⟩
  · refine Or.inl ⟨hα_lt, hE.congr' hev.symm, hR.congr' ?_⟩
    filter_upwards [hev] with t ht; rw [ht]
  · refine Or.inr ⟨hα_gt, hE.congr' hev.symm, hR.congr' ?_⟩
    filter_upwards [hev] with t ht; rw [ht]

end Papers.arxiv_2204_11941

end
