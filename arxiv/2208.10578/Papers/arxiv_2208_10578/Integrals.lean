module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic Integrals and Asymptotic Variance Constants for `arXiv:2208.10578`

This module formalizes the exact improper integrals (`η`, `ξ`, `ψ`), uniform Riemann-sum
convergence for unimodal integrable functions, and the closed-form limiting variance constants and
`τ → 0⁺` limits (Remarks 2–5) from Seth Pettie and Dingyu Wang,
*Simpler and Better Cardinality Estimators for HyperLogLog and PCSA* (`arXiv:2208.10578`).

## Main definitions

- `Papers.arxiv_2208_10578.eta`: the integral `∫ x in Ioi 0, exp (-(a * x ^ b))`.
- `Papers.arxiv_2208_10578.xi`: the iterated integral
  `∫ x in Ioi 0, ∫ r in 0..1, exp (-(q ^ r * x ^ b * c))`.
- `Papers.arxiv_2208_10578.psi`: the bilateral integral
  `∫ x, exp (-(q ^ (-x) * λ)) * q ^ (-(τ * x))`.
- `Papers.arxiv_2208_10578.logLogBiasConst`, `Papers.arxiv_2208_10578.logLogLimVar`,
  `Papers.arxiv_2208_10578.pcsaLimVar`: exact normalization and variance formulas.

## Main results

- `eta_eq`, `xi_eq`, `psi_eq`: closed-form evaluations in terms of `Real.Gamma`.
- `summable_and_abs_riemannSum_sub_integral_le_of_unimodal`: uniform `O(1/m)` Riemann-sum bound
  for unimodal integrable functions on `ℝ`, independent of the grid shift `θ`.
- `logLogLimVar_one`, `logLogBiasConst_one`, `tendsto_powerMean_zero`,
  `tendsto_logLogLimVar_zero`, `pcsaLimVar_one`, `tendsto_pcsaLimVar_zero`: Remarks 2–5.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2208_10578

/-! ### Helper integrals `η`, `ξ`, and `ψ` -/

/-- The integral `η(a, b) = ∫₀^∞ exp(-a x^b) dx` appearing in Proposition 1
(`main.tex:848`). -/
@[expose] noncomputable def eta (a b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-(a * x ^ b))

/-- The iterated integral `ξ(q, b, c) = ∫₀^∞ ∫₀¹ exp(-q^r x^b c) dr dx` appearing in
Proposition 1 (`main.tex:852`). -/
@[expose] noncomputable def xi (q b c : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ∫ r in (0 : ℝ)..1, Real.exp (-(q ^ r * x ^ b * c))

/-- The bilateral integral `ψ(λ, q, τ) = ∫_{-∞}^∞ exp(-q^{-x} λ) q^{-τ x} dx` appearing in
Proposition 2 (`main.tex:975`). -/
@[expose] noncomputable def psi (lam q τ : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))

/-- Integrability of `x ↦ exp(-(a * x ^ b))` on `(0, ∞)` for `a > 0`, `b > 0`. -/
theorem integrableOn_exp_neg_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x ^ b))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := b) (s := 0) (b := a)
    (by norm_num) hb ha
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_zero, neg_mul]

/-- Closed-form evaluation `η(a, b) = a ^ (-b⁻¹) * b⁻¹ * Γ(b⁻¹)` (`main.tex:848`). -/
theorem eta_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    eta a b = a ^ (-b⁻¹) * b⁻¹ * Real.Gamma b⁻¹ := by
  unfold eta
  let g : ℝ → ℝ := fun y ↦ b⁻¹ * y ^ (b⁻¹ - 1) * Real.exp (-(a * y))
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := g) hb
  have hcongr :
      ∫ x in Ioi (0 : ℝ), (b * x ^ (b - 1)) • g (x ^ b) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(a * x ^ b)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul, g]
    have hpow : (x ^ b) ^ (b⁻¹ - 1) = x ^ (1 - b) := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      field_simp [hb.ne']
    rw [hpow]
    have hmul : x ^ (b - 1) * x ^ (1 - b) = 1 := by
      rw [← Real.rpow_add hx0]
      ring_nf
      exact Real.rpow_zero x
    calc
      b * x ^ (b - 1) * (b⁻¹ * x ^ (1 - b) * Real.exp (-(a * x ^ b)))
          = (b * b⁻¹) * (x ^ (b - 1) * x ^ (1 - b)) * Real.exp (-(a * x ^ b)) := by ring
      _ = Real.exp (-(a * x ^ b)) := by rw [mul_inv_cancel₀ hb.ne', hmul]; ring
  rw [← hcongr, hsub]
  simp only [g, mul_assoc]
  rw [MeasureTheory.integral_const_mul]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b⁻¹) (r := a) (inv_pos.mpr hb) ha
  rw [hgam, one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  ring

/-- Integrability of `x ↦ ∫ r in 0..1, exp (-(q^r * x^b * c))` on `(0, ∞)`. -/
theorem integrableOn_xi_integrand {q b c : ℝ} (hq : 0 < q) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ ∫ r in (0 : ℝ)..1, Real.exp (-(q ^ r * x ^ b * c))) (Ioi 0) := by
  let a0 : ℝ := min 1 q * c
  have ha0 : 0 < a0 := mul_pos (lt_min one_pos hq) hc
  refine (integrableOn_exp_neg_mul_rpow ha0 hb).mono' ?_ ?_
  · have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-(q ^ p.2 * p.1 ^ b * c))) := by
      fun_prop
    have hstr : StronglyMeasurable
        (fun x : ℝ ↦ ∫ r in Ioc (0 : ℝ) 1, Real.exp (-(q ^ r * x ^ b * c))) :=
      hmeas.stronglyMeasurable.integral_prod_right'
    have heq : (fun x : ℝ ↦ ∫ r in (0 : ℝ)..1, Real.exp (-(q ^ r * x ^ b * c))) =
        (fun x : ℝ ↦ ∫ r in Ioc (0 : ℝ) 1, Real.exp (-(q ^ r * x ^ b * c))) := by
      ext x
      exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hstr.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_of_nonneg]
    · calc
        ∫ r in (0 : ℝ)..1, Real.exp (-(q ^ r * x ^ b * c))
            ≤ ∫ _r in (0 : ℝ)..1, Real.exp (-(a0 * x ^ b)) := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_
                intervalIntegrable_const fun r hr ↦ ?_
              · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
              · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
                have hqr : min 1 q ≤ q ^ r := by
                  rcases le_or_gt 1 q with h1 | h1
                  · calc min 1 q = 1 := min_eq_left h1
                      _ = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
                      _ ≤ q ^ r := Real.rpow_le_rpow_of_exponent_le h1 hr.1
                  · calc min 1 q = q := min_eq_right h1.le
                      _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
                      _ ≤ q ^ r := Real.rpow_le_rpow_of_exponent_ge hq h1.le hr.2
                have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx0.le b
                nlinarith [mul_le_mul_of_nonneg_right hqr hc.le,
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqr hc.le) hxb]
        _ = Real.exp (-(a0 * x ^ b)) := by simp
    · exact intervalIntegral.integral_nonneg zero_le_one fun r _ ↦ (Real.exp_pos _).le

/-- Closed-form evaluation `ξ(q, b, c) = c ^ (-b⁻¹) * Γ(b⁻¹) * (1 - q ^ (-b⁻¹)) / log q`
(`main.tex:852-853`). -/
theorem xi_eq {q b c : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hb : 0 < b) (hc : 0 < c) :
    xi q b c = c ^ (-b⁻¹) * Real.Gamma b⁻¹ * ((1 - q ^ (-b⁻¹)) / Real.log q) := by
  unfold xi
  let μx : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μr : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hconv : ∫ x in Ioi (0 : ℝ), ∫ r in (0 : ℝ)..1, Real.exp (-(q ^ r * x ^ b * c)) =
      ∫ x, (∫ r, Real.exp (-(q ^ r * x ^ b * c)) ∂μr) ∂μx := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    exact intervalIntegral.integral_of_le zero_le_one
  rw [hconv]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(q ^ p.2 * p.1 ^ b * c))) (μx.prod μr) := by
    let a0 : ℝ := min 1 q * c
    have ha0 : 0 < a0 := mul_pos (lt_min one_pos hq) hc
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(a0 * p.1 ^ b))) (μx.prod μr) := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(a0 * x ^ b))) μx :=
        integrableOn_exp_neg_mul_rpow ha0 hb
      have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μr := integrable_const 1
      simpa using h1.mul_prod h2
    refine hdom.mono' (by fun_prop) ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μx.prod μr), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ⟨hx, hr⟩
    filter_upwards [hmem] with p ⟨hx, hr⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hqr : min 1 q ≤ q ^ p.2 := by
      rcases le_or_gt 1 q with h1 | h1
      · calc min 1 q = 1 := min_eq_left h1
          _ = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
          _ ≤ q ^ p.2 := Real.rpow_le_rpow_of_exponent_le h1 hr.1.le
      · calc min 1 q = q := min_eq_right h1.le
          _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
          _ ≤ q ^ p.2 := Real.rpow_le_rpow_of_exponent_ge hq h1.le hr.2
    have hxb : 0 ≤ p.1 ^ b := Real.rpow_nonneg hx.le b
    have h1 := mul_le_mul_of_nonneg_right hqr hc.le
    have h2 := mul_le_mul_of_nonneg_right h1 hxb
    linarith
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ r : ℝ, ∫ x, Real.exp (-(q ^ r * x ^ b * c)) ∂μx =
      c ^ (-b⁻¹) * b⁻¹ * Real.Gamma b⁻¹ * Real.exp (-(b⁻¹ * Real.log q) * r) := by
    intro r
    have hcr : 0 < c * q ^ r := mul_pos hc (Real.rpow_pos_of_pos hq r)
    have heq : (fun x : ℝ ↦ Real.exp (-(q ^ r * x ^ b * c))) =
        (fun x : ℝ ↦ Real.exp (-(c * q ^ r * x ^ b))) := by
      ext x; ring_nf
    rw [heq]
    have heta := eta_eq hcr hb
    unfold eta at heta
    rw [heta, Real.mul_rpow hc.le (Real.rpow_pos_of_pos hq r).le]
    have hqrpow : (q ^ r) ^ (-b⁻¹) = Real.exp (-(b⁻¹ * Real.log q) * r) := by
      rw [← Real.rpow_mul hq.le, Real.rpow_def_of_pos hq]
      congr 1; ring
    rw [hqrpow]
    ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have hback : ∫ r, Real.exp (-(b⁻¹ * Real.log q) * r) ∂μr =
      ∫ r in (0 : ℝ)..1, Real.exp (-(b⁻¹ * Real.log q) * r) :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  rw [hback]
  have hlogq : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  have hcoeff : -(b⁻¹ * Real.log q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb.ne') hlogq)
  rw [TauCeti.integral_exp_mul hcoeff]
  have hexp1 : Real.exp (-(b⁻¹ * Real.log q) * 1) = q ^ (-b⁻¹) := by
    rw [Real.rpow_def_of_pos hq]; congr 1; ring
  rw [hexp1, mul_zero, Real.exp_zero]
  field_simp [hb.ne', hlogq]
  ring

/-- Integrability of `x ↦ exp(-(q^(-x) * λ)) * q^(-(τ * x))` on `ℝ` for `λ > 0`, `q > 1`,
`τ > 0`. -/
theorem integrable_psi_integrand {lam q τ : ℝ} (hlam : 0 < lam) (hq : 1 < q) (hτ : 0 < τ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))
  have hf_cont : Continuous f := by
    have h1 : Continuous fun x : ℝ ↦ q ^ (-x) := continuous_const.rpow continuous_neg
      (fun _ ↦ Or.inl hq0.ne')
    have h2 : Continuous fun x : ℝ ↦ q ^ (-(τ * x)) := continuous_const.rpow
      (continuous_const.mul continuous_id).neg (fun _ ↦ Or.inl hq0.ne')
    exact (Real.continuous_exp.comp (h1.mul continuous_const).neg).mul h2
  have hpos : IntegrableOn f (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(τ * Real.log q) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hτ hlogq)) 0
    refine hdom.mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hf_nn : 0 ≤ f x := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hq0 _).le
    rw [Real.norm_of_nonneg hf_nn]
    have h1 : Real.exp (-(q ^ (-x) * lam)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le hlam.le))
    have h2 : q ^ (-(τ * x)) = Real.exp (-(τ * Real.log q) * x) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    simpa [f, h2] using mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hq0 (-(τ * x))).le
  have hneg : IntegrableOn f (Iic 0) := by
    let k : ℕ := Nat.ceil (τ + 1)
    have hk : τ + 1 ≤ k := Nat.le_ceil (τ + 1)
    let C : ℝ := (k.factorial : ℝ) / lam ^ k
    have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (Real.log q * x)) (Iic 0) :=
      (integrableOn_exp_mul_Iic hlogq 0).const_mul C
    refine hdom.mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hxle : x ≤ 0 := hx
    have hf_nn : 0 ≤ f x := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hq0 _).le
    rw [Real.norm_of_nonneg hf_nn]
    set u : ℝ := q ^ (-x)
    have hu1 : 1 ≤ u := by
      calc (1 : ℝ) = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
        _ ≤ q ^ (-x) := Real.rpow_le_rpow_of_exponent_le hq.le (neg_nonneg.mpr hxle)
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    have hpow_le : (lam * u) ^ k / (k.factorial : ℝ) ≤ Real.exp (lam * u) :=
      Real.pow_div_factorial_le_exp (lam * u) (mul_nonneg hlam.le hu0.le) k
    have hexp_le : Real.exp (-(u * lam)) ≤ C * u ^ (-(k : ℝ)) := by
      rw [mul_comm u lam, Real.exp_neg, Real.rpow_neg hu0.le, Real.rpow_natCast]
      have hpos_lhs : 0 < (lam * u) ^ k / (k.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs hpow_le
      calc
        (Real.exp (lam * u))⁻¹ ≤ ((lam * u) ^ k / (k.factorial : ℝ))⁻¹ := hinv
        _ = C * (u ^ k)⁻¹ := by
          simp only [C, mul_pow]
          field_simp [hlam.ne', hu0.ne']
    have hqu : q ^ (-(τ * x)) = u ^ τ := by
      simp only [u]; rw [← Real.rpow_mul hq0.le]; congr 1; ring
    have hu_exp : u ^ (τ - k) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hu_inv : u ^ (-1 : ℝ) = Real.exp (Real.log q * x) := by
      rw [Real.rpow_neg_one]
      simp only [u]
      rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]
      congr 1; ring
    calc
      f x = Real.exp (-(u * lam)) * u ^ τ := by simp only [f, u, hqu]
      _ ≤ (C * u ^ (-(k : ℝ))) * u ^ τ := mul_le_mul_of_nonneg_right hexp_le
          (Real.rpow_pos_of_pos hu0 τ).le
      _ = C * u ^ (τ - k) := by
          rw [mul_assoc, ← Real.rpow_add hu0]
          congr 2; ring
      _ ≤ C * Real.exp (Real.log q * x) := by
          rw [← hu_inv]
          exact mul_le_mul_of_nonneg_left hu_exp (by positivity)
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

/-- Closed-form evaluation `ψ(λ, q, τ) = (log q)⁻¹ * λ ^ (-τ) * Γ(τ)` (`main.tex:975`). -/
theorem psi_eq {lam q τ : ℝ} (hlam : 0 < lam) (hq : 1 < q) (hτ : 0 < τ) :
    psi lam q τ = (Real.log q)⁻¹ * lam ^ (-τ) * Real.Gamma τ := by
  unfold psi
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(lam * y)) * y ^ (τ - 1)
  have hrewrite :
      (fun x : ℝ ↦ Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))) =
        fun x : ℝ ↦ Real.exp ((-Real.log q) * x) * g (Real.exp ((-Real.log q) * x)) := by
    ext x
    simp only [g]
    have h1 : Real.exp ((-Real.log q) * x) = q ^ (-x) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    have h2 : q ^ (-x) * (q ^ (-x)) ^ (τ - 1) = q ^ (-(τ * x)) := by
      have hpos : 0 < q ^ (-x) := Real.rpow_pos_of_pos hq0 (-x)
      calc
        q ^ (-x) * (q ^ (-x)) ^ (τ - 1)
            = (q ^ (-x)) ^ (1 : ℝ) * (q ^ (-x)) ^ (τ - 1) := by rw [Real.rpow_one]
        _ = (q ^ (-x)) ^ (1 + (τ - 1)) := (Real.rpow_add hpos 1 (τ - 1)).symm
        _ = (q ^ (-x)) ^ τ := by ring_nf
        _ = q ^ (-(τ * x)) := by rw [← Real.rpow_mul hq0.le]; congr 1; ring
    rw [h1]
    calc
      Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))
          = Real.exp (-(lam * q ^ (-x))) * (q ^ (-x) * (q ^ (-x)) ^ (τ - 1)) := by
            rw [mul_comm (q ^ (-x)) lam, h2]
      _ = q ^ (-x) * (Real.exp (-(lam * q ^ (-x))) * (q ^ (-x)) ^ (τ - 1)) := by ring
  rw [hrewrite, Measure.integral_comp_mul_left (fun u ↦ Real.exp u * g (Real.exp u)) (-Real.log q)]
  rw [abs_inv, abs_neg, abs_of_pos hlogq, smul_eq_mul]
  have hexp := MeasureTheory.integral_comp_exp g
  simp only [smul_eq_mul] at hexp
  rw [hexp]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi hτ hlam
  have hcomm : (∫ y in Ioi (0 : ℝ), g y) =
      ∫ y in Ioi (0 : ℝ), y ^ (τ - 1) * Real.exp (-(lam * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [g, mul_comm]
  rw [hcomm, hgam, one_div, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  ring

/-- Explicit integral form of `psi_eq` for direct rewriting without unfolding `psi`. -/
theorem integral_exp_neg_rpow_eq_psi {lam q τ : ℝ} (hlam : 0 < lam) (hq : 1 < q) (hτ : 0 < τ) :
    ∫ x : ℝ, Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x)) =
      (Real.log q)⁻¹ * lam ^ (-τ) * Real.Gamma τ :=
  psi_eq hlam hq hτ

/-! ### Uniform Riemann-sum convergence for unimodal integrable functions -/

/-- The integrand `x ↦ exp(-(q^(-x) * λ)) * q^(-(τ * x))` is unimodal with global maximum at
`x₀ = log(λ / τ) / log q`. -/
theorem psi_integrand_unimodal {lam q τ : ℝ} (hlam : 0 < lam) (hq : 1 < q) (hτ : 0 < τ) :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-(q ^ (-x) * lam)) * q ^ (-(τ * x))
    let x₀ : ℝ := Real.log (lam / τ) / Real.log q
    MonotoneOn f (Iic x₀) ∧ AntitoneOn f (Ici x₀) := by
  intro f x₀
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (f x * Real.log q * (q ^ (-x) * lam - τ)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ q ^ (-t)) (q ^ (-x) * (-Real.log q)) x := by
      have hr : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp ((-Real.log q) * t) := by
        ext t; rw [Real.rpow_def_of_pos hq0]; congr 1; ring
      rw [hr]
      have hd := ((hasDerivAt_id x).const_mul (-Real.log q)).exp
      refine hd.congr_deriv ?_
      simp only [id_eq, mul_one]
      rw [Real.rpow_def_of_pos hq0]
      congr 2; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(q ^ (-t) * lam)))
        (Real.exp (-(q ^ (-x) * lam)) * (q ^ (-x) * lam * Real.log q)) x := by
      have hd := ((h1.mul_const lam).neg).exp
      refine hd.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ q ^ (-(τ * t)))
        (q ^ (-(τ * x)) * (-(τ * Real.log q))) x := by
      have hr : (fun t : ℝ ↦ q ^ (-(τ * t))) = fun t ↦ Real.exp ((-(τ * Real.log q)) * t) := by
        ext t; rw [Real.rpow_def_of_pos hq0]; congr 1; ring
      rw [hr]
      have hd := ((hasDerivAt_id x).const_mul (-(τ * Real.log q))).exp
      refine hd.congr_deriv ?_
      simp only [id_eq, mul_one]
      rw [Real.rpow_def_of_pos hq0]
      congr 2; ring
    convert h2.mul h3 using 1
    simp only [f]; ring
  have hf_pos : ∀ x, 0 < f x := fun x ↦
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hq0 _)
  have hqx0 : q ^ (-x₀) * lam = τ := by
    have hpow : q ^ (-x₀) = (lam / τ)⁻¹ := by
      rw [Real.rpow_def_of_pos hq0]
      have : Real.log q * (-x₀) = -Real.log (lam / τ) := by
        simp only [x₀]; field_simp [hlogq.ne']
      rw [this, Real.exp_neg, Real.exp_log (div_pos hlam hτ)]
    rw [hpow, inv_div]; field_simp [hlam.ne']
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Iic x₀)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x).deriv]
    have hle : x ≤ x₀ := interior_subset hx
    have hge : τ ≤ q ^ (-x) * lam := by
      rw [← hqx0]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hle)) hlam.le
    exact mul_nonneg (mul_nonneg (hf_pos x).le hlogq.le) (sub_nonneg.mpr hge)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x).deriv]
    have hge : x₀ ≤ x := interior_subset hx
    have hle : q ^ (-x) * lam ≤ τ := by
      rw [← hqx0]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hge)) hlam.le
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hf_pos x).le hlogq.le) (sub_nonpos.mpr hle)

/-- Partition of the Lebesgue integral on `ℝ` into intervals `(i * h + θ, (i + 1) * h + θ]`. -/
private lemma hasSum_integral_Ioc_grid {f : ℝ → ℝ} (hf : Integrable f) {h : ℝ} (hh : 0 < h)
    (θ : ℝ) :
    HasSum (fun i : ℤ ↦ ∫ x in Ioc ((i : ℝ) * h + θ) (((i : ℝ) + 1) * h + θ), f x)
      (∫ x : ℝ, f x) := by
  let S : ℤ → Set ℝ := fun i ↦ Ioc ((i : ℝ) * h + θ) (((i : ℝ) + 1) * h + θ)
  have hmeas : ∀ i : ℤ, MeasurableSet (S i) := fun _ ↦ measurableSet_Ioc
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : ((i : ℝ) + 1) * h + θ ≤ (j : ℝ) * h + θ := by nlinarith
      linarith [hxi.2, hxj.1]
    · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : ((j : ℝ) + 1) * h + θ ≤ (i : ℝ) * h + θ := by nlinarith
      linarith [hxj.2, hxi.1]
  have hunion : ⋃ i : ℤ, S i = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, S]
    refine ⟨⌈(x - θ) / h⌉ - 1, ?_, ?_⟩
    · have hlt : (⌈(x - θ) / h⌉ : ℝ) - 1 < (x - θ) / h := by
        linarith [Int.ceil_lt_add_one ((x - θ) / h)]
      have : ((⌈(x - θ) / h⌉ - 1 : ℤ) : ℝ) * h < x - θ := by
        push_cast; exact (lt_div_iff₀ hh).mp hlt
      linarith
    · have hle : (x - θ) / h ≤ (⌈(x - θ) / h⌉ : ℝ) := Int.le_ceil _
      have hmul : x - θ ≤ (⌈(x - θ) / h⌉ : ℝ) * h := (div_le_iff₀ hh).mp hle
      have : (((⌈(x - θ) / h⌉ - 1 : ℤ) : ℝ) + 1) * h = (⌈(x - θ) / h⌉ : ℝ) * h := by
        push_cast; ring
      linarith
  have hsum := MeasureTheory.hasSum_integral_iUnion hmeas hdisj
    (by rw [hunion]; exact hf.integrableOn)
  rwa [hunion, setIntegral_univ] at hsum

/-- Uniform `O(1/m)` Riemann-sum approximation for any nonnegative unimodal integrable function
on `ℝ`, independent of the grid shift `θ` (used in Proposition 2, `main.tex:983`). -/
theorem summable_and_abs_riemannSum_sub_integral_le_of_unimodal
    {f : ℝ → ℝ} {x₀ : ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    Summable (fun i : ℤ ↦ f ((i : ℝ) / m + θ)) ∧
      |(m : ℝ)⁻¹ * (∑' i : ℤ, f ((i : ℝ) / m + θ)) - ∫ x : ℝ, f x| ≤ 2 * f x₀ / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let h : ℝ := (m : ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr hmR
  let a : ℤ → ℝ := fun i ↦ (i : ℝ) * h + θ
  let I : ℤ → ℝ := fun i ↦ ∫ x in Ioc (a i) (a (i + 1)), f x
  have ha_eq : ∀ i : ℤ, a i = (i : ℝ) / m + θ := fun i ↦ by simp [a, h, div_eq_mul_inv]
  have ha_step : ∀ i : ℤ, a (i + 1) = ((i : ℝ) + 1) * h + θ := fun i ↦ by
    simp [a, Int.cast_add]
  have ha_sub : ∀ i : ℤ, a (i + 1) - a i = h := fun i ↦ by
    rw [ha_step]; simp only [a]; ring
  have hconst_int : ∀ (i : ℤ) (c : ℝ), (∫ _x in Ioc (a i) (a (i + 1)), c) = h * c := by
    intro i c
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ha_sub i,
      ENNReal.toReal_ofReal hh.le]
  have hI_sum : HasSum I (∫ x : ℝ, f x) := by
    simpa [I, ha_step] using hasSum_integral_Ioc_grid hf_int hh θ
  have hI_nonneg : ∀ i : ℤ, 0 ≤ I i := fun i ↦
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nonneg x
  have hfx_le_peak : ∀ x : ℝ, f x ≤ f x₀ := fun x ↦ by
    rcases le_total x x₀ with hle | hge
    · exact hmono hle le_rfl hle
    · exact hanti le_rfl hge hge
  have hI_le_peak : ∀ i : ℤ, I i ≤ h * f x₀ := fun i ↦ by
    calc
      I i ≤ ∫ _x in Ioc (a i) (a (i + 1)), f x₀ :=
        setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
          measurableSet_Ioc fun x _ ↦ hfx_le_peak x
      _ = h * f x₀ := hconst_int i (f x₀)
  let k₀ : ℤ := ⌊(x₀ - θ) * m⌋
  have hk₀_le : a k₀ ≤ x₀ := by
    have h1 : (k₀ : ℝ) ≤ (x₀ - θ) * m := Int.floor_le _
    simp only [a, h]
    have := (div_le_iff₀ hmR).mpr h1
    linarith [div_eq_mul_inv (k₀ : ℝ) m]
  have hk₀_lt : x₀ < a (k₀ + 1) := by
    have h1 : (x₀ - θ) * m < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [a, h, Int.cast_add, Int.cast_one]
    have := (lt_div_iff₀ hmR).mpr h1
    linarith [div_eq_mul_inv ((k₀ : ℝ) + 1) m]
  have hleft_le : ∀ i : ℤ, i < k₀ → h * f (a i) ≤ I i ∧ I i ≤ h * f (a (i + 1)) := by
    intro i hi
    have hi1 : (i + 1 : ℤ) ≤ k₀ := Int.add_one_le_iff.mpr hi
    have ha1_le : a (i + 1) ≤ x₀ := by
      have : a (i + 1) ≤ a k₀ := by
        simp only [a]; nlinarith [show ((i + 1 : ℤ) : ℝ) ≤ k₀ by exact_mod_cast hi1]
      exact this.trans hk₀_le
    constructor
    · calc
        h * f (a i) = ∫ _x in Ioc (a i) (a (i + 1)), f (a i) := (hconst_int i (f (a i))).symm
        _ ≤ I i := setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn
            measurableSet_Ioc fun x hx ↦
              hmono (hx.1.le.trans (hx.2.trans ha1_le)) (hx.2.trans ha1_le) hx.1.le
    · calc
        I i ≤ ∫ _x in Ioc (a i) (a (i + 1)), f (a (i + 1)) :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
            measurableSet_Ioc fun x hx ↦
              hmono (hx.2.trans ha1_le) ha1_le hx.2
        _ = h * f (a (i + 1)) := hconst_int i (f (a (i + 1)))
  have hright_le : ∀ i : ℤ, k₀ < i → h * f (a (i + 1)) ≤ I i ∧ I i ≤ h * f (a i) := by
    intro i hi
    have hi1 : k₀ + 1 ≤ i := Int.add_one_le_iff.mpr hi
    have hle_ai : x₀ ≤ a i := by
      have : a (k₀ + 1) ≤ a i := by
        simp only [a]; nlinarith [show ((k₀ + 1 : ℤ) : ℝ) ≤ i by exact_mod_cast hi1]
      exact hk₀_lt.le.trans this
    constructor
    · calc
        h * f (a (i + 1)) = ∫ _x in Ioc (a i) (a (i + 1)), f (a (i + 1)) :=
          (hconst_int i (f (a (i + 1)))).symm
        _ ≤ I i := setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn
            measurableSet_Ioc fun x hx ↦
              hanti (hle_ai.trans hx.1.le) (hle_ai.trans (hx.1.le.trans hx.2)) hx.2
    · calc
        I i ≤ ∫ _x in Ioc (a i) (a (i + 1)), f (a i) :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
            measurableSet_Ioc fun x hx ↦
              hanti hle_ai (hle_ai.trans hx.1.le) hx.1.le
        _ = h * f (a i) := hconst_int i (f (a i))
  have hmaj_sum : Summable (fun i : ℤ ↦
      I i + I (i - 1) + (if i = k₀ ∨ i = k₀ + 1 then h * f x₀ else 0)) := by
    refine (hI_sum.summable.add ?_).add (summable_of_ne_finset_zero (s := {k₀, k₀ + 1}) ?_)
    · exact hI_sum.summable.comp_injective sub_left_injective
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
  have hhf_sum : Summable (fun i : ℤ ↦ h * f (a i)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg hh.le (hf_nonneg _)) (fun i ↦ ?_) hmaj_sum
    by_cases hlt : i < k₀
    · have h1 := (hleft_le i hlt).1
      have h2 : 0 ≤ I (i - 1) := hI_nonneg _
      have h3 : 0 ≤ (if i = k₀ ∨ i = k₀ + 1 then h * f x₀ else 0) := by
        split_ifs <;> positivity [hf_nonneg x₀]
      linarith
    · by_cases hgt : k₀ + 1 < i
      · have hgt' : k₀ < i - 1 := by omega
        have h1 := (hright_le (i - 1) hgt').1
        rw [sub_add_cancel] at h1
        have h2 : 0 ≤ I i := hI_nonneg _
        have h3 : 0 ≤ (if i = k₀ ∨ i = k₀ + 1 then h * f x₀ else 0) := by
          split_ifs <;> positivity [hf_nonneg x₀]
        linarith
      · have hor : i = k₀ ∨ i = k₀ + 1 := by omega
        simp only [hor, ↓reduceIte]
        have h1 : h * f (a i) ≤ h * f x₀ := mul_le_mul_of_nonneg_left (hfx_le_peak _) hh.le
        linarith [hI_nonneg i, hI_nonneg (i - 1)]
  have hf_sum : Summable (fun i : ℤ ↦ f ((i : ℝ) / m + θ)) := by
    have := hhf_sum.mul_left h⁻¹
    simpa [ha_eq, inv_mul_cancel_left₀ hh.ne'] using this
  refine ⟨hf_sum, ?_⟩
  have hsum_eq : (m : ℝ)⁻¹ * (∑' i : ℤ, f ((i : ℝ) / m + θ)) = ∑' i : ℤ, h * f (a i) := by
    simp_rw [← ha_eq, ← tsum_mul_left, h]
  rw [hsum_eq, ← hI_sum.tsum_eq]
  let L : ℤ → ℝ := fun i ↦
    if i < k₀ then h * f (a i)
    else if i = k₀ then 0
    else h * f (a (i + 1))
  let U : ℤ → ℝ := fun i ↦
    if i < k₀ then h * f (a (i + 1))
    else if i = k₀ then h * f x₀
    else h * f (a i)
  have hL_le : ∀ i : ℤ, L i ≤ I i := fun i ↦ by
    simp only [L]
    split_ifs with h1 h2
    · exact (hleft_le i h1).1
    · exact hI_nonneg i
    · exact (hright_le i (by omega)).1
  have hI_le_U : ∀ i : ℤ, I i ≤ U i := fun i ↦ by
    simp only [U]
    split_ifs with h1 h2
    · exact (hleft_le i h1).2
    · exact hI_le_peak i
    · exact (hright_le i (by omega)).2
  have hL_sum : Summable L := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) hL_le hI_sum.summable
    simp only [L]; split_ifs <;> positivity [hf_nonneg (a i), hf_nonneg (a (i + 1))]
  have hU_sum : Summable U := by
    have hshift : Summable (fun i : ℤ ↦ h * f (a (i + 1))) :=
      hhf_sum.comp_injective (add_left_injective 1)
    have hpt : Summable (fun i : ℤ ↦ if i = k₀ then h * f x₀ else 0) :=
      summable_of_ne_finset_zero (s := {k₀}) fun b hb ↦ by
        simp [Finset.mem_singleton.not.mp hb]
    have hmajU := (hhf_sum.add hshift).add hpt
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hmajU
    · simp only [U]; split_ifs <;> positivity [hf_nonneg (a i), hf_nonneg (a (i + 1)), hf_nonneg x₀]
    · have hnn1 : 0 ≤ h * f (a i) := mul_nonneg hh.le (hf_nonneg _)
      have hnn2 : 0 ≤ h * f (a (i + 1)) := mul_nonneg hh.le (hf_nonneg _)
      have hnn3 : 0 ≤ (if i = k₀ then h * f x₀ else 0) := by
        split_ifs <;> positivity [hf_nonneg x₀]
      by_cases h1 : i < k₀
      · simp only [U, h1, ↓reduceIte]; linarith
      · by_cases h2 : i = k₀
        · subst h2; simp only [U, lt_irrefl, ↓reduceIte]; linarith
        · simp only [U, h1, h2, ↓reduceIte]; linarith
  have htsum_L_le : ∑' i : ℤ, L i ≤ ∑' i : ℤ, I i := hL_sum.tsum_le_tsum hL_le hI_sum.summable
  have htsum_I_le : ∑' i : ℤ, I i ≤ ∑' i : ℤ, U i := hI_sum.summable.tsum_le_tsum hI_le_U hU_sum
  have hL_eval : (∑' i : ℤ, L i) + h * f (a k₀) + h * f (a (k₀ + 1)) = ∑' i : ℤ, h * f (a i) := by
    let g1 : ℤ → ℝ := fun i ↦ if i < k₀ then h * f (a i) else 0
    let g2 : ℤ → ℝ := fun i ↦ if k₀ < i then h * f (a (i + 1)) else 0
    have hg1_sum : Summable g1 :=
      Summable.of_nonneg_of_le
        (fun i ↦ by simp only [g1]; split_ifs <;> positivity [hf_nonneg (a i)])
        (fun i ↦ by simp only [g1]; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a i))])
        hhf_sum
    have hg2_sum : Summable g2 := by
      have hshift : Summable (fun i : ℤ ↦ h * f (a (i + 1))) :=
        hhf_sum.comp_injective (add_left_injective 1)
      exact Summable.of_nonneg_of_le
        (fun i ↦ by simp only [g2]; split_ifs <;> positivity [hf_nonneg (a (i + 1))])
        (fun i ↦ by
          simp only [g2]; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a (i + 1)))])
        hshift
    have hL_eq : L = fun i ↦ g1 i + g2 i := by
      ext i; simp only [L, g1, g2]
      by_cases h1 : i < k₀
      · have h2 : ¬k₀ < i := by omega
        simp [h1, h2]
      · by_cases h2 : i = k₀
        · subst h2; simp
        · have h3 : k₀ < i := by omega
          simp [h1, h2, h3]
    rw [hL_eq, hg1_sum.tsum_add hg2_sum]
    let g3 : ℤ → ℝ := fun j ↦ if k₀ + 1 < j then h * f (a j) else 0
    have hg2_shift : ∑' i : ℤ, g2 i = ∑' j : ℤ, g3 j := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq g3]
      congr 1; ext i; simp only [g2, g3, Equiv.coe_addRight]
      by_cases h1 : k₀ < i
      · have h2 : k₀ + 1 < i + 1 := by omega
        simp [h1, h2]
      · have h2 : ¬k₀ + 1 < i + 1 := by omega
        simp [h1, h2]
    rw [hg2_shift]
    let g4 : ℤ → ℝ := fun j ↦ if j = k₀ then h * f (a k₀) else 0
    let g5 : ℤ → ℝ := fun j ↦ if j = k₀ + 1 then h * f (a (k₀ + 1)) else 0
    have hg3_sum : Summable g3 :=
      Summable.of_nonneg_of_le
        (fun j ↦ by simp only [g3]; split_ifs <;> positivity [hf_nonneg (a j)])
        (fun j ↦ by simp only [g3]; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a j))])
        hhf_sum
    have hg4_sum : Summable g4 :=
      summable_of_ne_finset_zero (s := {k₀}) fun b hb ↦ by
        simp [g4, Finset.mem_singleton.not.mp hb]
    have hg5_sum : Summable g5 :=
      summable_of_ne_finset_zero (s := {k₀ + 1}) fun b hb ↦ by
        simp [g5, Finset.mem_singleton.not.mp hb]
    have hts4 : ∑' j : ℤ, g4 j = h * f (a k₀) := by simp [g4]
    have hts5 : ∑' j : ℤ, g5 j = h * f (a (k₀ + 1)) := by simp [g5]
    rw [← hts4, ← hts5, ← hg1_sum.tsum_add hg3_sum, ← (hg1_sum.add hg3_sum).tsum_add hg4_sum,
      ← ((hg1_sum.add hg3_sum).add hg4_sum).tsum_add hg5_sum]
    congr 1; ext j
    simp only [g1, g3, g4, g5]
    by_cases h1 : j < k₀
    · have h2 : ¬k₀ + 1 < j := by omega
      have h3 : j ≠ k₀ := by omega
      have h4 : j ≠ k₀ + 1 := by omega
      simp [h1, h2, h3, h4]
    · by_cases h2 : j = k₀
      · subst h2; simp
      · by_cases h3 : j = k₀ + 1
        · subst h3; simp
        · have h4 : k₀ + 1 < j := by omega
          simp [h1, h2, h3, h4]
  have hU_eval : ∑' i : ℤ, U i = (∑' i : ℤ, h * f (a i)) + h * f x₀ := by
    let u1 : ℤ → ℝ := fun i ↦ if i < k₀ then h * f (a (i + 1)) else 0
    let u2 : ℤ → ℝ := fun i ↦ if i = k₀ then h * f x₀ else 0
    let u3 : ℤ → ℝ := fun i ↦ if k₀ < i then h * f (a i) else 0
    have hu1_sum : Summable u1 := by
      have hshift : Summable (fun i : ℤ ↦ h * f (a (i + 1))) :=
        hhf_sum.comp_injective (add_left_injective 1)
      exact Summable.of_nonneg_of_le
        (fun i ↦ by simp only [u1]; split_ifs <;> positivity [hf_nonneg (a (i + 1))])
        (fun i ↦ by
          simp only [u1]; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a (i + 1)))])
        hshift
    have hu2_sum : Summable u2 :=
      summable_of_ne_finset_zero (s := {k₀}) fun b hb ↦ by
        simp [u2, Finset.mem_singleton.not.mp hb]
    have hu3_sum : Summable u3 :=
      Summable.of_nonneg_of_le
        (fun i ↦ by simp only [u3]; split_ifs <;> positivity [hf_nonneg (a i)])
        (fun i ↦ by simp only [u3]; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a i))])
        hhf_sum
    have hU_eq : U = fun i ↦ u1 i + u3 i + u2 i := by
      ext i; simp only [U, u1, u2, u3]
      by_cases h1 : i < k₀
      · have h2 : i ≠ k₀ := by omega
        have h3 : ¬k₀ < i := by omega
        simp [h1, h2, h3]
      · by_cases h2 : i = k₀
        · subst h2; simp
        · have h3 : k₀ < i := by omega
          simp [h1, h2, h3]
    rw [hU_eq, (hu1_sum.add hu3_sum).tsum_add hu2_sum, hu1_sum.tsum_add hu3_sum]
    have hu2_ts : ∑' i : ℤ, u2 i = h * f x₀ := by simp [u2]
    rw [hu2_ts]
    let u1' : ℤ → ℝ := fun j ↦ if j ≤ k₀ then h * f (a j) else 0
    have hu1_shift : ∑' i : ℤ, u1 i = ∑' j : ℤ, u1' j := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq u1']
      refine tsum_congr fun i ↦ ?_
      simp only [u1, u1', Equiv.coe_addRight]
      by_cases h1 : i < k₀
      · have h2 : i + 1 ≤ k₀ := by omega
        simp [h1, h2]
      · have h2 : ¬i + 1 ≤ k₀ := by omega
        simp [h1, h2]
    rw [hu1_shift]
    have hu1'_sum : Summable u1' :=
      Summable.of_nonneg_of_le
        (fun j ↦ by simp only [u1']; split_ifs <;> positivity [hf_nonneg (a j)])
        (fun j ↦ by simp only [u1']; split_ifs <;> linarith [mul_nonneg hh.le (hf_nonneg (a j))])
        hhf_sum
    rw [← hu1'_sum.tsum_add hu3_sum]
    congr 1
    refine tsum_congr fun j ↦ ?_
    simp only [u1', u3]
    by_cases h1 : j ≤ k₀
    · have h2 : ¬k₀ < j := by omega
      simp [h1, h2]
    · have h2 : k₀ < j := by omega
      simp [h1, h2]
  have hpeak1 : h * f (a k₀) ≤ h * f x₀ := mul_le_mul_of_nonneg_left (hfx_le_peak _) hh.le
  have hpeak2 : h * f (a (k₀ + 1)) ≤ h * f x₀ := mul_le_mul_of_nonneg_left (hfx_le_peak _) hh.le
  have hpeak_nn : 0 ≤ h * f x₀ := mul_nonneg hh.le (hf_nonneg x₀)
  have hdiv : 2 * f x₀ / m = 2 * (h * f x₀) := by simp [h, div_eq_mul_inv]; ring
  rw [hdiv, abs_le]
  constructor <;> linarith

/-! ### Asymptotic variance formulas and Remarks 2–5 -/

/-- Bias normalization factor `(Γ(τ) (1 - 2^{-τ}) / log 2)^{τ⁻¹}` for the LogLog `τ`-GRA
estimator (`thm:ll`, `main.tex:876`). -/
@[expose] noncomputable def logLogBiasConst (τ : ℝ) : ℝ :=
  (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ τ⁻¹

/-- Limiting normalized relative variance formula for the LogLog `τ`-GRA estimator
(`thm:ll`, `main.tex:880`). -/
@[expose] noncomputable def logLogLimVar (τ : ℝ) : ℝ :=
  τ⁻¹ ^ 2 *
    (Real.Gamma (2 * τ) * Real.log 2 / Real.Gamma τ ^ 2 *
      ((1 + (2 : ℝ) ^ (-τ)) / (1 - (2 : ℝ) ^ (-τ))) - 1)

/-- Limiting normalized relative variance formula for the PCSA `τ`-GRA estimator
(`thm:pcsa-tGRA`, `main.tex:1006`). -/
@[expose] noncomputable def pcsaLimVar (τ : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) * Real.log 2 / (τ ^ 2 * Real.Gamma τ ^ 2)

/-- Formula relating `logLogBiasConst τ` to the normalized first moment of a LogLog subsketch. -/
theorem logLogBiasConst_eq_rpow (τ : ℝ) :
    logLogBiasConst τ = (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ τ⁻¹ :=
  rfl

/-- Algebraic variance-ratio identity yielding `logLogLimVar τ` from Proposition 1 moments
(`thm:ll`, `main.tex:880`). -/
theorem logLogLimVar_eq_variance_ratio {τ : ℝ} (hτ : 0 < τ) :
    τ⁻¹ ^ 2 * (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ (-2 : ℝ) *
        (Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
          (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2) =
      logLogLimVar τ := by
  unfold logLogLimVar
  have hG_pos : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2t_lt : (2 : ℝ) ^ (-τ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hτ)
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-τ) := sub_pos.mpr h2t_lt
  have hμ_pos : 0 < Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) := by positivity
  have hpow_neg2 : (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ (-2 : ℝ) =
      ((Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hμ_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hdiff_sq : 1 - (2 : ℝ) ^ (-(2 * τ)) = (1 - (2 : ℝ) ^ (-τ)) * (1 + (2 : ℝ) ^ (-τ)) := by
    have hsq2 : (2 : ℝ) ^ (-(2 * τ)) = ((2 : ℝ) ^ (-τ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [hsq2]; ring
  rw [hpow_neg2, hdiff_sq]
  field_simp [hG_pos.ne', hlog2_pos.ne', h1sub_pos.ne']

/-- Algebraic variance-ratio identity yielding `pcsaLimVar τ` from Proposition 2 moments
(`thm:pcsa-tGRA`, `main.tex:1006`). -/
theorem pcsaLimVar_eq_variance_ratio {τ : ℝ} (hτ : 0 < τ) :
    (Real.log 2 / Real.Gamma τ) ^ 2 *
        (τ⁻¹ ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)) =
      pcsaLimVar τ := by
  unfold pcsaLimVar
  have hG_pos : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  field_simp [hG_pos.ne', hlog2_pos.ne', hτ.ne']

/-- Remark 2 (`main.tex:886-891`): at `τ = 1` (HyperLogLog / FFGM07), the limiting relative
variance constant is `3 * log 2 - 1`. -/
theorem logLogLimVar_one : logLogLimVar 1 = 3 * Real.log 2 - 1 := by
  unfold logLogLimVar
  rw [mul_one, Real.Gamma_two, Real.Gamma_one, Real.rpow_neg_one]
  norm_num
  ring

/-- Remark 2 (`main.tex:886-891`): at `τ = 1`, the bias normalization constant equals
`(2 * log 2)⁻¹`. -/
theorem logLogBiasConst_one : logLogBiasConst 1 = (2 * Real.log 2)⁻¹ := by
  unfold logLogBiasConst
  rw [Real.Gamma_one, inv_one, Real.rpow_one, Real.rpow_neg_one]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  norm_num

/-- Remark 3a (`main.tex:894`): for any positive real numbers `x₁, ..., xₘ > 0`, the power mean
`((1/m) ∑ x_i^{-τ})^{-1/τ}` converges to the geometric mean `(∏ x_i)^{1/m}` as `τ → 0`. -/
theorem tendsto_powerMean_zero {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) :
    Tendsto (fun τ : ℝ ↦ ((m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ (-τ)) ^ (-τ⁻¹))
      (𝓝[≠] 0) (𝓝 ((∏ i : Fin m, x i) ^ (m : ℝ)⁻¹)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun τ ↦ Real.log ((m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ (-τ))
  have hsum_pos : ∀ τ : ℝ, 0 < (m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ (-τ) := fun τ ↦
    mul_pos (inv_pos.mpr hmR)
      (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)))
  have hsum_zero : (m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ (-(0 : ℝ)) = 1 := by
    simp [Real.rpow_zero, hmR.ne']
  have hderiv_term : ∀ i : Fin m,
      HasDerivAt (fun τ : ℝ ↦ (x i) ^ (-τ)) (-Real.log (x i)) 0 := by
    intro i
    have hr : (fun τ : ℝ ↦ (x i) ^ (-τ)) = fun τ ↦ Real.exp ((-Real.log (x i)) * τ) := by
      ext τ; rw [Real.rpow_def_of_pos (hx i)]; congr 1; ring
    rw [hr]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul (-Real.log (x i))).exp
    refine hd.congr_deriv ?_
    simp
  have hderiv_sum : HasDerivAt (fun τ : ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ (-τ))
      ((m : ℝ)⁻¹ * ∑ i : Fin m, -Real.log (x i)) 0 :=
    (HasDerivAt.fun_sum fun i _ ↦ hderiv_term i).const_mul (m : ℝ)⁻¹
  have hderiv_g : HasDerivAt g ((m : ℝ)⁻¹ * ∑ i : Fin m, -Real.log (x i)) 0 := by
    have hd := hderiv_sum.log (by rw [hsum_zero]; exact one_ne_zero)
    rw [hsum_zero, div_one] at hd
    exact hd
  have hslope : Tendsto (fun τ : ℝ ↦ -(τ⁻¹ * g τ)) (𝓝[≠] 0)
      (𝓝 ((m : ℝ)⁻¹ * ∑ i : Fin m, Real.log (x i))) := by
    have h1 := hderiv_g.tendsto_slope_zero
    have hg0 : g 0 = 0 := by simp only [g, hsum_zero, Real.log_one]
    have hneg := h1.neg
    have htarget : -((m : ℝ)⁻¹ * ∑ i : Fin m, -Real.log (x i)) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, Real.log (x i) := by
      rw [Finset.sum_neg_distrib]; ring
    rw [htarget] at hneg
    refine hneg.congr fun τ ↦ ?_
    simp [hg0, smul_eq_mul]
  have hexp := (Real.continuous_exp.tendsto _).comp hslope
  have hprod_pos : 0 < ∏ i : Fin m, x i := Finset.prod_pos fun i _ ↦ hx i
  have htarget_eq : Real.exp ((m : ℝ)⁻¹ * ∑ i : Fin m, Real.log (x i)) =
      (∏ i : Fin m, x i) ^ (m : ℝ)⁻¹ := by
    rw [← Real.log_prod (fun i _ ↦ (hx i).ne'), Real.rpow_def_of_pos hprod_pos, mul_comm]
  rw [htarget_eq] at hexp
  refine hexp.congr' (Eventually.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, g]
  rw [Real.rpow_def_of_pos (hsum_pos τ)]
  congr 1; ring

/-- Helper: second-order Taylor coefficient of `log (Gamma (1 + τ))` at `0` from Euler's
reflection formula: `(log (Gamma (1 + 2τ)) - 2 log (Gamma (1 + τ))) / τ^2 → π^2 / 6`. -/
private lemma tendsto_log_Gamma_ratio_div_sq :
    Tendsto (fun τ : ℝ ↦ (Real.log (Real.Gamma (1 + 2 * τ)) -
        2 * Real.log (Real.Gamma (1 + τ))) / τ ^ 2)
      (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma (1 + t))
  have hG_an : AnalyticAt ℝ Real.Gamma 1 := by
    have hc : AnalyticAt ℂ Complex.Gamma (1 : ℂ) :=
      Complex.analyticAt_Gamma fun n ↦ by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
    exact hc.re_ofReal.congr (Eventually.of_forall fun x ↦ by
      simp [Complex.Gamma_ofReal])
  have hL_an : AnalyticAt ℝ L 0 := by
    have hadd : AnalyticAt ℝ (fun t : ℝ ↦ 1 + t) 0 :=
      analyticAt_const.add analyticAt_id
    have hG1 : AnalyticAt ℝ Real.Gamma ((fun t : ℝ ↦ 1 + t) 0) := by
      simpa using hG_an
    have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ Real.Gamma (1 + t)) 0 := hG1.comp hadd
    have hpos : 0 < (fun t : ℝ ↦ Real.Gamma (1 + t)) 0 := by
      simp [Real.Gamma_one]
    exact hcomp.log hpos
  have hL_smooth : ContDiffAt ℝ (2 : ℕ) L 0 := hL_an.contDiffAt.of_le (by exact_mod_cast le_top)
  have hL0 : L 0 = 0 := by simp [L, Real.Gamma_one]
  obtain ⟨s, hs_mem, hs_cd⟩ := hL_smooth.contDiffOn (m := (2 : ℕ)) (by rfl) (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs_mem
  let u : Set ℝ := Ioo (-ε) ε
  have hu_sub : u ⊆ s := fun x hx ↦ hball (by simpa [Real.dist_eq, abs_lt, u] using hx)
  have hu_mem : u ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  let a : ℝ := iteratedDerivWithin 1 L u 0
  let b : ℝ := iteratedDerivWithin 2 L u 0
  have hL_lim : Tendsto (fun t : ℝ ↦ (L t - (a * t + b / 2 * t ^ 2)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have htaylor := taylor_isLittleO (f := L) (x₀ := 0) (n := 2)
      (convex_Ioo (-ε) ε) ⟨neg_lt_zero.mpr hε, hε⟩ (hs_cd.mono hu_sub)
    rw [nhdsWithin_eq_nhds.mpr hu_mem] at htaylor
    have hpoly : ∀ t : ℝ, taylorWithinEval L 2 u 0 t = a * t + b / 2 * t ^ 2 := by
      intro t
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero,
        iteratedDerivWithin_zero, hL0, Nat.factorial, a, b]
      ring
    refine (htaylor.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero.congr' ?_
    filter_upwards with t
    rw [hpoly t, sub_zero]
  have hb_eq : b = Real.pi ^ 2 / 6 := by
    have hsym_L : Tendsto (fun t : ℝ ↦ (L t + L (-t)) / t ^ 2) (𝓝[≠] 0) (𝓝 b) := by
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ neg_ne_zero.mpr ht⟩
        have hc : Continuous fun t : ℝ ↦ -t := continuous_neg
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 := hL_lim.comp hneg
      have hsum := hL_lim.add h2
      rw [add_zero] at hsum
      have h0 : Tendsto (fun t : ℝ ↦ (L t + L (-t)) / t ^ 2 - b) (𝓝[≠] 0) (𝓝 0) := by
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        simp only [Function.comp_apply]
        field_simp [ht0]
        ring
      have hadd := h0.add_const b
      rw [zero_add] at hadd
      exact hadd.congr fun t ↦ sub_add_cancel _ _
    have hsym_sin :
        Tendsto (fun t : ℝ ↦ (L t + L (-t)) / t ^ 2) (𝓝[≠] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
      have hsin_small : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          L t + L (-t) = Real.log (Real.pi * t / Real.sin (Real.pi * t)) := by
        have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / 2 :=
          (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num))
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht ht0
        have ht1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
        have ht2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
        have hG1 : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos ht1
        have hG2 : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos ht2
        have hrefl : Real.Gamma (1 + t) * Real.Gamma (1 - t) =
            Real.pi * t / Real.sin (Real.pi * t) := by
          rw [add_comm 1 t, Real.Gamma_add_one ht0, mul_assoc, Real.Gamma_mul_Gamma_one_sub t]
          ring
        simp only [L, ← sub_eq_add_neg, ← Real.log_mul hG1.ne' hG2.ne', hrefl]
      have hsin_div_u : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
        have h1 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        rw [Real.cos_zero] at h1
        refine h1.congr fun u ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hsin_lim : Tendsto (fun u : ℝ ↦ (u / Real.sin u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
        have hsin_o : Tendsto (fun u : ℝ ↦ (u - Real.sin u) / u ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
          have hs3 : ContDiff ℝ (3 : ℕ) Real.sin :=
            Real.contDiff_sin.of_le (by exact_mod_cast le_top)
          have hts := taylor_isLittleO_univ (f := Real.sin) (x₀ := 0) (n := 3) hs3
          have hpoly : ∀ u : ℝ, taylorWithinEval Real.sin 3 univ 0 u = u - u ^ 3 / 6 := by
            intro u
            rw [taylor_within_apply]
            have hd1 : deriv Real.sin = Real.cos := by
              ext x; exact (Real.hasDerivAt_sin x).deriv
            have hd2 : deriv Real.cos = fun x ↦ -Real.sin x := by
              ext x; exact (Real.hasDerivAt_cos x).deriv
            have hd3 : deriv (fun x ↦ -Real.sin x) = fun x ↦ -Real.cos x := by
              ext x; exact (Real.hasDerivAt_sin x).neg.deriv
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero,
              iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ, hd1, hd2, hd3,
              Real.sin_zero, Real.cos_zero, Nat.factorial]
            ring
          have hdiv := ((hts.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero).neg
          rw [neg_zero] at hdiv
          have h0 : Tendsto (fun u : ℝ ↦ (u - Real.sin u) / u ^ 3 - 1 / 6) (𝓝[≠] 0) (𝓝 0) := by
            refine hdiv.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with u hu
            have hu0 : u ≠ 0 := hu
            rw [hpoly u, sub_zero]
            field_simp [hu0]; ring
          have hadd := h0.add_const (1 / 6)
          rw [zero_add] at hadd
          exact hadd.congr fun u ↦ sub_add_cancel _ _
        have hsin_one : Tendsto (fun u : ℝ ↦ u / Real.sin u) (𝓝[≠] 0) (𝓝 1) := by
          have hinv := hsin_div_u.inv₀ one_ne_zero
          rw [inv_one] at hinv
          exact hinv.congr fun u ↦ inv_div _ _
        have hmul := hsin_o.mul hsin_one
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        have hball : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < Real.pi :=
          (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with u hu hu0
        have hsin_ne : Real.sin u ≠ 0 := by
          rcases lt_or_gt_of_ne hu0 with hlt | hgt
          · have hpos : 0 < -u := neg_pos.mpr hlt
            have hltpi : -u < Real.pi := by linarith [(abs_lt.mp hu).1]
            have := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
            rw [Real.sin_neg] at this
            linarith
          · exact (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hu).2).ne'
        field_simp [hu0, hsin_ne]
      have hlog_sin : Tendsto (fun u : ℝ ↦ Real.log (u / Real.sin u) / u ^ 2)
          (𝓝[≠] 0) (𝓝 (1 / 6)) := by
        have hlog_o : (fun y : ℝ ↦ Real.log (1 + y) - y) =o[𝓝 0] (fun y : ℝ ↦ y) := by
          have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
            simpa using this
          simpa using hd.isLittleO
        have hy_tend : Tendsto (fun u : ℝ ↦ u / Real.sin u - 1) (𝓝[≠] 0) (𝓝 0) := by
          have hinv := (hsin_div_u.inv₀ one_ne_zero).sub_const 1
          rw [inv_one, sub_self] at hinv
          exact hinv.congr fun u ↦ by rw [inv_div]
        have hcomp : (fun u : ℝ ↦ Real.log (1 + (u / Real.sin u - 1)) - (u / Real.sin u - 1))
            =o[𝓝[≠] 0] (fun u : ℝ ↦ u / Real.sin u - 1) := hlog_o.comp_tendsto hy_tend
        have hbigO : (fun u : ℝ ↦ u / Real.sin u - 1) =O[𝓝[≠] 0] (fun u : ℝ ↦ u ^ 2) := by
          have hdiv := hsin_lim.isBigO_one ℝ
          have hmul := hdiv.mul (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ 2) (𝓝[≠] 0))
          refine hmul.congr' ?_ (Eventually.of_forall fun u ↦ by simp)
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact div_mul_cancel₀ _ (pow_ne_zero 2 hu)
        have hdiff_zero : Tendsto
            (fun u : ℝ ↦ (Real.log (u / Real.sin u) - (u / Real.sin u - 1)) / u ^ 2)
            (𝓝[≠] 0) (𝓝 0) := by
          have htr := (hcomp.trans_isBigO hbigO).tendsto_div_nhds_zero
          simpa [add_sub_cancel] using htr
        have hadd := hdiff_zero.add hsin_lim
        rw [zero_add] at hadd
        refine hadd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u _
        ring
      have hscale : Tendsto (fun t : ℝ ↦ Real.pi * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ mul_ne_zero Real.pi_ne_zero ht⟩
        have hc : Continuous fun t : ℝ ↦ Real.pi * t := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp_pi := (hlog_sin.comp hscale).const_mul (Real.pi ^ 2)
      have hval : Real.pi ^ 2 * (1 / 6) = Real.pi ^ 2 / 6 := by ring
      rw [hval] at hcomp_pi
      refine hcomp_pi.congr' ?_
      filter_upwards [hsin_small, self_mem_nhdsWithin] with t ht ht0
      simp only [Function.comp_apply, ht]
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      field_simp [hpi2, ht2]
    exact tendsto_nhds_unique hsym_L hsym_sin
  have hmul2 : Tendsto (fun τ : ℝ ↦ 2 * τ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ ↦ mul_ne_zero two_ne_zero hτ⟩
    have hc : Continuous fun τ : ℝ ↦ 2 * τ := continuous_const.mul continuous_id
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun τ : ℝ ↦ (L (2 * τ) - (a * (2 * τ) + b / 2 * (2 * τ) ^ 2)) / τ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h4 := (hL_lim.comp hmul2).const_mul 4
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have ht2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    simp only [Function.comp_apply]
    field_simp [ht2]; ring
  have hdiff := h1.sub (hL_lim.const_mul 2)
  rw [mul_zero, sub_self] at hdiff
  have h0 : Tendsto (fun τ : ℝ ↦ (L (2 * τ) - 2 * L τ) / τ ^ 2 - b) (𝓝[≠] 0) (𝓝 0) := by
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : τ ≠ 0 := hτ
    field_simp [hτ0]; ring
  rw [← hb_eq]
  have hadd := h0.add_const b
  rw [zero_add] at hadd
  exact hadd.congr fun τ ↦ sub_add_cancel _ _

/-- Helper: `(v * cosh v / sinh v - 1) / v^2 → 1 / 3` as `v → 0` (`v ≠ 0`). -/
private lemma tendsto_mul_cosh_div_sinh_sub_one_div_sq :
    Tendsto (fun v : ℝ ↦ (v * Real.cosh v / Real.sinh v - 1) / v ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  let f : ℝ → ℝ := fun v ↦ v * Real.cosh v - Real.sinh v
  have hcosh : ContDiff ℝ (3 : ℕ) Real.cosh := by
    have : Real.cosh = fun v ↦ (Real.exp v + Real.exp (-v)) / 2 := by
      ext v; exact Real.cosh_eq v
    rw [this]
    exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hsinh : ContDiff ℝ (3 : ℕ) Real.sinh := by
    have : Real.sinh = fun v ↦ (Real.exp v - Real.exp (-v)) / 2 := by
      ext v; exact Real.sinh_eq v
    rw [this]
    exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hf3 : ContDiff ℝ (3 : ℕ) f := (contDiff_id.mul hcosh).sub hsinh
  have htf := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := 3) hf3
  have hderiv_cosh : ∀ v : ℝ, HasDerivAt Real.cosh (Real.sinh v) v := fun v ↦ by
    have hr : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := by
      ext x; exact Real.cosh_eq x
    rw [hr]
    have hd := ((Real.hasDerivAt_exp v).add ((hasDerivAt_id v).neg.exp)).div_const 2
    refine hd.congr_deriv ?_
    rw [Real.sinh_eq]; simp; ring
  have hderiv_sinh : ∀ v : ℝ, HasDerivAt Real.sinh (Real.cosh v) v := fun v ↦ by
    have hr : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := by
      ext x; exact Real.sinh_eq x
    rw [hr]
    have hd := ((Real.hasDerivAt_exp v).sub ((hasDerivAt_id v).neg.exp)).div_const 2
    refine hd.congr_deriv ?_
    rw [Real.cosh_eq]; simp only [Pi.neg_apply, id_eq]; ring
  have hd1 : deriv f = fun v ↦ v * Real.sinh v := by
    ext v
    have h1 : HasDerivAt f (v * Real.sinh v) v := by
      have h := ((hasDerivAt_id v).mul (hderiv_cosh v)).sub (hderiv_sinh v)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact h1.deriv
  have hd2 : deriv (fun v : ℝ ↦ v * Real.sinh v) = fun v ↦ Real.sinh v + v * Real.cosh v := by
    ext v
    have h2 : HasDerivAt (fun v : ℝ ↦ v * Real.sinh v) (Real.sinh v + v * Real.cosh v) v := by
      have h := (hasDerivAt_id v).mul (hderiv_sinh v)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact h2.deriv
  have hd3 : deriv (fun v : ℝ ↦ Real.sinh v + v * Real.cosh v) =
      fun v ↦ 2 * Real.cosh v + v * Real.sinh v := by
    ext v
    have h3 : HasDerivAt (fun v : ℝ ↦ Real.sinh v + v * Real.cosh v)
        (2 * Real.cosh v + v * Real.sinh v) v := by
      have h := (hderiv_sinh v).add ((hasDerivAt_id v).mul (hderiv_cosh v))
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact h3.deriv
  have hpoly : ∀ v : ℝ, taylorWithinEval f 3 univ 0 v = v ^ 3 / 3 := by
    intro v
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ, hd1, hd2, hd3,
      f, Real.sinh_zero, Real.cosh_zero, Nat.factorial]
    ring
  have hf_lim : Tendsto (fun v : ℝ ↦ f v / v ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
    have h0 : Tendsto (fun v : ℝ ↦ (f v - v ^ 3 / 3) / v ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      refine (htf.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero.congr' ?_
      filter_upwards with v
      rw [hpoly v, sub_zero]
    have h1 : Tendsto (fun v : ℝ ↦ f v / v ^ 3 - 1 / 3) (𝓝[≠] 0) (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
      rw [sub_div, div_div, mul_comm (3 : ℝ) (v ^ 3), ← div_div, div_self hv3]
    have h2 := h1.add_const (1 / 3)
    rw [zero_add] at h2
    exact h2.congr fun v ↦ sub_add_cancel _ _
  have hsinh_lim : Tendsto (fun v : ℝ ↦ v / Real.sinh v) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ ↦ Real.sinh v / v) (𝓝[≠] 0) (𝓝 1) := by
      have hs := (hderiv_sinh 0).tendsto_slope_zero
      rw [Real.cosh_zero] at hs
      refine hs.congr fun v ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun v ↦ inv_div _ _
  have hmul := hf_lim.mul hsinh_lim
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : v ≠ 0 := hv
  have hsh : Real.sinh v ≠ 0 := by
    intro h0
    rw [Real.sinh_eq] at h0
    have h1 : Real.exp v = Real.exp (-v) := by linarith
    have h2 : v = -v := Real.exp_injective h1
    exact hv0 (by linarith)
  simp only [f]
  field_simp [hv0, hsh]

/-- Remark 3b (`main.tex:898`): as `τ → 0⁺`, the LogLog `τ`-GRA limiting normalized relative
variance converges to `(2 π² + (log 2)²) / 12` (Durand–Flajolet constant). -/
theorem tendsto_logLogLimVar_zero :
    Tendsto logLogLimVar (𝓝[>] 0) (𝓝 ((2 * Real.pi ^ 2 + Real.log 2 ^ 2) / 12)) := by
  let G : ℝ → ℝ := fun τ ↦ Real.Gamma (1 + 2 * τ) / Real.Gamma (1 + τ) ^ 2
  let H : ℝ → ℝ := fun τ ↦ (τ * Real.log 2 / 2) *
    ((1 + (2 : ℝ) ^ (-τ)) / (1 - (2 : ℝ) ^ (-τ)))
  have hIoi_le_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have hlogG : Tendsto (fun τ : ℝ ↦ Real.log (G τ) / τ ^ 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have hbase := tendsto_log_Gamma_ratio_div_sq.mono_left hIoi_le_ne
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτpos : 0 < τ := hτ
    have h1 : 0 < Real.Gamma (1 + 2 * τ) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (1 + τ) := Real.Gamma_pos_of_pos (by linarith)
    simp only [G, Real.log_div h1.ne' (pow_ne_zero 2 h2.ne'), Real.log_pow, Nat.cast_ofNat]
  have hG_lim : Tendsto (fun τ : ℝ ↦ (G τ - 1) / τ ^ 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have hlogG_zero : Tendsto (fun τ : ℝ ↦ Real.log (G τ)) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hmul := hlogG.mul hsq
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (mem_Ioi.mp hτ).ne')
    have hexp_o : (fun y : ℝ ↦ Real.exp y - 1 - y) =o[𝓝 0] (fun y : ℝ ↦ y) := by
      simpa using (Real.hasDerivAt_exp 0).isLittleO
    have hcomp := hexp_o.comp_tendsto hlogG_zero
    have hbigO : (fun τ : ℝ ↦ Real.log (G τ)) =O[𝓝[>] 0] (fun τ : ℝ ↦ τ ^ 2) := by
      have hmul := (hlogG.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) _)
      refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ by simp)
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (mem_Ioi.mp hτ).ne')
    have hdiff : Tendsto (fun τ : ℝ ↦ (Real.exp (Real.log (G τ)) - 1 - Real.log (G τ)) / τ ^ 2)
        (𝓝[>] 0) (𝓝 0) := (hcomp.trans_isBigO hbigO).tendsto_div_nhds_zero
    have hsum := hdiff.add hlogG
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτpos : 0 < τ := hτ
    have hGpos : 0 < G τ := div_pos (Real.Gamma_pos_of_pos (by linarith))
      (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
    rw [Real.exp_log hGpos]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH_eq : ∀ τ : ℝ, 0 < τ →
      H τ = (τ * Real.log 2 / 2) * Real.cosh (τ * Real.log 2 / 2) /
        Real.sinh (τ * Real.log 2 / 2) := by
    intro τ hτ
    set v : ℝ := τ * Real.log 2 / 2
    have hv : 0 < v := by positivity
    have h2 : (2 : ℝ) ^ (-τ) = Real.exp (-(2 * v)) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; simp only [v]; ring
    have hexp_pos : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
    have hden : 1 - Real.exp (-(2 * v)) ≠ 0 := by
      intro h
      have h1 : Real.exp (-(2 * v)) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      have h2 := Real.exp_injective h1
      linarith
    simp only [H, h2]
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp2 : Real.exp (-(2 * v)) = Real.exp (-v) / Real.exp v := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hexp2]
    have hcancel : Real.exp v - Real.exp (-v) ≠ 0 := by
      intro h
      have h1 : Real.exp v = Real.exp (-v) := by linarith
      have h2 := Real.exp_injective h1
      linarith
    have hv2 : τ * Real.log 2 = 2 * v := by simp only [v]; ring
    rw [hv2]
    field_simp [hexp_pos, hden, hcancel]
  have hH_lim : Tendsto (fun τ : ℝ ↦ (H τ - 1) / τ ^ 2) (𝓝[>] 0) (𝓝 (Real.log 2 ^ 2 / 12)) := by
    have hscale : Tendsto (fun τ : ℝ ↦ τ * Real.log 2 / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_⟩
      · have hc : Continuous fun τ : ℝ ↦ τ * Real.log 2 / 2 :=
          (continuous_id.mul continuous_const).div_const 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hτpos : 0 < τ := hτ
        exact ne_of_gt (by positivity)
    have hcomp := (tendsto_mul_cosh_div_sinh_sub_one_div_sq.comp hscale).const_mul
      ((Real.log 2 / 2) ^ 2)
    have hval : (Real.log 2 / 2) ^ 2 * (1 / 3) = Real.log 2 ^ 2 / 12 := by ring
    rw [hval] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    simp only [Function.comp_apply, hH_eq τ hτ]
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
    field_simp [hτ2, hlog2.ne']
  have hH_one : Tendsto H (𝓝[>] 0) (𝓝 1) := by
    have hsq : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h0 := (hH_lim.mul hsq).add_const 1
    rw [mul_zero, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hτ.ne'), sub_add_cancel]
  have hcomb := (hG_lim.mul hH_one).add hH_lim
  have hval : Real.pi ^ 2 / 6 * 1 + Real.log 2 ^ 2 / 12 =
      (2 * Real.pi ^ 2 + Real.log 2 ^ 2) / 12 := by ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτne : τ ≠ 0 := hτ.ne'
  have h2τne : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτne
  have hGτ_ne : Real.Gamma τ ≠ 0 := (Real.Gamma_pos_of_pos hτ).ne'
  unfold logLogLimVar
  simp only [G, H]
  rw [add_comm 1 (2 * τ), add_comm 1 τ, Real.Gamma_add_one h2τne, Real.Gamma_add_one hτne]
  field_simp [hτne, hGτ_ne]
  ring

/-- Remark 4 (`main.tex:1013`): at `τ = 1`, the PCSA remaining-area estimator has normalized
relative variance `(3 / 4) * log 2`. -/
theorem pcsaLimVar_one : pcsaLimVar 1 = 3 / 4 * Real.log 2 := by
  unfold pcsaLimVar
  rw [mul_one, Real.Gamma_two, Real.Gamma_one]
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2]
  ring

/-- Remark 5 (`main.tex:1024`): as `τ → 0⁺`, the PCSA `τ`-GRA limiting normalized relative
variance converges to `(log 2)²` (Lang's coupon-collector constant). -/
theorem tendsto_pcsaLimVar_zero :
    Tendsto pcsaLimVar (𝓝[>] 0) (𝓝 (Real.log 2 ^ 2)) := by
  have hIoi_le_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have hslope : Tendsto (fun τ : ℝ ↦ (1 - (2 : ℝ) ^ (-(2 * τ))) / (2 * τ))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hd : HasDerivAt (fun τ : ℝ ↦ (2 : ℝ) ^ (-(2 * τ))) (-(2 * Real.log 2)) 0 := by
      have hr : (fun τ : ℝ ↦ (2 : ℝ) ^ (-(2 * τ))) =
          fun τ ↦ Real.exp ((-(2 * Real.log 2)) * τ) := by
        ext τ; rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
      rw [hr]
      have hd0 := ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * Real.log 2))).exp
      refine hd0.congr_deriv ?_
      simp
    have h1 := ((hd.tendsto_slope_zero).mono_left hIoi_le_ne).neg.div_const 2
    have htarget : -(-(2 * Real.log 2)) / 2 = Real.log 2 := by ring
    rw [htarget] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτne : τ ≠ 0 := (mem_Ioi.mp hτ).ne'
    simp only [smul_eq_mul, zero_add, mul_zero, neg_zero, Real.rpow_zero]
    field_simp [hτne]
    ring
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
  have hG2τ : Tendsto (fun τ : ℝ ↦ Real.Gamma (2 * τ + 1)) (𝓝[>] 0) (𝓝 1) := by
    have hlin : Tendsto (fun τ : ℝ ↦ 2 * τ + 1) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun τ : ℝ ↦ 2 * τ + 1 :=
        (continuous_const.mul continuous_id).add continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := hG1.tendsto.comp hlin
    rw [Real.Gamma_one] at h
    exact h
  have hGτ : Tendsto (fun τ : ℝ ↦ Real.Gamma (τ + 1)) (𝓝[>] 0) (𝓝 1) := by
    have hlin : Tendsto (fun τ : ℝ ↦ τ + 1) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun τ : ℝ ↦ τ + 1 := continuous_id.add continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := hG1.tendsto.comp hlin
    rw [Real.Gamma_one] at h
    exact h
  have hcomb : Tendsto (fun τ : ℝ ↦ ((1 - (2 : ℝ) ^ (-(2 * τ))) / (2 * τ)) *
      (Real.Gamma (2 * τ + 1) / Real.Gamma (τ + 1) ^ 2) * Real.log 2)
      (𝓝[>] 0) (𝓝 (Real.log 2 * (1 / 1 ^ 2) * Real.log 2)) :=
    ((hslope.mul (hG2τ.div (hGτ.pow 2) (by norm_num))).mul_const (Real.log 2))
  have hlim : Real.log 2 * (1 / 1 ^ 2) * Real.log 2 = Real.log 2 ^ 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτne : τ ≠ 0 := hτ.ne'
  have h2τne : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτne
  have hGτ_ne : Real.Gamma τ ≠ 0 := (Real.Gamma_pos_of_pos hτ).ne'
  unfold pcsaLimVar
  rw [Real.Gamma_add_one h2τne, Real.Gamma_add_one hτne]
  field_simp [hτne, hGτ_ne]

end Papers.arxiv_2208_10578
