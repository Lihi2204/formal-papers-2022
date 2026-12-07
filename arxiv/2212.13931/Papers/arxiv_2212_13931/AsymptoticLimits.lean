module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.IntegralIdentities

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High-SNR Asymptotic Limits for Secrecy Outage, Diversity Order, and Ergodic Secrecy Rate

This module proves the small-parameter exponential-integral limit, harmonic-number rational
integral limit, and logarithmic diversity-order limit needed for Sections V–VII of
`arXiv:2212.13931v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Nat Topology

/-- Small-parameter asymptotic expansion of $e^{c \lambda} E_1(c \lambda)$ as $\lambda \to 0^+$:
$e^{c \lambda} E_1(c \lambda) + \gamma + \log(c \lambda) \to 0$ for any $c > 0$. -/
theorem tendsto_exp_mul_expIntegralE1_add_log {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun lam : ℝ ↦
        Real.exp (c * lam) * Real.expIntegralE1 (c * lam) +
          Real.eulerMascheroniConstant + Real.log (c * lam))
      (𝓝[>] 0) (𝓝 0) := by
  have harg : Tendsto (fun lam : ℝ ↦ c * lam) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun lam : ℝ ↦ c * lam) (𝓝[>] 0) (𝓝 (c * 0)) :=
        ((tendsto_const_nhds (x := c)).mul tendsto_id).mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at h0
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact mul_pos hc hlam
  suffices hbase : Tendsto
      (fun u : ℝ ↦
        Real.exp u * Real.expIntegralE1 u + Real.eulerMascheroniConstant + Real.log u)
      (𝓝[>] 0) (𝓝 0) from hbase.comp harg
  have hS : Tendsto (fun u : ℝ ↦ Real.expIntegralSeries (-u)) (𝓝[>] 0) (𝓝 0) := by
    have hc_cont : ContinuousAt (fun u : ℝ ↦ Real.expIntegralSeries (-u)) 0 :=
      (differentiable_expIntegralSeries.continuous.comp continuous_neg).continuousAt
    simpa [Real.expIntegralSeries_zero] using hc_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_sub : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) * (-Real.eulerMascheroniConstant -
      Real.log u - Real.expIntegralSeries (-u))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) * (-Real.eulerMascheroniConstant -
        Real.expIntegralSeries (-u))) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun u : ℝ ↦ (Real.exp u - 1) * (-Real.eulerMascheroniConstant -
          Real.expIntegralSeries (-u))) 0 :=
        ((Real.continuous_exp.sub continuous_const).mul
          (continuous_const.sub (differentiable_expIntegralSeries.continuous.comp
            continuous_neg))).continuousAt
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u : ℝ ↦ ((Real.exp u - 1) / u) * (u * Real.log u)) (𝓝[>] 0) (𝓝 0) := by
      have hslope : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[>] 0) (𝓝 1) := by
        simpa [div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      have hulog : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
        simpa [rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      simpa using hslope.mul hulog
    have hcomb := h1.sub h2
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    field_simp [hu.ne']
    ring
  have hsum := hexp_sub.sub hS
  rw [sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [Real.expIntegralE1_eq_series hu]
  ring

/-- High-SNR rational integral limit for the $K = 1$ OTS asymptotic ESR:
$\int_1^\infty \frac{a^n}{x(x+a)^n}\,dx - (\log a - H_{n-1}) \to 0$ as $a \to +\infty$
for every integer $n \ge 1$. -/
theorem tendsto_integral_Ioi_one_div_mul_add_pow (n : ℕ) (hn : 1 ≤ n) :
    Tendsto
      (fun a : ℝ ↦
        (∫ x in Ioi (1 : ℝ), a ^ n / (x * (x + a) ^ n)) -
          (Real.log a - ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹))
      atTop (𝓝 0) := by
  have heval : ∀ a : ℝ, 0 < a →
      ∫ x in Ioi (1 : ℝ), a ^ n / (x * (x + a) ^ n) =
        Real.log (1 + a) -
          ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹ * (a / (1 + a)) ^ (j + 1) := by
    intro a ha
    let F : ℝ → ℝ := fun x ↦
      Real.log (x / (x + a)) +
        ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹ * (a / (x + a)) ^ (j + 1)
    have hint : IntegrableOn (fun x : ℝ ↦ a ^ n / (x * (x + a) ^ n)) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        a).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hpos : 0 < x + a := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hxa_ge : a ≤ x + a := by linarith
      have hxa_ge_x : x ≤ x + a := by linarith
      have hpow1 : a ^ (n - 1) ≤ (x + a) ^ (n - 1) := pow_le_pow_left₀ ha.le hxa_ge _
      have hpow_eq : (x + a) ^ n = (x + a) ^ (n - 1) * (x + a) := by
        rw [← pow_succ]; congr 1; omega
      have hden : x * (a ^ (n - 1) * x) ≤ x * (x + a) ^ n := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hxa_ge_x (by linarith) (by positivity))
          (by linarith)
      have han_eq : a ^ n = a * a ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [han_eq]
      have hnum_pos : 0 < x * (a ^ (n - 1) * x) := by positivity
      calc a * a ^ (n - 1) / (x * (x + a) ^ n)
          ≤ a * a ^ (n - 1) / (x * (a ^ (n - 1) * x)) :=
            div_le_div_of_nonneg_left (by positivity) hnum_pos hden
        _ = a * x ^ (-2 : ℝ) := by
            have hap : a ^ (n - 1) ≠ 0 := pow_ne_zero _ ha.ne'
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
              Real.rpow_natCast]
            field_simp [hap, (by linarith : x ≠ 0)]
    have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (a ^ n / (x * (x + a) ^ n)) x := by
      intro x (hx : 1 ≤ x)
      have hx0 : x ≠ 0 := by linarith
      have hxa : x + a ≠ 0 := by linarith
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / (t + a)) (a / (x + a) ^ 2) x := by
        have h := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).add_const a) hxa
        refine h.congr_deriv ?_
        field_simp [hxa]; ring
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / (t + a))) (1 / x - 1 / (x + a)) x := by
        have h := hdiv.log (div_pos (by linarith) (by linarith)).ne'
        refine h.congr_deriv ?_
        field_simp [hx0, hxa]; ring
      have hsum : HasDerivAt
          (fun t : ℝ ↦ ∑ j ∈ Finset.range (n - 1),
            ((j + 1 : ℝ))⁻¹ * (a / (t + a)) ^ (j + 1))
          (∑ j ∈ Finset.range (n - 1), -(a ^ (j + 1) / (x + a) ^ (j + 2))) x := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hq : HasDerivAt (fun t : ℝ ↦ a / (t + a)) (-a / (x + a) ^ 2) x := by
          have h := (hasDerivAt_const x a).fun_div ((hasDerivAt_id' x).add_const a) hxa
          refine h.congr_deriv ?_
          field_simp [hxa]
          ring
        have hp := (hq.fun_pow (j + 1)).const_mul ((j + 1 : ℝ))⁻¹
        refine hp.congr_deriv ?_
        have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, div_pow]
        push_cast
        field_simp [hj1, hxa]
        ring
      refine (hlog.add hsum).congr_deriv ?_
      have hpf := inv_mul_add_pow_eq_partial_fraction ha.ne' hx0 hxa n
      have hpf_mul := congrArg (fun u : ℝ ↦ a ^ n * u) hpf
      have hreidx : ∑ j ∈ Finset.Icc 1 n, a ^ n * (1 / (a ^ (n + 1 - j) * (x + a) ^ j)) =
          1 / (x + a) + ∑ j ∈ Finset.range (n - 1), a ^ (j + 1) / (x + a) ^ (j + 2) := by
        have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        congr 1
        · rw [Nat.add_sub_cancel]
          field_simp [pow_ne_zero n ha.ne', hxa]
        · refine Finset.sum_nbij' (fun j ↦ j - 2) (fun r ↦ r + 2)
            (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
            (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
            (fun r _ ↦ by omega)
            (fun j hj ↦ ?_)
          rw [Finset.mem_Icc] at hj
          have hj2 : j - 2 + 2 = j := by omega
          have han_eq : a ^ n = a ^ (j - 2 + 1) * a ^ (n + 1 - j) := by
            rw [← pow_add]; congr 1; omega
          rw [hj2, han_eq]
          field_simp [pow_ne_zero (n + 1 - j) ha.ne', pow_ne_zero j hxa]
      rw [mul_sub, Finset.mul_sum, hreidx] at hpf_mul
      have hleft : a ^ n * (1 / (x * (x + a) ^ n)) = a ^ n / (x * (x + a) ^ n) := by ring
      have hfirst : a ^ n * (1 / (a ^ n * x)) = 1 / x := by
        field_simp [pow_ne_zero n ha.ne', hx0]
      rw [hleft, hfirst] at hpf_mul
      rw [hpf_mul]
      simp only [Finset.sum_neg_distrib]
      ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have hdiv_lim : Tendsto (fun x : ℝ ↦ x / (x + a)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ ↦ (1 + a / x)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
        rw [add_zero, inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
        have hxa : x + a ≠ 0 := by linarith
        field_simp [hx.ne', hxa]
      have hlog_lim : Tendsto (fun x : ℝ ↦ Real.log (x / (x + a))) atTop (𝓝 0) := by
        have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_lim
        rw [Real.log_one] at hl
        exact hl
      have hsum_lim : Tendsto
          (fun x : ℝ ↦ ∑ j ∈ Finset.range (n - 1),
            ((j + 1 : ℝ))⁻¹ * (a / (x + a)) ^ (j + 1)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (n - 1), 0 := by simp
        rw [h0]
        refine tendsto_finsetSum (Finset.range (n - 1)) fun j _ ↦ ?_
        have hq : Tendsto (fun x : ℝ ↦ a / (x + a)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ a tendsto_id)
        simpa using (hq.pow (j + 1)).const_mul ((j + 1 : ℝ))⁻¹
      simpa [F] using hlog_lim.add hsum_lim
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    have hneg_log : -Real.log (1 / (1 + a)) = Real.log (1 + a) := by
      rw [one_div, Real.log_inv, neg_neg]
    dsimp only [F] at hftc
    rw [hftc, zero_sub, neg_add, hneg_log, sub_eq_add_neg]
  have hlog_diff : Tendsto (fun a : ℝ ↦ Real.log (1 + a) - Real.log a) atTop (𝓝 0) := by
    have hratio : Tendsto (fun a : ℝ ↦ (1 + a) / a) atTop (𝓝 1) := by
      have h : Tendsto (fun a : ℝ ↦ 1 + 1 / a) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
      field_simp [ha.ne']
      ring
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
    exact Real.log_div (by linarith) ha.ne'
  have hsum_diff : Tendsto
      (fun a : ℝ ↦
        (∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹) -
          ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ))⁻¹ * (a / (1 + a)) ^ (j + 1))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (n - 1), 0 := by simp
    have hlim : Tendsto
        (fun a : ℝ ↦ ∑ j ∈ Finset.range (n - 1),
          (((j + 1 : ℝ))⁻¹ - ((j + 1 : ℝ))⁻¹ * (a / (1 + a)) ^ (j + 1)))
        atTop (𝓝 0) := by
      rw [h0]
      refine tendsto_finsetSum (Finset.range (n - 1)) fun j _ ↦ ?_
      have hq : Tendsto (fun a : ℝ ↦ a / (1 + a)) atTop (𝓝 1) := by
        have h : Tendsto (fun a : ℝ ↦ (1 / a + 1)⁻¹) atTop (𝓝 (0 + 1)⁻¹) :=
          ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).inv₀ (by norm_num)
        rw [zero_add, inv_one] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
        have h1a : 1 + a ≠ 0 := by linarith
        field_simp [ha.ne', h1a]
      have h1 : Tendsto (fun _ : ℝ ↦ ((j + 1 : ℝ))⁻¹) atTop (𝓝 ((j + 1 : ℝ))⁻¹) :=
        tendsto_const_nhds
      simpa using h1.sub ((hq.pow (j + 1)).const_mul ((j + 1 : ℝ))⁻¹)
    refine hlim.congr fun a ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hcomb := hlog_diff.add hsum_diff
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
  rw [heval a ha]
  ring

/-- Diversity-order limit helper: if $f(\lambda) / \lambda^d \to C > 0$ as $\lambda \to 0^+$, then
$-\frac{\log f(\lambda)}{\log(\lambda^{-1})} \to d$ as $\lambda \to 0^+$. -/
theorem tendsto_neg_log_div_log_inv {f : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hf : Tendsto (fun lam : ℝ ↦ f lam / lam ^ d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun lam : ℝ ↦ -Real.log (f lam) / Real.log (lam⁻¹)) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
  have hlogC : Tendsto (fun lam : ℝ ↦ Real.log (f lam / lam ^ d)) (𝓝[>] 0) (𝓝 (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp hf
  have hlog_inv : Tendsto (fun lam : ℝ ↦ Real.log (lam⁻¹)) (𝓝[>] 0) atTop := by
    simp_rw [Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hratio : Tendsto (fun lam : ℝ ↦ Real.log (f lam / lam ^ d) / Real.log (lam⁻¹))
      (𝓝[>] 0) (𝓝 0) :=
    hlogC.div_atTop hlog_inv
  have hcomb : Tendsto (fun lam : ℝ ↦ (d : ℝ) - Real.log (f lam / lam ^ d) / Real.log (lam⁻¹))
      (𝓝[>] 0) (𝓝 ((d : ℝ) - 0)) :=
    tendsto_const_nhds.sub hratio
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  have hpos_ev : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < f lam / lam ^ d :=
    hf.eventually (Ioi_mem_nhds hC)
  have hlt1_ev : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam < 1 :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.2
  filter_upwards [self_mem_nhdsWithin, hpos_ev, hlt1_ev] with lam (hlam : 0 < lam) hq hlt1
  have hpow_pos : 0 < lam ^ d := pow_pos hlam d
  have hf_pos : 0 < f lam := (div_pos_iff_of_pos_right hpow_pos).mp hq
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_neg hlam hlt1).ne
  rw [Real.log_div hf_pos.ne' hpow_pos.ne', Real.log_pow, Real.log_inv]
  field_simp [hlog_ne]
  ring

end Papers.arxiv_2212_13931
