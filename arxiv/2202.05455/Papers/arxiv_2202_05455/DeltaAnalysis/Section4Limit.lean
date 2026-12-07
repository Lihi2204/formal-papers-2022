module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05455.DeltaAnalysis.SingularityExpansion

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4 Lambert-Series Limit and Mellin $s = 2$ Pole Verification

This module establishes the exact left-hand limit `section4_lambert_constant_limit` as $v \to 1^-$
of `((1 - v^2)^2 / ((v + 2) v (2v + 1))) ∑_{k ≥ 1} k q^{3k} / (1 - q^k)` and the counterexample
`section4_intermediate_expansion_counterexample`, proving that the limit equals
`π^2 / 6 - 5 / 4 ≠ 0` (`arXiv:2202.05455v2`, Section 4).

## Main declarations

* `Papers.arxiv_2202_05455.section4_lambert_constant_limit`.
* `Papers.arxiv_2202_05455.section4_intermediate_expansion_counterexample`.

## Source correspondence

Section 4 (`\section{Asymptotics}`) of Helmut Prodinger, "Deepest nodes in marked ordered trees",
`arXiv:2202.05455v2`.

## Formalization Notes

In Section 4 (`\section{Asymptotics}`), the Mellin transform
$\Gamma(s)\zeta(s-1)(\zeta(s) - 1 - 2^{-s}) w^{-s}$ has a simple pole at $s = 2$ with residue
$(\pi^2 / 6 - 5 / 4) w^{-2}$, which was omitted when shifting the contour from $\Re s = 3/2$
rather than $\Re s > 2$. This residue shifts the constant term at $v = 1$ from $0$ to
$\pi^2 / 6 - 5 / 4 \ne 0$ (`section4_lambert_constant_limit`), while leaving the $(1 - v)^1$
singular term $-\frac{1}{3}(1 - v)$ unchanged.
-/

public section

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory Metric Real
open scoped Topology Asymptotics

namespace Papers.arxiv_2202_05455

/-- Left-hand limit as `v → 1⁻` of the simplified Lambert-series prefactor product
`((1 - v^2)^2 / ((v + 2) v (2v + 1))) ∑_{k ≥ 1} k q(v)^{3k} / (1 - q(v)^k)`, evaluating to
`π^2 / 6 - 5 / 4 ≠ 0`, together with nonvanishing of `π^2 / 6 - 5 / 4` and `π^2 / 6 - 49 / 36`. -/
theorem section4_lambert_constant_limit :
    Filter.Tendsto
      (fun v : ℝ ↦ ((1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1))) *
        ∑' k : ℕ, ((k + 1 : ℝ) * (v * (v + 2) / (2 * v + 1)) ^ (3 * (k + 1)) /
          (1 - (v * (v + 2) / (2 * v + 1)) ^ (k + 1))))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi ^ 2 / 6 - 5 / 4)) ∧
    Real.pi ^ 2 / 6 - 5 / 4 ≠ 0 ∧
    Real.pi ^ 2 / 6 - 49 / 36 ≠ 0 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hne1 : Real.pi ^ 2 / 6 - 5 / 4 ≠ 0 := by nlinarith
  have hne2 : Real.pi ^ 2 / 6 - 49 / 36 ≠ 0 := by nlinarith
  refine ⟨?_, hne1, hne2⟩
  obtain ⟨C_trap, htrap⟩ := trapezoidal_lambert_bound
  have htrap_nn : 0 ≤ C_trap := by
    have h1 := htrap (w := (1 : ℂ)) one_ne_zero (by norm_num)
    exact (norm_nonneg _).trans h1
  let P_r : ℝ → ℝ := fun v ↦ (1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1))
  let q_r : ℝ → ℝ := fun v ↦ v * (v + 2) / (2 * v + 1)
  let S_q4 : ℝ → ℝ := fun v ↦
    ∑' k : ℕ, (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) / (1 - q_r v ^ (k + 1))
  let w_r : ℝ → ℝ := fun v ↦ -Real.log (q_r v)
  let R_trap : ℝ → ℝ := fun v ↦
    S_q4 v - (c₀_exact / w_r v ^ 2 - 1 / (2 * w_r v))
  let G_r : ℝ → ℝ := fun v ↦
    c₀_exact * (P_r v / w_r v ^ 2) - (1 / 2 : ℝ) * (P_r v / w_r v) +
      P_r v * R_trap v +
      (2 * v + 1) * q_r v ^ 3 / ((v + 2) * v * (1 + q_r v + q_r v ^ 2) ^ 2)
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have h_prop : ∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (0 < q_r v ∧ q_r v < 1 ∧ 0 < w_r v ∧ 0 ≤ P_r v) ∧
      |R_trap v| ≤ C_trap ∧
      P_r v * ∑' k : ℕ, ((k + 1 : ℝ) * q_r v ^ (3 * (k + 1)) / (1 - q_r v ^ (k + 1))) =
        G_r v := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hv1 : v < 1 := hv.2
    have h1mv : 0 < 1 - v := by linarith
    have hv2 : 0 < v + 2 := by linarith
    have h2v1 : 0 < 2 * v + 1 := by linarith
    have hq_pos : 0 < q_r v := by dsimp only [q_r]; positivity
    have h1mq_eq : 1 - q_r v = (1 - v ^ 2) / (2 * v + 1) := by
      dsimp only [q_r]
      field_simp [h2v1.ne']
      ring
    have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
    have h1mq_pos : 0 < 1 - q_r v := by rw [h1mq_eq]; positivity
    have hq_lt1 : q_r v < 1 := by linarith
    have hw_pos : 0 < w_r v := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
    have hP_nn : 0 ≤ P_r v := by dsimp only [P_r]; positivity
    have hq3_lt1 : q_r v ^ 3 < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by norm_num)
    have hsum3 : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * (q_r v ^ 3) ^ (k + 1))
        (q_r v ^ 3 / (1 - q_r v ^ 3) ^ 2) :=
      hasSum_succ_mul_geometric (pow_nonneg hq_pos.le 3) hq3_lt1
    have hsum4 : Summable (fun k : ℕ ↦
        (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) / (1 - q_r v ^ (k + 1))) := by
      have hq4_lt1 : q_r v ^ 4 < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by norm_num)
      have hs := (hasSum_succ_mul_geometric (pow_nonneg hq_pos.le 4) hq4_lt1).summable
      have hs1 := hs.mul_left (1 / (1 - q_r v))
      refine hs1.of_norm_bounded fun k ↦ ?_
      have hden_ge : 1 - q_r v ≤ 1 - q_r v ^ (k + 1) := by
        have hp : q_r v ^ (k + 1) ≤ q_r v :=
          pow_le_of_le_one hq_pos.le hq_lt1.le (Nat.succ_ne_zero k)
        linarith
      have hdenk_pos : 0 < 1 - q_r v ^ (k + 1) := by linarith
      have hnumk_nn : 0 ≤ (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) :=
        mul_nonneg (by positivity) (pow_nonneg hq_pos.le _)
      have hterm_nn : 0 ≤ (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) / (1 - q_r v ^ (k + 1)) :=
        div_nonneg hnumk_nn hdenk_pos.le
      rw [Real.norm_of_nonneg hterm_nn]
      calc (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) / (1 - q_r v ^ (k + 1))
          ≤ ((k + 1 : ℝ) * q_r v ^ (4 * (k + 1))) / (1 - q_r v) :=
            div_le_div_of_nonneg_left hnumk_nn h1mq_pos hden_ge
        _ = (1 / (1 - q_r v)) * ((k + 1 : ℝ) * (q_r v ^ 4) ^ (k + 1)) := by
            rw [← pow_mul]
            ring
    have hterm_eq : (fun k : ℕ ↦
        (k + 1 : ℝ) * q_r v ^ (3 * (k + 1)) / (1 - q_r v ^ (k + 1))) =
        fun k : ℕ ↦ (k + 1 : ℝ) * q_r v ^ (4 * (k + 1)) / (1 - q_r v ^ (k + 1)) +
          (k + 1 : ℝ) * (q_r v ^ 3) ^ (k + 1) := by
      ext k
      have hden0 : 1 - q_r v ^ (k + 1) ≠ 0 := by
        have hp : q_r v ^ (k + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero k)
        linarith
      rw [← pow_mul]
      field_simp [hden0]
      ring
    have htsum_split : (∑' k : ℕ, (k + 1 : ℝ) * q_r v ^ (3 * (k + 1)) /
        (1 - q_r v ^ (k + 1))) = S_q4 v + q_r v ^ 3 / (1 - q_r v ^ 3) ^ 2 := by
      rw [hterm_eq, hsum4.tsum_add hsum3.summable, hsum3.tsum_eq]
    have hP_q3 : P_r v * (q_r v ^ 3 / (1 - q_r v ^ 3) ^ 2) =
        (2 * v + 1) * q_r v ^ 3 / ((v + 2) * v * (1 + q_r v + q_r v ^ 2) ^ 2) := by
      have h1mq3 : 1 - q_r v ^ 3 = ((1 - v ^ 2) / (2 * v + 1)) * (1 + q_r v + q_r v ^ 2) := by
        calc 1 - q_r v ^ 3 = (1 - q_r v) * (1 + q_r v + q_r v ^ 2) := by ring
          _ = ((1 - v ^ 2) / (2 * v + 1)) * (1 + q_r v + q_r v ^ 2) := by rw [h1mq_eq]
      have h1mq3_ne : 1 - q_r v ^ 3 ≠ 0 := by linarith
      dsimp only [P_r]
      rw [h1mq3]
      have h1mv2_ne : 1 - v ^ 2 ≠ 0 := h1mv2.ne'
      have hqpoly_ne : 1 + q_r v + q_r v ^ 2 ≠ 0 :=
        ne_of_gt (add_pos (add_pos zero_lt_one hq_pos) (sq_pos_of_pos hq_pos))
      field_simp [hv0.ne', hv2.ne', h2v1.ne', h1mv2_ne, hqpoly_ne]
    have hR_bd : |R_trap v| ≤ C_trap := by
      let wc : ℂ := (w_r v : ℂ)
      have hwc_ne : wc ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      have hwc_sec : (1 / 4 : ℝ) * ‖wc‖ ≤ wc.re := by
        dsimp only [wc]
        rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le, Complex.ofReal_re]
        linarith
      have htrap_c := htrap hwc_ne hwc_sec
      have hexp_w : Complex.exp (-wc) = (q_r v : ℂ) := by
        dsimp only [wc, w_r]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, neg_neg, Real.exp_log hq_pos]
      have hsum_c : (∑' k : ℕ, ((k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * wc) /
          (1 - Complex.exp (-(k + 1 : ℂ) * wc)))) = (S_q4 v : ℂ) := by
        dsimp only [S_q4]
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun k ↦ ?_
        have h1 : Complex.exp (-4 * (k + 1 : ℂ) * wc) = (q_r v : ℂ) ^ (4 * (k + 1)) := by
          rw [show -4 * (k + 1 : ℂ) * wc = ((4 * (k + 1) : ℕ) : ℂ) * (-wc) by push_cast; ring,
            Complex.exp_nat_mul, hexp_w]
        have h2 : Complex.exp (-(k + 1 : ℂ) * wc) = (q_r v : ℂ) ^ (k + 1) := by
          rw [show -(k + 1 : ℂ) * wc = ((k + 1 : ℕ) : ℂ) * (-wc) by push_cast; ring,
            Complex.exp_nat_mul, hexp_w]
        rw [h1, h2]
        push_cast
        ring
      have hdiff_c : (∑' k : ℕ, ((k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * wc) /
          (1 - Complex.exp (-(k + 1 : ℂ) * wc)))) -
          ((c₀_exact : ℂ) / wc ^ 2 - 1 / (2 * wc)) = (R_trap v : ℂ) := by
        rw [hsum_c]
        dsimp only [R_trap, wc]
        push_cast
        ring
      rwa [hdiff_c, Complex.norm_real, Real.norm_eq_abs] at htrap_c
    have hG_eq : P_r v * ∑' k : ℕ, ((k + 1 : ℝ) * q_r v ^ (3 * (k + 1)) /
        (1 - q_r v ^ (k + 1))) = G_r v := by
      rw [htsum_split, mul_add, hP_q3]
      have hSq4 : S_q4 v = c₀_exact / w_r v ^ 2 - 1 / (2 * w_r v) + R_trap v := by
        dsimp only [R_trap]
        ring
      rw [hSq4]
      dsimp only [G_r]
      ring
    exact ⟨⟨hq_pos, hq_lt1, hw_pos, hP_nn⟩, hR_bd, hG_eq⟩
  have h_ev_eq : (fun v : ℝ ↦ P_r v *
      ∑' k : ℕ, ((k + 1 : ℝ) * q_r v ^ (3 * (k + 1)) / (1 - q_r v ^ (k + 1)))) =ᶠ[𝓝[<] (1 : ℝ)]
      G_r :=
    Filter.eventuallyEq_of_mem hIoo fun v hv ↦ (h_prop v hv).2.2
  rw [tendsto_congr' h_ev_eq]
  have hq_cont1 : ContinuousAt q_r 1 := by
    dsimp only [q_r]
    fun_prop (disch := norm_num)
  have hq_val1 : q_r 1 = 1 := by norm_num [q_r]
  have hq_lim : Tendsto q_r (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    (hq_val1 ▸ hq_cont1.tendsto).mono_left nhdsWithin_le_nhds
  have hP_cont1 : ContinuousAt P_r 1 := by
    dsimp only [P_r]
    fun_prop (disch := norm_num)
  have hP_val1 : P_r 1 = 0 := by norm_num [P_r]
  have hP_lim : Tendsto P_r (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (hP_val1 ▸ hP_cont1.tendsto).mono_left nhdsWithin_le_nhds
  have hw_lim : Tendsto w_r (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hlog1 : ContinuousAt (fun x : ℝ ↦ -Real.log x) 1 := by fun_prop (disch := norm_num)
    have h0 : (-Real.log 1 : ℝ) = 0 := by simp
    exact (h0 ▸ hlog1.tendsto).comp hq_lim
  have hratio_lim : Tendsto (fun v : ℝ ↦ P_r v / w_r v ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ ↦ (2 * v + 1) / ((v + 2) * v)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun v : ℝ ↦ (2 * v + 1) / ((v + 2) * v)) 1 := by
        fun_prop (disch := norm_num)
      have hv1 : ((2 * (1 : ℝ) + 1) / (((1 : ℝ) + 2) * (1 : ℝ))) = 1 := by norm_num
      exact (hv1 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v : ℝ ↦ (1 - q_r v) / w_r v) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
        have hlog := hsub.log (by norm_num)
        convert hlog.neg using 1
        ring
      have hslope : Tendsto (fun x : ℝ ↦ (-Real.log (1 - x)) / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have hs := hd.tendsto_slope_zero
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [div_eq_inv_mul]
      have h1mq_lim : Tendsto (fun v : ℝ ↦ 1 - q_r v) (𝓝[<] (1 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by convert tendsto_const_nhds.sub hq_lim using 1; simp, ?_⟩
        filter_upwards [hIoo] with v hv
        exact (sub_pos.mpr (h_prop v hv).1.2.1).ne'
      have hinv := (hslope.comp h1mq_lim).inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [hIoo] with v hv
      have h1mq0 : 1 - q_r v ≠ 0 := (sub_pos.mpr (h_prop v hv).1.2.1).ne'
      have hw0 : w_r v ≠ 0 := (h_prop v hv).1.2.2.1.ne'
      dsimp only [Function.comp_def, w_r]
      rw [show 1 - (1 - q_r v) = q_r v by ring]
      field_simp [h1mq0, hw0]
    have hprod := h1.mul (h2.pow 2)
    rw [one_mul, one_pow] at hprod
    refine hprod.congr' ?_
    filter_upwards [hIoo] with v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hv2 : v + 2 ≠ 0 := by linarith [hv.1]
    have h2v1 : 2 * v + 1 ≠ 0 := by linarith [hv.1]
    have hw0 : w_r v ≠ 0 := (h_prop v hv).1.2.2.1.ne'
    dsimp only [P_r, q_r]
    have h1mq_eq : 1 - v * (v + 2) / (2 * v + 1) = (1 - v ^ 2) / (2 * v + 1) := by
      rw [one_sub_div h2v1]
      ring
    rw [h1mq_eq]
    field_simp [hv0, hv2, h2v1, hw0]
  have ht1_lim : Tendsto (fun v : ℝ ↦ c₀_exact * (P_r v / w_r v ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 c₀_exact) := by
    simpa using hratio_lim.const_mul c₀_exact
  have ht2_lim : Tendsto (fun v : ℝ ↦ (1 / 2 : ℝ) * (P_r v / w_r v))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hprod := (hratio_lim.mul hw_lim).const_mul (1 / 2 : ℝ)
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hIoo] with v hv
    have hw0 : w_r v ≠ 0 := (h_prop v hv).1.2.2.1.ne'
    field_simp [hw0]
  have ht3_lim : Tendsto (fun v : ℝ ↦ P_r v * R_trap v) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun v : ℝ ↦ P_r v * C_trap) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hP_lim.mul_const C_trap
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [hIoo] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_prop v hv).1.2.2.2]
    exact mul_le_mul_of_nonneg_left (h_prop v hv).2.1 (h_prop v hv).1.2.2.2
  have ht4_lim : Tendsto
      (fun v : ℝ ↦ (2 * v + 1) * q_r v ^ 3 / ((v + 2) * v * (1 + q_r v + q_r v ^ 2) ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 9 : ℝ)) := by
    have hnum : Tendsto (fun v : ℝ ↦ (2 * v + 1) * q_r v ^ 3) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
      have h2v : Tendsto (fun v : ℝ ↦ 2 * v + 1) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
        have hc : ContinuousAt (fun v : ℝ ↦ 2 * v + 1) 1 := by fun_prop
        convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
        norm_num
      convert h2v.mul (hq_lim.pow 3) using 1
      norm_num
    have hden : Tendsto (fun v : ℝ ↦ (v + 2) * v * (1 + q_r v + q_r v ^ 2) ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 27) := by
      have hv2 : Tendsto (fun v : ℝ ↦ (v + 2) * v) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
        have hc : ContinuousAt (fun v : ℝ ↦ (v + 2) * v) 1 := by fun_prop
        convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
        norm_num
      have hpoly : Tendsto (fun v : ℝ ↦ (1 + q_r v + q_r v ^ 2) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 9) := by
        have h1 : Tendsto (fun v : ℝ ↦ 1 + q_r v + q_r v ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
          convert (tendsto_const_nhds.add hq_lim).add (hq_lim.pow 2) using 1
          norm_num
        convert h1.pow 2 using 1
        norm_num
      convert hv2.mul hpoly using 1
      norm_num
    have hdiv := hnum.div hden (by norm_num)
    rwa [show (3 : ℝ) / 27 = 1 / 9 by norm_num] at hdiv
  have hG_lim := ((ht1_lim.sub ht2_lim).add ht3_lim).add ht4_lim
  rwa [sub_zero, add_zero, c₀_exact_def,
    show Real.pi ^ 2 / 6 - 49 / 36 + 1 / 9 = Real.pi ^ 2 / 6 - 5 / 4 by ring] at hG_lim

/-- Counterexample to a zero constant term at `v = 1⁻` for the simplified Lambert-series prefactor
product: the left-hand limit as `v → 1⁻` is not `0`. -/
theorem section4_intermediate_expansion_counterexample :
    ¬ Filter.Tendsto
      (fun v : ℝ ↦ ((1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1))) *
        ∑' k : ℕ, ((k + 1 : ℝ) * (v * (v + 2) / (2 * v + 1)) ^ (3 * (k + 1)) /
          (1 - (v * (v + 2) / (2 * v + 1)) ^ (k + 1))))
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  intro h0
  obtain ⟨hlim, hne, _⟩ := section4_lambert_constant_limit
  exact hne (tendsto_nhds_unique hlim h0)

end Papers.arxiv_2202_05455
