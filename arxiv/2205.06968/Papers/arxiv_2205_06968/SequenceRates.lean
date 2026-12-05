module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Power-Sum Inequalities and Chung's Sequence Rate Lemma

This module formalizes the deterministic power-sum integral-test inequalities and Chung's
polynomial contraction-perturbation sequence rate lemma used in the regret and convergence rate
analyses of repeated games with lossy bandit feedback, proved under standard Lean axioms:

* Power-sum integral-test inequalities on `Finset.Icc 1 K` for polynomial exploration radii and
  inverse-square variance terms.
* Chung's polynomial contraction-perturbation lemma (1-indexed harmonic and subharmonic cases)
  with both explicit `o(k ^ (-q))` remainder and `=O[atTop]` rate formulations.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter
open scoped Topology Asymptotics

/-! ### Power-Sum Integral-Test Inequalities -/

/-- General integral-test upper bound for `∑_{k=1}^K k ^ (-r)` when `0 ≤ r < 1`. -/
private lemma sum_Icc_rpow_neg_le_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-r) ≤ 1 + (K : ℝ) ^ (1 - r) / (1 - r) := by
  have hsplit : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-r) =
      1 + ∑ i ∈ Finset.Ico 1 K, ((i + 1 : ℕ) : ℝ) ^ (-r) := by
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm]
      ring
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-r)) (Set.Icc ((1 : ℕ) : ℝ) (K : ℝ)) := by
    intro x hx y _ hxy
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx1) hxy (neg_nonpos.mpr hr0)
  have hsum_int :
      ∑ i ∈ Finset.Ico 1 K, ((i + 1 : ℕ) : ℝ) ^ (-r) ≤
        ∫ x in (1 : ℝ)..(K : ℝ), x ^ (-r) := by
    simpa using hanti.sum_le_integral_Ico hK
  have hint :
      ∫ x in (1 : ℝ)..(K : ℝ), x ^ (-r) = ((K : ℝ) ^ (1 - r) - 1) / (1 - r) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have h1 : (1 : ℝ) ^ (-r + 1) = 1 := Real.one_rpow _
    have hexp : -r + 1 = 1 - r := by ring
    rw [h1, hexp]
  have h1r_pos : 0 < 1 - r := by linarith
  have hdiv_le : ((K : ℝ) ^ (1 - r) - 1) / (1 - r) ≤ (K : ℝ) ^ (1 - r) / (1 - r) := by
    exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
  linarith

/-- Integral-test bound `∑_{k=1}^K k ^ (-c) ≤ 1 + K ^ (1 - c) / (1 - c)` for `0 < c < 1` and
`K ≥ 1`. -/
theorem sum_Icc_rpow_neg_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-c) ≤ 1 + (K : ℝ) ^ (1 - c) / (1 - c) :=
  sum_Icc_rpow_neg_le_of_nonneg hc0.le hc1 hK

/-- Scaled integral-test bound `∑_{k=1}^K δ₁ k ^ (-c) ≤ δ₁ + (δ₁ / (1 - c)) K ^ (1 - c)` for
`0 < c < 1`, `δ₁ ≥ 0`, and `K ≥ 1`. -/
theorem sum_Icc_mul_rpow_neg_le {c δ₁ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ₁ : 0 ≤ δ₁)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, δ₁ * (k : ℝ) ^ (-c) ≤
      δ₁ + δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) := by
  rw [← Finset.mul_sum]
  calc
    δ₁ * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-c)
      ≤ δ₁ * (1 + (K : ℝ) ^ (1 - c) / (1 - c)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hc0 hc1 hK) hδ₁
    _ = δ₁ + δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) := by ring

/-- Integral-test bound for the inverse-square exploration variance sum with `rpow (-2)` when
`b < 1`, `0 < c < b / 2`, and `δ₁ > 0`. -/
theorem sum_Icc_rpow_two_mul_sub_le {b c δ₁ : ℝ} (hb1 : b < 1) (hc0 : 0 < c)
    (hcb : c < b / 2) (hδ₁ : 0 < δ₁) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (δ₁ * (k : ℝ) ^ (-c)) ^ (-2 : ℝ) * (k : ℝ) ^ (-b) ≤
      1 / δ₁ ^ 2 + (K : ℝ) ^ (1 - b + 2 * c) / ((1 - b + 2 * c) * δ₁ ^ 2) := by
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (δ₁ * (k : ℝ) ^ (-c)) ^ (-2 : ℝ) * (k : ℝ) ^ (-b) =
        (1 / δ₁ ^ 2) * (k : ℝ) ^ (-(b - 2 * c)) := by
    intro k hk
    have hk_pos : 0 < (k : ℝ) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    rw [Real.mul_rpow hδ₁.le (Real.rpow_nonneg hk_pos.le (-c)),
      ← Real.rpow_mul hk_pos.le]
    have hδ_rpow : δ₁ ^ (-2 : ℝ) = 1 / δ₁ ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ₁.le,
        Real.rpow_natCast, one_div]
    rw [hδ_rpow, mul_assoc, ← Real.rpow_add hk_pos]
    congr 1
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hr0 : 0 ≤ b - 2 * c := by linarith
  have hr1 : b - 2 * c < 1 := by linarith
  have hbase := sum_Icc_rpow_neg_le_of_nonneg hr0 hr1 hK
  have hexp : 1 - (b - 2 * c) = 1 - b + 2 * c := by ring
  rw [hexp] at hbase
  calc
    1 / δ₁ ^ 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(b - 2 * c))
      ≤ 1 / δ₁ ^ 2 * (1 + (K : ℝ) ^ (1 - b + 2 * c) / (1 - b + 2 * c)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 1 / δ₁ ^ 2 + (K : ℝ) ^ (1 - b + 2 * c) / ((1 - b + 2 * c) * δ₁ ^ 2) := by
        field_simp [hδ₁.ne', (show (1 - b + 2 * c) ≠ 0 by linarith)]

/-- Algebraic-square (`(x ^ 2)⁻¹`) companion to `sum_Icc_rpow_two_mul_sub_le`. -/
theorem sum_Icc_inv_sq_mul_rpow_neg_le {b c δ₁ : ℝ} (hb1 : b < 1) (hc0 : 0 < c)
    (hcb : c < b / 2) (hδ₁ : 0 < δ₁) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((δ₁ * (k : ℝ) ^ (-c)) ^ 2)⁻¹ * (k : ℝ) ^ (-b) ≤
      1 / δ₁ ^ 2 + (K : ℝ) ^ (1 - b + 2 * c) / ((1 - b + 2 * c) * δ₁ ^ 2) := by
  have hcongr :
      ∑ k ∈ Finset.Icc 1 K, ((δ₁ * (k : ℝ) ^ (-c)) ^ 2)⁻¹ * (k : ℝ) ^ (-b) =
        ∑ k ∈ Finset.Icc 1 K, (δ₁ * (k : ℝ) ^ (-c)) ^ (-2 : ℝ) * (k : ℝ) ^ (-b) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < (k : ℝ) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    have hpos : 0 ≤ δ₁ * (k : ℝ) ^ (-c) := mul_nonneg hδ₁.le (Real.rpow_nonneg hk_pos.le _)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos, Real.rpow_natCast]
  rw [hcongr]
  exact sum_Icc_rpow_two_mul_sub_le hb1 hc0 hcb hδ₁ hK

/-- Ratio (`k ^ (-b) / δ_k ^ 2`) companion to `sum_Icc_rpow_two_mul_sub_le`. -/
theorem sum_Icc_rpow_neg_div_sq_le {b c δ₁ : ℝ} (hb1 : b < 1) (hc0 : 0 < c)
    (hcb : c < b / 2) (hδ₁ : 0 < δ₁) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-b) / (δ₁ * (k : ℝ) ^ (-c)) ^ 2 ≤
      1 / δ₁ ^ 2 + (K : ℝ) ^ (1 - b + 2 * c) / ((1 - b + 2 * c) * δ₁ ^ 2) := by
  have hcongr :
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-b) / (δ₁ * (k : ℝ) ^ (-c)) ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, ((δ₁ * (k : ℝ) ^ (-c)) ^ 2)⁻¹ * (k : ℝ) ^ (-b) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_inv_mul]
  rw [hcongr]
  exact sum_Icc_inv_sq_mul_rpow_neg_le hb1 hc0 hcb hδ₁ hK

/-! ### Chung's Contraction-Perturbation Sequence Rate Lemma -/

/-- Rate denominator `R` in Chung's polynomial recurrence lemma: `P` when `p < 1` and `P - q`
when `p = 1`. -/
noncomputable def chungDenom (p P q : ℝ) : ℝ :=
  if p < 1 then P else P - q

/-- Unapplied definitional unfolding of `chungDenom`. -/
theorem chungDenom_def : chungDenom = fun p P q ↦ if p < 1 then P else P - q := by
  rfl

/-- Pointwise evaluation of `chungDenom`. -/
@[simp, grind =]
theorem chungDenom_apply (p P q : ℝ) :
    chungDenom p P q = if p < 1 then P else P - q := by
  rfl

/-- Positivity of `chungDenom p P q` when `p ≤ 1`, `P > 0`, and `p = 1 → q < P`. -/
theorem chungDenom_pos {p P q : ℝ} (hp1 : p ≤ 1) (hP : 0 < P) (hPq : p = 1 → q < P) :
    0 < chungDenom p P q := by
  rw [chungDenom_apply]
  split_ifs with hp_lt
  · exact hP
  · have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hp_lt)
    linarith [hPq hp_eq]

/-- Local first-order upper bound `(1 + t) ^ q ≤ 1 + (q + 1) * t` for small `t > 0`. -/
private lemma eventually_rpow_one_add_le (q : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 + t) ^ q ≤ 1 + (q + 1) * t := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q) q 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hr := hadd.rpow_const (p := q) (Or.inl (by norm_num))
    convert hr using 1
    simp
  have hslope := hderiv.tendsto_slope_zero_right
  have hlt : q < q + 1 := by linarith
  filter_upwards [self_mem_nhdsWithin, hslope.eventually (gt_mem_nhds hlt)] with t ht hst
  have ht_pos : 0 < t := ht
  simp only [zero_add, add_zero, Real.one_rpow, smul_eq_mul] at hst
  have hmul := mul_lt_mul_of_pos_left hst ht_pos
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
  linarith

/-- Subharmonic (`0 < p < 1`) case of Chung's sequence bound: `max 0 (k ^ q * x k - Q / P) → 0`. -/
private lemma tendsto_excess_subharmonic {x : ℕ → ℝ} {p q P Q : ℝ}
    (hp0 : 0 < p) (hp_lt : p < 1) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ x k * (1 - P / (k : ℝ) ^ p) + Q / (k : ℝ) ^ (p + q)) :
    Tendsto (fun n : ℕ ↦ max 0 (((n + 1 : ℕ) : ℝ) ^ q * x (n + 1) - Q / P)) atTop (𝓝 0) := by
  let C : ℝ := Q / P
  have hC_pos : 0 < C := div_pos hQ hP
  let y : ℕ → ℝ := fun n ↦ max 0 (((n + 1 : ℕ) : ℝ) ^ q * x (n + 1) - C)
  let α : ℕ → ℝ := ProbabilityTheory.polyStepSize (P / 2) 1 p
  have hα_nn : ∀ n, 0 ≤ α n :=
    ProbabilityTheory.polyStepSize_nonneg (by positivity) zero_lt_one
  have hα_ns : ¬ Summable α := by
    rw [ProbabilityTheory.summable_polyStepSize_iff (by positivity) zero_lt_one]
    linarith
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hs_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp htop,
        Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity⟩
  have hev_rpow := hs_tendsto.eventually (eventually_rpow_one_add_le q)
  have hp_sub_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (p - 1)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).comp htop).congr fun n ↦ ?_
    dsimp
    congr 1
    ring
  have hp_tendsto : Tendsto (fun n : ℕ ↦ P / ((n : ℝ) + 1) ^ p) atTop (𝓝 0) := by
    have hm := ((tendsto_rpow_neg_atTop hp0).comp htop).const_mul P
    rw [mul_zero] at hm
    refine hm.congr fun n ↦ ?_
    dsimp
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hα_le : ∀ᶠ n : ℕ in atTop, α n ≤ 1 := by
    have hα_z : Tendsto α atTop (𝓝 0) := by
      have hm := hp_tendsto.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hm
      refine hm.congr fun n ↦ ?_
      simp only [α, ProbabilityTheory.polyStepSize_apply]
      ring
    filter_upwards [hα_z.eventually (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  let β : ℕ → ℝ := fun n ↦ (2 * (q + 1) * C / P) * ((n : ℝ) + 1) ^ (p - 1)
  have hβ_tendsto : Tendsto β atTop (𝓝 0) := by
    simpa [β, mul_zero] using hp_sub_tendsto.const_mul (2 * (q + 1) * C / P)
  refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation
    (fun _ ↦ le_max_left 0 _) hα_nn (fun _ ↦ le_rfl) hα_ns hα_le hβ_tendsto summable_zero ?_
  have hev_P : ∀ᶠ n : ℕ in atTop, P / ((n : ℝ) + 1) ^ p ≤ 1 := by
    filter_upwards [hp_tendsto.eventually (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  have hev_small : ∀ᶠ n : ℕ in atTop, (q + 1) * ((n : ℝ) + 1) ^ (p - 1) ≤ P / 2 := by
    have hz : Tendsto (fun n : ℕ ↦ (q + 1) * ((n : ℝ) + 1) ^ (p - 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using hp_sub_tendsto.const_mul (q + 1)
    filter_upwards [hz.eventually (gt_mem_nhds (half_pos hP))] with n hn using hn.le
  filter_upwards [hev_rpow, hev_P, hev_small] with n h1q hP_le hq_le
  have hk_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hk_pos : 0 < (n : ℝ) + 1 := by positivity
  have hk2_pos : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  have hratio : ((n + 2 : ℕ) : ℝ) ^ q = ((n : ℝ) + 1) ^ q * (1 + ((n : ℝ) + 1)⁻¹) ^ q := by
    have hsplit : ((n + 2 : ℕ) : ℝ) = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
      push_cast; field_simp [hk_pos.ne']; ring
    rw [hsplit, Real.mul_rpow hk_pos.le (by positivity)]
  have hx_le : x (n + 1) ≤ (C + y n) / ((n : ℝ) + 1) ^ q := by
    have hy_ge : ((n + 1 : ℕ) : ℝ) ^ q * x (n + 1) - C ≤ y n := le_max_right 0 _
    rw [hk_cast] at hy_ge
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos q)]
    linarith
  have h1P_nn : 0 ≤ 1 - P / ((n : ℝ) + 1) ^ p := sub_nonneg.mpr hP_le
  have hstep1 : x (n + 2) ≤
      ((C + y n) / ((n : ℝ) + 1) ^ q) * (1 - P / ((n : ℝ) + 1) ^ p) +
        Q / ((n : ℝ) + 1) ^ (p + q) := by
    have hr := hrec (n + 1) (by omega)
    rw [hk_cast] at hr
    exact hr.trans (add_le_add_left (mul_le_mul_of_nonneg_right hx_le h1P_nn) _)
  have hmul_step := mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg hk2_pos.le q)
  have halg : ((n + 2 : ℕ) : ℝ) ^ q *
      (((C + y n) / ((n : ℝ) + 1) ^ q) * (1 - P / ((n : ℝ) + 1) ^ p) +
        Q / ((n : ℝ) + 1) ^ (p + q)) =
      (1 + ((n : ℝ) + 1)⁻¹) ^ q * (1 - P / ((n : ℝ) + 1) ^ p) * y n +
        (1 + ((n : ℝ) + 1)⁻¹) ^ q * C := by
    rw [hratio, Real.rpow_add hk_pos p q]
    have hCP : C * P = Q := div_mul_cancel₀ Q hP.ne'
    have hq_ne : (((n : ℝ) + 1) ^ q) ≠ 0 := (Real.rpow_pos_of_pos hk_pos q).ne'
    have hp_ne : (((n : ℝ) + 1) ^ p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
    field_simp [hq_ne, hp_ne]
    rw [← hCP]
    ring
  have hcoeff_le :
      (1 + ((n : ℝ) + 1)⁻¹) ^ q * (1 - P / ((n : ℝ) + 1) ^ p) ≤ 1 - α n := by
    have hprod_le : (1 + ((n : ℝ) + 1)⁻¹) ^ q * (1 - P / ((n : ℝ) + 1) ^ p) ≤
        (1 + (q + 1) * ((n : ℝ) + 1)⁻¹) * (1 - P / ((n : ℝ) + 1) ^ p) :=
      mul_le_mul_of_nonneg_right h1q h1P_nn
    have hrew : ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) ^ (p - 1) / ((n : ℝ) + 1) ^ p := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
      have hexp : p - 1 + -p = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    have hnonneg_extra :
        0 ≤ (q + 1) * ((n : ℝ) + 1)⁻¹ * (P / ((n : ℝ) + 1) ^ p) := by positivity
    have hα_def : α n = (P / 2) / ((n : ℝ) + 1) ^ p := by
      simp [α, ProbabilityTheory.polyStepSize_apply]
    have hsub_le : (q + 1) * ((n : ℝ) + 1)⁻¹ ≤ (P / 2) / ((n : ℝ) + 1) ^ p := by
      rw [hrew, mul_div_assoc']
      exact div_le_div_of_nonneg_right hq_le (Real.rpow_nonneg hk_pos.le p)
    have hexpand :
        (1 + (q + 1) * ((n : ℝ) + 1)⁻¹) * (1 - P / ((n : ℝ) + 1) ^ p) =
          1 - P / ((n : ℝ) + 1) ^ p + (q + 1) * ((n : ℝ) + 1)⁻¹ -
            (q + 1) * ((n : ℝ) + 1)⁻¹ * (P / ((n : ℝ) + 1) ^ p) := by ring
    have hhalf_sub :
        (P / 2) / ((n : ℝ) + 1) ^ p - P / ((n : ℝ) + 1) ^ p =
          -((P / 2) / ((n : ℝ) + 1) ^ p) := by ring
    linarith
  have herr_le : ((1 + ((n : ℝ) + 1)⁻¹) ^ q - 1) * C ≤ α n * β n := by
    have h1 : ((1 + ((n : ℝ) + 1)⁻¹) ^ q - 1) * C ≤ (q + 1) * ((n : ℝ) + 1)⁻¹ * C :=
      mul_le_mul_of_nonneg_right (by linarith [h1q]) hC_pos.le
    have h2 : α n * β n = (q + 1) * ((n : ℝ) + 1)⁻¹ * C := by
      simp only [α, β, ProbabilityTheory.polyStepSize_apply]
      have hp_ne : (((n : ℝ) + 1) ^ p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
      have hpow_eq : ((n : ℝ) + 1) ^ (p - 1) / ((n : ℝ) + 1) ^ p = ((n : ℝ) + 1)⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
        have hexp : p - 1 + -p = -1 := by ring
        rw [hexp, Real.rpow_neg_one]
      calc
        P / 2 / ((n : ℝ) + 1) ^ p * (2 * (q + 1) * C / P * ((n : ℝ) + 1) ^ (p - 1))
          = (q + 1) * (((n : ℝ) + 1) ^ (p - 1) / ((n : ℝ) + 1) ^ p) * C := by
              field_simp [hP.ne', hp_ne]
        _ = (q + 1) * ((n : ℝ) + 1)⁻¹ * C := by rw [hpow_eq]
    linarith
  have hy_nn : 0 ≤ y n := le_max_left 0 _
  have h1α_nn : 0 ≤ 1 - α n := by
    have h0 : 0 ≤ (1 + ((n : ℝ) + 1)⁻¹) ^ q * (1 - P / ((n : ℝ) + 1) ^ p) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) q) h1P_nn
    linarith
  have hrhs_nn : 0 ≤ (1 - α n) * y n + α n * β n + 0 := by
    have hβ_nn : 0 ≤ β n := by dsimp [β]; positivity
    exact add_nonneg (add_nonneg (mul_nonneg h1α_nn hy_nn) (mul_nonneg (hα_nn n) hβ_nn)) le_rfl
  refine max_le hrhs_nn ?_
  have hstep2 : ((n + 2 : ℕ) : ℝ) ^ q * x (n + 2) - C ≤
      (1 - α n) * y n + α n * β n + 0 := by
    have hm := mul_le_mul_of_nonneg_right hcoeff_le hy_nn
    linarith [hmul_step, halg, herr_le]
  exact hstep2

/-- Harmonic (`p = 1`, `q < P`) case of Chung's sequence bound:
`max 0 (k ^ q * x k - Q / (P - q)) → 0`. -/
private lemma tendsto_excess_harmonic {x : ℕ → ℝ} {q P Q : ℝ}
    (hq : 0 < q) (hPq : q < P) (hQ : 0 < Q)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ x k * (1 - P / (k : ℝ) ^ (1 : ℝ)) +
      Q / (k : ℝ) ^ ((1 : ℝ) + q)) :
    Tendsto (fun n : ℕ ↦ max 0 (((n + 1 : ℕ) : ℝ) ^ q * x (n + 1) - Q / (P - q)))
      atTop (𝓝 0) := by
  have hP : 0 < P := hq.trans hPq
  let C : ℝ := Q / (P - q)
  have hC_pos : 0 < C := div_pos hQ (sub_pos.mpr hPq)
  let u : ℕ → ℝ := fun n ↦ max 0 (x (n + 1) - C / ((n : ℝ) + 1) ^ q)
  let β_raw : ℕ → ℝ := fun n ↦
    C * (((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-q)) - q)
  let β : ℕ → ℝ := fun n ↦ max 0 (β_raw n)
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hs_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp htop,
        Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity⟩
  have hβ_raw_tendsto : Tendsto β_raw atTop (𝓝 0) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-q)) (-q) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have hr := hadd.rpow_const (p := -q) (Or.inl (by norm_num))
      convert hr using 1
      simp
    have hslope := hderiv.tendsto_slope_zero_right.comp hs_tendsto
    have hneg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-q)))
        atTop (𝓝 q) := by
      have h1 := hslope.neg
      rw [neg_neg] at h1
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, zero_add, add_zero, Real.one_rpow, smul_eq_mul, inv_inv]
      ring
    have hsub := (hneg.sub_const q).const_mul C
    simpa [β_raw] using hsub
  have hβ_tendsto : Tendsto β atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := (0 : ℝ))).max hβ_raw_tendsto
    simpa [β] using hm
  have hu_tendsto := ProbabilityTheory.chung_rate_harmonic_littleO
    (u := u) (β := β) (γ := 1) (q := q) (μ := P)
    (fun _ ↦ le_max_left 0 _) zero_lt_one hq hPq hβ_tendsto ?_
  · refine hu_tendsto.congr fun n ↦ ?_
    have hk_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hk_pos : 0 < (n : ℝ) + 1 := by positivity
    have hpow_pos : 0 < ((n : ℝ) + 1) ^ q := Real.rpow_pos_of_pos hk_pos q
    dsimp [u]
    rw [hk_cast, mul_max_of_nonneg _ _ hpow_pos.le, mul_zero, mul_sub,
      mul_div_cancel₀ _ hpow_pos.ne']
  · have hP_ev : ∀ᶠ n : ℕ in atTop, P ≤ (n : ℝ) + 1 :=
      htop.eventually (eventually_ge_atTop P)
    filter_upwards [hP_ev] with n hPn
    have hk_pos : 0 < (n : ℝ) + 1 := by positivity
    have h1P_nn : 0 ≤ 1 - P / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hk_pos]
      exact hPn
    have hrhs_nn : 0 ≤ (1 - P / ((n : ℝ) + 1)) * u n + β n / ((n : ℝ) + 1) ^ (1 + q) := by
      have hu_nn : 0 ≤ u n := le_max_left 0 _
      have hβ_nn : 0 ≤ β n := le_max_left 0 _
      positivity
    refine max_le hrhs_nn ?_
    have hx_le : x (n + 1) ≤ C / ((n : ℝ) + 1) ^ q + u n := by
      have hle : x (n + 1) - C / ((n : ℝ) + 1) ^ q ≤ u n := le_max_right 0 _
      linarith
    have hr := hrec (n + 1) (by omega)
    have hk_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hk_cast, Real.rpow_one] at hr
    have hstep1 : x (n + 2) ≤
        (1 - P / ((n : ℝ) + 1)) * (C / ((n : ℝ) + 1) ^ q + u n) +
          Q / ((n : ℝ) + 1) ^ (1 + q) := by
      have hm := mul_le_mul_of_nonneg_left hx_le h1P_nn
      linarith
    have hinv_ratio :
        1 / ((n : ℝ) + 1 + 1) ^ q =
          (1 + ((n : ℝ) + 1)⁻¹) ^ (-q) / ((n : ℝ) + 1) ^ q := by
      have hsplit : (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
        field_simp [hk_pos.ne']
      rw [hsplit, Real.mul_rpow hk_pos.le (by positivity),
        Real.rpow_neg (by positivity : 0 ≤ 1 + ((n : ℝ) + 1)⁻¹)]
      field_simp [(Real.rpow_pos_of_pos hk_pos q).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ((n : ℝ) + 1)⁻¹) q).ne']
    have hCQ : C * (P - q) = Q := div_mul_cancel₀ Q (sub_pos.mpr hPq).ne'
    have halg :
        (1 - P / ((n : ℝ) + 1)) * (C / ((n : ℝ) + 1) ^ q) +
          Q / ((n : ℝ) + 1) ^ (1 + q) - C / ((n : ℝ) + 1 + 1) ^ q =
        β_raw n / ((n : ℝ) + 1) ^ (1 + q) := by
      have hdiv_c : C / ((n : ℝ) + 1 + 1) ^ q = C * (1 / ((n : ℝ) + 1 + 1) ^ q) :=
        div_eq_mul_one_div _ _
      rw [hdiv_c, hinv_ratio, Real.rpow_add hk_pos 1 q, Real.rpow_one]
      dsimp [β_raw]
      have hq_ne : (((n : ℝ) + 1) ^ q) ≠ 0 := (Real.rpow_pos_of_pos hk_pos q).ne'
      field_simp [hk_pos.ne', hq_ne]
      rw [← hCQ]
      ring
    have hβ_le :
        β_raw n / ((n : ℝ) + 1) ^ (1 + q) ≤ β n / ((n : ℝ) + 1) ^ (1 + q) :=
      div_le_div_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg hk_pos.le _)
    change x (n + 2) - C / ((n + 1 : ℕ) + 1 : ℝ) ^ q ≤ _
    rw [hk_cast]
    linarith

/-- Core absolute-value bound for Chung's 1-indexed sequence lemma on nonnegative sequences. -/
private lemma chung_sequence_abs_bound {x : ℕ → ℝ} (hx : ∀ k ≥ 1, 0 ≤ x k)
    {p q P Q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (hPq : p = 1 → q < P)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ x k * (1 - P / (k : ℝ) ^ p) + Q / (k : ℝ) ^ (p + q)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ k ≥ 1, |x k| ≤ (Q / chungDenom p P q) * (1 / (k : ℝ) ^ q) + r k * (1 / (k : ℝ) ^ q) := by
  let C : ℝ := Q / chungDenom p P q
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 0 else max 0 ((k : ℝ) ^ q * x k - C)
  have hr_shift : Tendsto (fun n : ℕ ↦ r (n + 1)) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ r (n + 1)) =
        fun n : ℕ ↦ max 0 (((n + 1 : ℕ) : ℝ) ^ q * x (n + 1) - C) := by
      ext n; simp [r]
    rw [hfun]
    by_cases hp_lt : p < 1
    · have hC : C = Q / P := by simp [C, chungDenom_apply, hp_lt]
      rw [hC]
      exact tendsto_excess_subharmonic hp0 hp_lt hq hP hQ hrec
    · have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hp_lt)
      have hC : C = Q / (P - q) := by simp [C, chungDenom_apply, hp_lt]
      rw [hC]
      subst hp_eq
      exact tendsto_excess_harmonic hq (hPq rfl) hQ hrec
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hr_shift
  refine ⟨r, hr_tendsto, fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hpow_pos : 0 < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk_pos q
  have hr_ge : (k : ℝ) ^ q * x k - C ≤ r k := by
    simp only [r, hk0, ↓reduceIte]
    exact le_max_right 0 _
  have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) ^ q * x k ≤ C + r k by linarith)
    (one_div_nonneg.mpr hpow_pos.le)
  rw [abs_of_nonneg (hx k hk)]
  calc
    x k = ((k : ℝ) ^ q * x k) * (1 / (k : ℝ) ^ q) := by
      field_simp [hpow_pos.ne']
    _ ≤ (C + r k) * (1 / (k : ℝ) ^ q) := hmul
    _ = (Q / chungDenom p P q) * (1 / (k : ℝ) ^ q) + r k * (1 / (k : ℝ) ^ q) := by
      simp only [C, add_mul]

/-- Chung's 1-indexed sequence rate lemma: if `x_k ≥ 0` satisfies
`x_{k+1} ≤ x_k (1 - P / k ^ p) + Q / k ^ (p + q)` for `k ≥ 1` with `0 < p ≤ 1`, `q > 0`,
`P, Q > 0`, and `p = 1 → q < P`, then `x_k ≤ (Q / R) k ^ (-q) + o(k ^ (-q))` where
`R = chungDenom p P q`. -/
theorem chung_sequence_bound {x : ℕ → ℝ} (hx : ∀ k ≥ 1, 0 ≤ x k)
    {p q P Q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (hPq : p = 1 → q < P)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ x k * (1 - P / (k : ℝ) ^ p) + Q / (k : ℝ) ^ (p + q)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ k ≥ 1, x k ≤ (Q / chungDenom p P q) * (1 / (k : ℝ) ^ q) + r k * (1 / (k : ℝ) ^ q) := by
  obtain ⟨r, hr_tendsto, hr_abs⟩ :=
    chung_sequence_abs_bound hx hp0 hp1 hq hP hQ hPq hrec
  exact ⟨r, hr_tendsto, fun k hk ↦ (le_abs_self (x k)).trans (hr_abs k hk)⟩

/-- Asymptotic `=O[atTop]` rate corollary of Chung's sequence lemma: `x_k = O(k ^ (-q))`. -/
theorem chung_sequence_isBigO {x : ℕ → ℝ} (hx : ∀ k ≥ 1, 0 ≤ x k)
    {p q P Q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (hPq : p = 1 → q < P)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ x k * (1 - P / (k : ℝ) ^ p) + Q / (k : ℝ) ^ (p + q)) :
    (fun k : ℕ ↦ x k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-q)) := by
  obtain ⟨r, hr_tendsto, hr_abs⟩ :=
    chung_sequence_abs_bound hx hp0 hp1 hq hP hQ hPq hrec
  have hr_le : ∀ᶠ k in atTop, r k ≤ 1 := by
    filter_upwards [hr_tendsto.eventually (gt_mem_nhds zero_lt_one)] with k hk using hk.le
  refine Asymptotics.IsBigO.of_bound (Q / chungDenom p P q + 1) ?_
  filter_upwards [eventually_ge_atTop 1, hr_le] with k hk hrk
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hpow_nn : 0 ≤ 1 / (k : ℝ) ^ q := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (-q)),
    Real.rpow_neg hk_pos.le, ← one_div]
  have h1 := hr_abs k hk
  have h2 : r k * (1 / (k : ℝ) ^ q) ≤ 1 * (1 / (k : ℝ) ^ q) :=
    mul_le_mul_of_nonneg_right hrk hpow_nn
  linarith

end Papers.arxiv_2205_06968
