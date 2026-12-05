module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.WeakFluctuation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subthreshold Weak-Fluctuation Derivative Limits

Weak-fluctuation limits ($\bar{\sigma} \to 0^+$) of all six first-order partial derivatives of the
moment neural activation in the subthreshold regime $\bar{\mu} < V_{\mathrm{th}} L$, together
with the super-exponential tail estimates on $g, G, h, H$ and $(\mu, \sigma, \chi)$ used to
establish vanishing of every derivative.

## Main declarations

- `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_mean_weakFluct_of_lt`
- `Papers.«arxiv-2212.01480».tendsto_deriv_firingRate_std_weakFluct_of_lt`
- `Papers.«arxiv-2212.01480».tendsto_deriv_firingStd_mean_weakFluct_of_lt`
- `Papers.«arxiv-2212.01480».tendsto_deriv_firingStd_std_weakFluct_of_lt`
- `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_mean_weakFluct_of_lt`
- `Papers.«arxiv-2212.01480».tendsto_deriv_linearResponse_std_weakFluct_of_lt`

## Source correspondence

- `algorithms/derivatives.tex` (`arXiv:2212.01480v1`),
  Appendix Eqs. (7)–(11) for $\bar{\mu} < V_{\mathrm{th}} L$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

private theorem tendsto_sqrt_mul_nhdsGT_zero {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ Real.sqrt p.L * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (Real.sqrt p.L)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mul_pos (Real.sqrt_pos.mpr hp.1) hs

/-! ### Shared asymptotic helpers at `+∞` (`atTop`) and subthreshold bounds -/

private theorem tendsto_pow_div_exp_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k / Real.exp (x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := ((k + 1).factorial : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx_pos : 0 < x := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hterm : (x ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (x ^ 2) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega : k + 1 < k + 2))).trans
      (Real.sum_le_exp_of_nonneg (sq_nonneg x) (k + 2))
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_eq : (x ^ 2) ^ (k + 1) = x ^ k * x ^ (k + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hx_le : x ≤ x ^ (k + 2) := by simpa using pow_le_pow_right₀ hx1 (by omega : 1 ≤ k + 2)
  calc x ^ k / Real.exp (x ^ 2)
      ≤ x ^ k / ((x ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by gcongr
    _ = ((k + 1).factorial : ℝ) / x ^ (k + 2) := by
        rw [hpow_eq]; field_simp [hx_pos.ne', hfac_pos.ne']
    _ ≤ ((k + 1).factorial : ℝ) / x := by gcongr

private theorem tendsto_sqrt_pow_div_exp_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (x ^ k / Real.exp (x ^ 2))) atTop (𝓝 0) := by
  have h0 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_pow_div_exp_sq_atTop k)
  rwa [Real.sqrt_zero] at h0

private theorem upow_mul_sqrt_u3_le {u : ℝ} (hu : 1 ≤ u) {k N : ℕ} (hk : 2 * k + 3 ≤ N) :
    u ^ k * Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) ≤ Real.sqrt (u ^ N / Real.exp (u ^ 2)) := by
  rw [← Real.sqrt_sq (pow_nonneg (by linarith : 0 ≤ u) k), ← Real.sqrt_mul (sq_nonneg _),
    ← pow_mul, mul_comm k 2, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← pow_add]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hk) (by positivity))

private theorem dawsonG_ge_const_mul_exp_sq {w : ℝ} (hw : 0 ≤ w) :
    dawsonG 0 * Real.exp (w ^ 2) ≤ dawsonG w := by
  rw [dawsonG_def, dawsonG_def, zero_pow two_ne_zero, Real.exp_zero, one_mul,
    mul_comm _ (Real.exp (w ^ 2))]
  have hint_on : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Iic w) := by
    simpa [neg_one_mul] using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hint_on
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Set.Iic_subset_Iic.mpr hw).eventuallySubset) (Real.exp_pos _).le

private theorem dawsonH_ge_const_mul_exp_two_sq {t : ℝ} (ht : 1 ≤ t) :
    ((dawsonG 0) ^ 2 / Real.exp 2) * (Real.exp (2 * t ^ 2) / t) ≤ dawsonH t := by
  have ht_pos : 0 < t := by linarith
  have hsub_nn : 0 ≤ t - 1 / t := by linarith [div_le_one_of_le₀ ht ht_pos.le]
  have hsub_set : Set.Ioc (t - 1 / t) t ⊆ Set.Iic t := fun _ hw ↦ hw.2
  have hset_mono : ∫ w in Set.Ioc (t - 1 / t) t, Real.exp (-w ^ 2) * (dawsonG w) ^ 2 ≤
      ∫ w in Set.Iic t, Real.exp (-w ^ 2) * (dawsonG w) ^ 2 :=
    MeasureTheory.setIntegral_mono_set (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic t)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub_set.eventuallySubset
  have hconst : ∫ _ in Set.Ioc (t - 1 / t) t, ((dawsonG 0) ^ 2 * Real.exp (t ^ 2 - 2)) =
      (1 / t) * ((dawsonG 0) ^ 2 * Real.exp (t ^ 2 - 2)) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_sub_cancel,
      max_eq_left (by positivity), smul_eq_mul, one_div]
  have hpt : ∫ _ in Set.Ioc (t - 1 / t) t, ((dawsonG 0) ^ 2 * Real.exp (t ^ 2 - 2)) ≤
      ∫ w in Set.Ioc (t - 1 / t) t, Real.exp (-w ^ 2) * (dawsonG w) ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic t).mono_set hsub_set)
      measurableSet_Ioc fun w hw ↦ ?_
    have hsq1 : (t - 1 / t) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hsub_nn hw.1.le 2
    have hsq2 : t ^ 2 - 2 ≤ (t - 1 / t) ^ 2 := by
      have : t * (1 / t) = 1 := mul_one_div_cancel ht_pos.ne'
      nlinarith [sq_nonneg (1 / t)]
    have hg_sq : (dawsonG 0) ^ 2 * (Real.exp (w ^ 2)) ^ 2 ≤ (dawsonG w) ^ 2 :=
      ((mul_pow _ _ 2).symm.le).trans (pow_le_pow_left₀
        (mul_nonneg (dawsonG_pos 0).le (Real.exp_pos _).le)
        (dawsonG_ge_const_mul_exp_sq (le_trans hsub_nn hw.1.le)) 2)
    have hexp_cancel : Real.exp (-w ^ 2) * (Real.exp (w ^ 2)) ^ 2 = Real.exp (w ^ 2) := by
      rw [pow_two (Real.exp (w ^ 2)), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
    calc (dawsonG 0) ^ 2 * Real.exp (t ^ 2 - 2)
        ≤ (dawsonG 0) ^ 2 * Real.exp (w ^ 2) := by gcongr; linarith
      _ = Real.exp (-w ^ 2) * ((dawsonG 0) ^ 2 * (Real.exp (w ^ 2)) ^ 2) := by
          rw [← mul_assoc, mul_comm (Real.exp (-w ^ 2)), mul_assoc, hexp_cancel]
      _ ≤ Real.exp (-w ^ 2) * (dawsonG w) ^ 2 := by gcongr
  rw [dawsonH_def, show Real.exp (2 * t ^ 2) = Real.exp (t ^ 2) * Real.exp (t ^ 2) by
    rw [← Real.exp_add]; congr 1; ring]
  calc ((dawsonG 0) ^ 2 / Real.exp 2) * ((Real.exp (t ^ 2) * Real.exp (t ^ 2)) / t)
      = Real.exp (t ^ 2) * ((1 / t) * ((dawsonG 0) ^ 2 * Real.exp (t ^ 2 - 2))) := by
        rw [Real.exp_sub]; ring
    _ ≤ Real.exp (t ^ 2) * ∫ w in Set.Iic t, Real.exp (-w ^ 2) * (dawsonG w) ^ 2 := by
        gcongr; linarith

private theorem dawsonIntH_diff_ge_exp_two_sq {u v : ℝ} (hu : 2 ≤ u) (hdiff : 1 ≤ u - v) :
    ((dawsonG 0) ^ 2 / Real.exp 6) * (Real.exp (2 * u ^ 2) / u ^ 2) ≤
      dawsonIntH u - dawsonIntH v := by
  have hu_pos : 0 < u := by linarith
  have h1u : 1 / u ≤ 1 := div_le_one_of_le₀ (by linarith) hu_pos.le
  have hsub_ge1 : 1 ≤ u - 1 / u := by linarith
  have hv_le : v ≤ u - 1 / u := by linarith
  have hunion : (∫ t in Set.Iic v, dawsonH t) + ∫ t in Set.Ioc v u, dawsonH t =
      ∫ t in Set.Iic u, dawsonH t := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (integrableOn_dawsonH_Iic v) continuous_dawsonH.integrableOn_Ioc,
      Set.Iic_union_Ioc_eq_Iic (by linarith [div_pos one_pos hu_pos])]
  rw [dawsonIntH_def, dawsonIntH_def, show (∫ t in Set.Iic u, dawsonH t) -
    ∫ t in Set.Iic v, dawsonH t = ∫ t in Set.Ioc v u, dawsonH t by rw [← hunion]; ring]
  have hsub_set : Set.Ioc (u - 1 / u) u ⊆ Set.Ioc v u := fun _ ht ↦
    ⟨lt_of_le_of_lt hv_le ht.1, ht.2⟩
  have hset_mono : ∫ t in Set.Ioc (u - 1 / u) u, dawsonH t ≤ ∫ t in Set.Ioc v u, dawsonH t :=
    MeasureTheory.setIntegral_mono_set continuous_dawsonH.integrableOn_Ioc
      (Filter.Eventually.of_forall fun _ ↦ (dawsonH_pos _).le) hsub_set.eventuallySubset
  let c₀ : ℝ := ((dawsonG 0) ^ 2 / Real.exp 6) * (Real.exp (2 * u ^ 2) / u)
  have hconst : ∫ _ in Set.Ioc (u - 1 / u) u, c₀ =
      ((dawsonG 0) ^ 2 / Real.exp 6) * (Real.exp (2 * u ^ 2) / u ^ 2) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_sub_cancel,
      max_eq_left (by positivity), smul_eq_mul, one_div]
    dsimp [c₀]; ring
  have hpt : ∫ _ in Set.Ioc (u - 1 / u) u, c₀ ≤ ∫ t in Set.Ioc (u - 1 / u) u, dawsonH t := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      continuous_dawsonH.integrableOn_Ioc measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : 1 ≤ t := le_trans hsub_ge1 ht.1.le
    have hsq1 : (u - 1 / u) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.1.le 2
    have hsq2 : u ^ 2 - 2 ≤ (u - 1 / u) ^ 2 := by
      have : u * (1 / u) = 1 := mul_one_div_cancel hu_pos.ne'
      nlinarith [sq_nonneg (1 / u)]
    have hexp6 : Real.exp 6 = Real.exp 2 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    calc c₀ = ((dawsonG 0) ^ 2 / Real.exp 2) * (Real.exp (2 * u ^ 2 - 4) / u) := by
          dsimp [c₀]; rw [hexp6, Real.exp_sub]; ring
      _ ≤ ((dawsonG 0) ^ 2 / Real.exp 2) * (Real.exp (2 * t ^ 2) / t) := by
          gcongr
          · linarith
          · exact ht.2
      _ ≤ dawsonH t := dawsonH_ge_const_mul_exp_two_sq ht1
  linarith

private theorem tendsto_upperBound_atTop_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atTop :=
  (Tendsto.const_mul_atTop (sub_pos.mpr hm)
    (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_nhdsGT_zero hp))).congr fun _ ↦ by
      simp [upperBound_def, div_eq_mul_inv]

private theorem tendsto_upperBound_sub_lowerBound_atTop {p : LIFNeuron} (hp : p.Admissible)
    (m : ℝ) :
    Tendsto (fun s : ℝ ↦ upperBound p m s - lowerBound p m s) (𝓝[>] 0) atTop := by
  refine (Tendsto.const_mul_atTop (mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hp.1))
    tendsto_inv_nhdsGT_zero).congr fun s ↦ ?_
  rw [upperBound_def, lowerBound_def]
  field_simp [(Real.sqrt_pos.mpr hp.1).ne']; rw [Real.sq_sqrt hp.1.le]; ring

private theorem dawsonH_le_const_mul_exp_two_sq {x : ℝ} (hx : 1 ≤ x) :
    dawsonH x ≤ (Real.sqrt Real.pi * (1 + Real.sqrt Real.pi)) * (x * Real.exp (2 * x ^ 2)) := by
  have hx_pos : 0 < x := by linarith
  have herfi_le : Real.erfi x ≤ (2 / Real.sqrt Real.pi) * (x * Real.exp (x ^ 2)) := by
    rw [Real.erfi_def]
    have hint : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ≤ x * Real.exp (x ^ 2) := by
      rw [show x * Real.exp (x ^ 2) = ∫ _ in (0 : ℝ)..x, Real.exp (x ^ 2) by simp]
      exact intervalIntegral.integral_mono_on hx_pos.le
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable (μ := volume)
          0 x) (continuous_const.intervalIntegrable (μ := volume) _ _)
        fun t ht ↦ Real.exp_le_exp.mpr (pow_le_pow_left₀ ht.1 ht.2 2)
    gcongr
  have hG_neg : dawsonIntG (-x) ≤ 0 := by
    rw [← dawsonIntG_zero]; exact (strictMono_dawsonIntG (neg_lt_zero.mpr hx_pos)).le
  have hG_le : dawsonIntG x ≤ Real.sqrt Real.pi * (x * Real.exp (x ^ 2)) := by
    rw [dawsonIntG_pos_eq x]
    have hpi_eq : Real.pi / 2 * (2 / Real.sqrt Real.pi) = Real.sqrt Real.pi := by
      calc Real.pi / 2 * (2 / Real.sqrt Real.pi)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.sqrt Real.pi := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]; ring
        _ = Real.sqrt Real.pi := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc Real.pi / 2 * Real.erfi x + dawsonIntG (-x)
        ≤ Real.pi / 2 * ((2 / Real.sqrt Real.pi) * (x * Real.exp (x ^ 2))) + dawsonIntG (-x) := by
          gcongr
      _ ≤ Real.sqrt Real.pi * (x * Real.exp (x ^ 2)) := by rw [← mul_assoc, hpi_eq]; linarith
  have hlog2 : 1 / 2 * Real.log 2 ≤ x * Real.exp (x ^ 2) := by
    have : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    nlinarith [Real.one_le_exp (sq_nonneg x)]
  rw [dawsonH_pos_eq x, show Real.exp (2 * x ^ 2) = Real.exp (x ^ 2) * Real.exp (x ^ 2) by
    rw [← Real.exp_add]; congr 1; ring]
  have hh_neg : 0 < dawsonH (-x) := dawsonH_pos (-x)
  have hpi_nn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  calc Real.sqrt Real.pi * Real.exp (x ^ 2) *
        (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x)) - dawsonH (-x)
      ≤ Real.sqrt Real.pi * Real.exp (x ^ 2) *
          (x * Real.exp (x ^ 2) + Real.sqrt Real.pi * (x * Real.exp (x ^ 2)) + 0) - 0 := by gcongr
    _ = (Real.sqrt Real.pi * (1 + Real.sqrt Real.pi)) *
          (x * (Real.exp (x ^ 2) * Real.exp (x ^ 2))) := by ring

private theorem inv_s_eq_const_mul_upperBound {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) {s : ℝ} (hs : 0 < s) :
    1 / s = (Real.sqrt p.L / (p.Vth * p.L - m)) * upperBound p m s := by
  rw [upperBound_def]
  field_simp [(sub_pos.mpr hm).ne', (Real.sqrt_pos.mpr hp.1).ne', hs.ne']

private theorem eventually_dawsonIntH_diff_ge_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {m : ℝ} (hm : m < p.Vth * p.L) :
    ∃ c_H > 0, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ upperBound p m s ∧
      c_H * (Real.exp (2 * (upperBound p m s) ^ 2) / (upperBound p m s) ^ 2) ≤
        dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) := by
  refine ⟨(dawsonG 0) ^ 2 / Real.exp 6,
    div_pos (sq_pos_of_pos (dawsonG_pos 0)) (Real.exp_pos 6), ?_⟩
  filter_upwards [(tendsto_upperBound_atTop_of_lt hp hm).eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_upperBound_sub_lowerBound_atTop hp m).eventually (eventually_ge_atTop (1 : ℝ))] with
    s hub2 hdiff1
  exact ⟨by linarith, dawsonIntH_diff_ge_exp_two_sq hub2 hdiff1⟩

private theorem eventually_dawsonG_bounds_subthreshold {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    ∃ C_g2 > 0, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      0 < dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ∧
      (Real.sqrt Real.pi / 4) * Real.exp ((upperBound p m s) ^ 2) ≤
        dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ∧
      dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ≤
        Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2) ∧
      0 < upperBound p m s * dawsonG (upperBound p m s) -
        lowerBound p m s * dawsonG (lowerBound p m s) ∧
      upperBound p m s * dawsonG (upperBound p m s) -
        lowerBound p m s * dawsonG (lowerBound p m s) ≤
        (Real.sqrt Real.pi + 1 / 2) * (upperBound p m s * Real.exp ((upperBound p m s) ^ 2)) ∧
      |2 * (upperBound p m s) ^ 2 * dawsonG (upperBound p m s) -
        2 * (lowerBound p m s) ^ 2 * dawsonG (lowerBound p m s) +
        upperBound p m s - lowerBound p m s| ≤
        C_g2 * ((upperBound p m s) ^ 2 * Real.exp ((upperBound p m s) ^ 2)) := by
  let R_v : ℝ := |p.Vres * p.L - m| / (p.Vth * p.L - m)
  have hR_nn : 0 ≤ R_v := div_nonneg (abs_nonneg _) (sub_nonneg.mpr hm.le)
  let C_g2 : ℝ := 4 * Real.sqrt Real.pi + 2 * R_v + 1
  refine ⟨C_g2, by have := Real.sqrt_nonneg Real.pi; linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_upperBound_atTop_of_lt hp hm).eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_upperBound_sub_lowerBound_atTop hp m).eventually (eventually_ge_atTop (1 : ℝ))] with
    s (hs : 0 < s) hub2 hdiff1
  set u := upperBound p m s
  set v := lowerBound p m s
  have hu_pos : 0 < u := by linarith
  have hvu : v < u := lowerBound_lt_upperBound hp m hs
  have hub_le : dawsonG u ≤ Real.sqrt Real.pi * Real.exp (u ^ 2) := by
    rw [dawsonG_pos_eq u]; linarith [dawsonG_pos (-u)]
  have hdg_pos : 0 < dawsonG u - dawsonG v := sub_pos.mpr (strictMono_dawsonG hvu)
  have hdg_ge : (Real.sqrt Real.pi / 4) * Real.exp (u ^ 2) ≤ dawsonG u - dawsonG v := by
    have hub_ge : Real.sqrt Real.pi * Real.exp (u ^ 2) - Real.sqrt Real.pi / 2 ≤ dawsonG u := by
      rw [dawsonG_pos_eq u]; linarith [dawsonG_le_sqrt_pi_div_two (neg_nonpos.mpr hu_pos.le)]
    have hgv_le : dawsonG v ≤ (Real.sqrt Real.pi / 2) * Real.exp (u ^ 2) := by
      rcases le_or_gt v 0 with hv0 | hv0
      · nlinarith [dawsonG_le_sqrt_pi_div_two hv0, Real.one_le_exp (sq_nonneg u),
          Real.sqrt_nonneg Real.pi]
      · have hv_le : dawsonG v ≤ Real.sqrt Real.pi * Real.exp (v ^ 2) := by
          rw [dawsonG_pos_eq v]; linarith [dawsonG_pos (-v)]
        have h1 : Real.exp (v ^ 2 + 1) ≤ Real.exp (u ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        rw [Real.exp_add] at h1
        have hexp_v : Real.exp (v ^ 2) ≤ (1 / 2) * Real.exp (u ^ 2) := by
          nlinarith [Real.exp_pos (v ^ 2), Real.add_one_le_exp (1 : ℝ)]
        nlinarith [Real.sqrt_nonneg Real.pi]
    have hexp_ge4 : 4 ≤ Real.exp (u ^ 2) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (sq_nonneg u)]
    nlinarith [Real.sqrt_nonneg Real.pi]
  have hudg_pos : 0 < u * dawsonG u - v * dawsonG v := by
    rcases le_or_gt v 0 with hv0 | hv0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hv0 (dawsonG_pos v).le,
        mul_pos hu_pos (dawsonG_pos u)]
    · linarith [(mul_le_mul_of_nonneg_left (strictMono_dawsonG.monotone hvu.le) hv0.le).trans_lt
        (mul_lt_mul_of_pos_right hvu (dawsonG_pos u))]
  have hneg_v_bound : ∀ w < 0, (-w) * dawsonG w ≤ 1 / 2 := fun w hw ↦ by
    have := mul_lt_mul_of_pos_left (dawsonG_lt_inv_two_mul_neg hw) (neg_pos.mpr hw)
    have h2 : (-w) * (1 / (-2 * w)) = 1 / 2 := by field_simp [hw.ne]
    linarith
  have hudg_le : u * dawsonG u - v * dawsonG v ≤
      (Real.sqrt Real.pi + 1 / 2) * (u * Real.exp (u ^ 2)) := by
    have hu_exp : 1 ≤ u * Real.exp (u ^ 2) := by nlinarith [Real.one_le_exp (sq_nonneg u)]
    have hneg_v : -v * dawsonG v ≤ (1 / 2) * (u * Real.exp (u ^ 2)) := by
      rcases lt_trichotomy v 0 with hv_neg | hv0 | hv_pos
      · nlinarith [hneg_v_bound v hv_neg]
      · rw [hv0]; simp only [neg_zero, zero_mul]; positivity
      · linarith [mul_pos hv_pos (dawsonG_pos v),
          show (0 : ℝ) ≤ (1 / 2) * (u * Real.exp (u ^ 2)) by positivity]
    nlinarith
  have hquad_dg :
      |2 * u ^ 2 * dawsonG u - 2 * v ^ 2 * dawsonG v + u - v| ≤
        C_g2 * (u ^ 2 * Real.exp (u ^ 2)) := by
    have hu2_exp : u ≤ u ^ 2 * Real.exp (u ^ 2) := by nlinarith [Real.one_le_exp (sq_nonneg u)]
    have hv_nn : 0 ≤ 2 * v ^ 2 * dawsonG v := mul_nonneg (by positivity) (dawsonG_pos v).le
    have hsum_le : 2 * v ^ 2 * dawsonG v + (u - v) ≤
        (2 * Real.sqrt Real.pi + 2 * R_v + 1) * (u ^ 2 * Real.exp (u ^ 2)) := by
      rcases le_or_gt 0 v with hv0 | hv_neg
      · have hv_term : 2 * v ^ 2 * dawsonG v ≤
            (2 * Real.sqrt Real.pi) * (u ^ 2 * Real.exp (u ^ 2)) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvu.le 2) zero_le_two)
            ((strictMono_dawsonG.monotone hvu.le).trans hub_le)
            (dawsonG_pos v).le (by positivity)).trans_eq (by ring)
        nlinarith [show 0 ≤ u ^ 2 * Real.exp (u ^ 2) by positivity]
      · have hneg_v_eq : -v = R_v * u := by
          have hv_div : (p.Vres * p.L - m) / (Real.sqrt p.L * s) < 0 := by
            simpa [v, lowerBound_def] using hv_neg
          have hnum_neg := (div_neg_iff.mp hv_div).resolve_left
            (fun h ↦ not_le.mpr (mul_pos (Real.sqrt_pos.mpr hp.1) hs) h.2.le) |>.1
          dsimp [R_v, u, v]
          rw [abs_of_neg hnum_neg, upperBound_def, lowerBound_def, ← neg_div, neg_sub,
            div_mul_div_cancel₀ (sub_pos.mpr hm).ne']
        have h3 : 2 * v ^ 2 * dawsonG v ≤ R_v * u := by
          have : 2 * v ^ 2 * dawsonG v = 2 * (-v) * ((-v) * dawsonG v) := by ring
          nlinarith [hneg_v_bound v hv_neg]
        nlinarith [show 0 ≤ u ^ 2 * Real.exp (u ^ 2) by positivity,
          show 0 ≤ (2 * Real.sqrt Real.pi) * (u ^ 2 * Real.exp (u ^ 2)) by positivity]
    have hrest : |-(2 * v ^ 2 * dawsonG v) + (u - v)| ≤
        (2 * Real.sqrt Real.pi + 2 * R_v + 1) * (u ^ 2 * Real.exp (u ^ 2)) :=
      abs_le.mpr ⟨by linarith [hvu.le], by linarith⟩
    calc |2 * u ^ 2 * dawsonG u - 2 * v ^ 2 * dawsonG v + u - v|
        = |2 * u ^ 2 * dawsonG u + (-(2 * v ^ 2 * dawsonG v) + (u - v))| := by congr 1; ring
      _ ≤ 2 * u ^ 2 * dawsonG u + |-(2 * v ^ 2 * dawsonG v) + (u - v)| :=
          (abs_add_le _ _).trans_eq
            (by rw [abs_of_nonneg (mul_nonneg (by positivity) (dawsonG_pos u).le)])
      _ ≤ C_g2 * (u ^ 2 * Real.exp (u ^ 2)) := by dsimp [C_g2]; nlinarith
  exact ⟨hdg_pos, hdg_ge, by linarith [dawsonG_pos v], hudg_pos, hudg_le, hquad_dg⟩

private theorem eventually_dawsonH_ratios_subthreshold {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    ∃ C_h1 C_h2 : ℝ, 0 < C_h1 ∧ 0 < C_h2 ∧ ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      |dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)| /
        (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) ≤
        C_h1 * (upperBound p m s) ^ 3 ∧
      |upperBound p m s * dawsonH (upperBound p m s) -
        lowerBound p m s * dawsonH (lowerBound p m s)| /
        (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) ≤
        C_h2 * (upperBound p m s) ^ 4 := by
  obtain ⟨c_H, hc_H, hdH_ev⟩ := eventually_dawsonIntH_diff_ge_subthreshold hp hm
  obtain ⟨B_h, hB_h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_dawsonH.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  let M_h : ℝ := max (max B_h 1) (Real.sqrt Real.pi * (1 + Real.sqrt Real.pi))
  have hM1 : (1 : ℝ) ≤ M_h := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMB : B_h ≤ M_h := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMpi : Real.sqrt Real.pi * (1 + Real.sqrt Real.pi) ≤ M_h := le_max_right _ _
  have hM_pos : 0 < M_h := by linarith
  have hh_le : ∀ {x u : ℝ}, x ≤ u → 1 ≤ u → dawsonH x ≤ M_h * (u * Real.exp (2 * u ^ 2)) := by
    intro x u hxu hu1
    have hu_exp : 1 ≤ u * Real.exp (2 * u ^ 2) := by
      nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
    rcases le_or_gt x (-1) with hx_m1 | hx_m1
    · have hx' : 0 < -x := by linarith
      have : dawsonH x ≤ 1 := (dawsonH_le_of_neg (by linarith)).trans
        ((div_le_iff₀ (by positivity)).mpr
          (by linarith [one_le_pow₀ (by linarith : 1 ≤ -x) (n := 3)]))
      nlinarith
    · rcases le_or_gt x 1 with hx1 | hx1
      · have hb := hB_h x ⟨hx_m1.le, hx1⟩
        rw [Real.norm_of_nonneg (dawsonH_pos x).le] at hb; nlinarith [dawsonH_pos x]
      · have hmul : x * Real.exp (2 * x ^ 2) ≤ u * Real.exp (2 * u ^ 2) :=
          mul_le_mul hxu (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by linarith)
        nlinarith [dawsonH_le_const_mul_exp_two_sq hx1.le,
          show 0 ≤ x * Real.exp (2 * x ^ 2) by positivity]
  refine ⟨(2 * M_h) / c_H, (2 * M_h + 1) / c_H, by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hdH_ev] with s (hs : 0 < s) ⟨hub1, hdH_ge⟩
  set u := upperBound p m s
  set v := lowerBound p m s
  have hu_pos : 0 < u := by linarith
  have hvu : v < u := lowerBound_lt_upperBound hp m hs
  have hu2_exp : 1 ≤ u ^ 2 * Real.exp (2 * u ^ 2) := by
    nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
  have hu_h : dawsonH u ≤ M_h * (u * Real.exp (2 * u ^ 2)) := hh_le le_rfl hub1
  have hv_h : dawsonH v ≤ M_h * (u * Real.exp (2 * u ^ 2)) := hh_le hvu.le hub1
  have hvh_v : |v| * dawsonH v ≤ (M_h + 1) * (u ^ 2 * Real.exp (2 * u ^ 2)) := by
    rcases lt_or_ge v (-1) with hv_lt | hv_ge
    · have hv_neg : v < 0 := by linarith
      have hv' : 0 < -v := neg_pos.mpr hv_neg
      rw [abs_of_neg hv_neg]
      have hmul : (-v) * dawsonH v ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left (dawsonH_le_of_neg hv_neg) hv'.le
        have h2 : (-v) * (1 / (8 * (-v) ^ 3)) = 1 / (8 * (-v) ^ 2) := by
          rw [show (-v) ^ 3 = (-v) * (-v) ^ 2 by ring]; field_simp [hv'.ne']
        have h3 : 1 / (8 * (-v) ^ 2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
          (by nlinarith [one_le_pow₀ (by linarith : 1 ≤ -v) (n := 2)])
        linarith
      nlinarith
    · calc |v| * dawsonH v ≤ u * (M_h * (u * Real.exp (2 * u ^ 2))) :=
          mul_le_mul (abs_le.mpr ⟨by linarith, hvu.le⟩) hv_h (dawsonH_pos v).le hu_pos.le
        _ ≤ (M_h + 1) * (u ^ 2 * Real.exp (2 * u ^ 2)) := by
          nlinarith [show 0 ≤ u ^ 2 * Real.exp (2 * u ^ 2) by positivity]
  have hexp2_eq : Real.exp (2 * u ^ 2) / (Real.exp (2 * u ^ 2) / u ^ 2) = u ^ 2 := by
    field_simp [(Real.exp_pos (2 * u ^ 2)).ne', hu_pos.ne']
  have h1 : |dawsonH u - dawsonH v| ≤ (2 * M_h) * (u * Real.exp (2 * u ^ 2)) :=
    abs_le.mpr ⟨by linarith [dawsonH_pos u, dawsonH_pos v,
        show 0 ≤ M_h * (u * Real.exp (2 * u ^ 2)) by positivity],
      by linarith [dawsonH_pos u, dawsonH_pos v]⟩
  have h2 : |u * dawsonH u - v * dawsonH v| ≤ (2 * M_h + 1) * (u ^ 2 * Real.exp (2 * u ^ 2)) :=
    (abs_sub _ _).trans (by
      rw [abs_of_pos (mul_pos hu_pos (dawsonH_pos u)), abs_mul, abs_of_pos (dawsonH_pos v)]
      nlinarith)
  refine ⟨(div_le_div₀ (by positivity) h1 (by positivity) hdH_ge).trans_eq ?_,
      (div_le_div₀ (by positivity) h2 (by positivity) hdH_ge).trans_eq ?_⟩
  · rw [show ((2 * M_h) * (u * Real.exp (2 * u ^ 2))) / (c_H * (Real.exp (2 * u ^ 2) / u ^ 2)) =
      ((2 * M_h) / c_H) * u * (Real.exp (2 * u ^ 2) / (Real.exp (2 * u ^ 2) / u ^ 2)) by ring,
      hexp2_eq]; ring
  · rw [show ((2 * M_h + 1) * (u ^ 2 * Real.exp (2 * u ^ 2))) /
        (c_H * (Real.exp (2 * u ^ 2) / u ^ 2)) =
      ((2 * M_h + 1) / c_H) * u ^ 2 * (Real.exp (2 * u ^ 2) / (Real.exp (2 * u ^ 2) / u ^ 2)) by
      ring, hexp2_eq]; ring

private theorem eventually_moments_subthreshold {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    ∃ c_H C_mu C_s C_chi : ℝ, 0 < c_H ∧ 0 < C_mu ∧ 0 < C_s ∧ 0 < C_chi ∧
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ upperBound p m s ∧
        c_H * (Real.exp (2 * (upperBound p m s) ^ 2) / (upperBound p m s) ^ 2) ≤
          dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ∧
        firingRate p m s ≤ C_mu * (upperBound p m s / Real.exp ((upperBound p m s) ^ 2)) ∧
        firingStd p m s / s ≤
          C_s * Real.sqrt ((upperBound p m s) ^ 3 / Real.exp ((upperBound p m s) ^ 2)) ∧
        linearResponse p m s ≤
          C_chi * Real.sqrt ((upperBound p m s) ^ 3 / Real.exp ((upperBound p m s) ^ 2)) := by
  obtain ⟨c_H, hc_H, hdH_ev⟩ := eventually_dawsonIntH_diff_ge_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  have hfano := tendsto_fanoFactor_weakFluct_of_lt hp hm
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  let C_mu : ℝ := Real.sqrt (p.L ^ 2 / (4 * c_H))
  have hC_mu : 0 < C_mu :=
    Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hp.1) (mul_pos (by norm_num) hc_H))
  let C_s : ℝ := Real.sqrt (2 * C_mu) * (Real.sqrt p.L / (p.Vth * p.L - m))
  let C_chi : ℝ :=
    (2 / (p.L * Real.sqrt p.L)) * (Real.sqrt 2 * Real.sqrt Real.pi) * (C_mu * Real.sqrt C_mu)
  have hC_s : 0 < C_s := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (div_pos (Real.sqrt_pos.mpr hp.1) hA)
  have hC_chi : 0 < C_chi := by have := hp.1; positivity
  refine ⟨c_H, C_mu, C_s, C_chi, hc_H, hC_mu, hC_s, hC_chi, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hdH_ev, hdg_ev,
    hfano.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    hfano.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    s (hs : 0 < s) ⟨hub1, hdH_ge⟩ ⟨_, _, hdg_ub, _, _, _⟩ hfano_lt hfano_gt
  set u := upperBound p m s
  set v := lowerBound p m s
  have hu_pos : 0 < u := by linarith
  have hrate_pos : 0 < firingRate p m s := firingRate_pos hp m hs
  have hstd_pos : 0 < firingStd p m s := firingStd_pos hp m hs
  have hfano_eq : firingVar p m s / firingRate p m s =
      (firingRate p m s) ^ 2 * ((8 / p.L ^ 2) * (dawsonIntH u - dawsonIntH v)) := by
    rw [firingVar_def, varISI_def]; dsimp [u, v]; field_simp [hrate_pos.ne']
  have hmu_sq : (firingRate p m s) ^ 2 ≤ (p.L ^ 2 / (4 * c_H)) * (u / Real.exp (u ^ 2)) ^ 2 := by
    have h4 : (firingRate p m s) ^ 2 * ((8 / p.L ^ 2) * (c_H * (Real.exp (2 * u ^ 2) / u ^ 2))) ≤
        2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdH_ge (by positivity))
          (sq_nonneg _)).trans (by rw [← hfano_eq]; exact hfano_lt.le)
    have hdiv := (le_div_iff₀ (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hp.1))
      (mul_pos hc_H (div_pos (Real.exp_pos _) (sq_pos_of_pos hu_pos))))).mpr h4
    refine hdiv.trans_eq ?_
    rw [show Real.exp (2 * u ^ 2) = (Real.exp (u ^ 2)) ^ 2 by
      rw [show 2 * u ^ 2 = (2 : ℕ) * u ^ 2 by norm_num, Real.exp_nat_mul], div_pow]
    field_simp [hp.1.ne', hc_H.ne', hu_pos.ne', (Real.exp_pos (u ^ 2)).ne']; ring
  have hrate_le : firingRate p m s ≤ C_mu * (u / Real.exp (u ^ 2)) := by
    have hsr := Real.sqrt_le_sqrt hmu_sq
    rwa [Real.sqrt_sq hrate_pos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hsr
  have hstd_le : firingStd p m s ≤ Real.sqrt (2 * firingRate p m s) := by
    rw [firingStd_def]; exact Real.sqrt_le_sqrt ((div_lt_iff₀ hrate_pos).mp hfano_lt).le
  have hu_sq : u * Real.sqrt (u / Real.exp (u ^ 2)) = Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hu_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg u)]; congr 1; ring
  have hstd_s_le : firingStd p m s / s ≤ C_s * Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) := by
    have hsr : firingStd p m s ≤ Real.sqrt (2 * C_mu) * Real.sqrt (u / Real.exp (u ^ 2)) :=
      hstd_le.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrate_le zero_le_two)).trans_eq
        (by rw [← mul_assoc 2 C_mu, Real.sqrt_mul (by positivity)]))
    rw [div_eq_mul_inv, ← one_div, inv_s_eq_const_mul_upperBound hp hm hs]
    exact (mul_le_mul_of_nonneg_right hsr (by positivity)).trans_eq
      (by dsimp [C_s]; rw [← hu_sq]; ring)
  have hchi_le : linearResponse p m s ≤ C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) := by
    have hstd_ge : Real.sqrt ((1 / 2) * firingRate p m s) ≤ firingStd p m s := by
      rw [firingStd_def]; exact Real.sqrt_le_sqrt ((lt_div_iff₀ hrate_pos).mp hfano_gt).le
    have hquot : (firingRate p m s) ^ 2 / firingStd p m s ≤
        Real.sqrt 2 * (firingRate p m s * Real.sqrt (firingRate p m s)) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hstd_ge).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
        field_simp [(Real.sqrt_pos.mpr hrate_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        exact (Real.sq_sqrt hrate_pos.le).symm)
    have hexp_rate : firingRate p m s * Real.exp (u ^ 2) ≤ C_mu * u :=
      (mul_le_mul_of_nonneg_right hrate_le (Real.exp_pos _).le).trans_eq
        (by field_simp [(Real.exp_pos (u ^ 2)).ne'])
    have hsr_rate : Real.sqrt (firingRate p m s) ≤
        Real.sqrt C_mu * Real.sqrt (u / Real.exp (u ^ 2)) :=
      (Real.sqrt_le_sqrt hrate_le).trans_eq (Real.sqrt_mul hC_mu.le _)
    rw [linearResponse_eq_closedForm hp m hs, show (s / firingStd p m s) *
        ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) * (dawsonG u - dawsonG v)) =
        (2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / firingStd p m s) *
          (dawsonG u - dawsonG v) by dsimp [u, v]; field_simp [hs.ne', hstd_pos.ne']]
    have hdg_nn : 0 ≤ dawsonG u - dawsonG v :=
      sub_nonneg.mpr (strictMono_dawsonG.monotone (lowerBound_lt_upperBound hp m hs).le)
    calc (2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / firingStd p m s) *
          (dawsonG u - dawsonG v)
        ≤ (2 / (p.L * Real.sqrt p.L)) *
            (Real.sqrt 2 * (firingRate p m s * Real.sqrt (firingRate p m s))) *
            (Real.sqrt Real.pi * Real.exp (u ^ 2)) := by have := hp.1; gcongr
      _ = (2 / (p.L * Real.sqrt p.L)) * (Real.sqrt 2 * Real.sqrt Real.pi) *
            ((firingRate p m s * Real.exp (u ^ 2)) * Real.sqrt (firingRate p m s)) := by ring
      _ ≤ (2 / (p.L * Real.sqrt p.L)) * (Real.sqrt 2 * Real.sqrt Real.pi) *
            ((C_mu * u) * (Real.sqrt C_mu * Real.sqrt (u / Real.exp (u ^ 2)))) := by
          have := hp.1; gcongr
      _ = C_chi * (u * Real.sqrt (u / Real.exp (u ^ 2))) := by dsimp [C_chi]; ring
      _ = C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) := by rw [hu_sq]
  exact ⟨hub1, hdH_ge, hrate_le, hstd_s_le, hchi_le⟩

private theorem sq_div_s_le_of_rate_le {p : LIFNeuron} (hp : p.Admissible) {m s C_mu : ℝ}
    (hm : m < p.Vth * p.L) (hs : 0 < s)
    (hrate_le : firingRate p m s ≤ C_mu * (upperBound p m s / Real.exp ((upperBound p m s) ^ 2))) :
    (firingRate p m s) ^ 2 / s ≤
      (C_mu ^ 2 * (Real.sqrt p.L / (p.Vth * p.L - m))) *
        ((upperBound p m s) ^ 3 / (Real.exp ((upperBound p m s) ^ 2)) ^ 2) := by
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  have hu_nn : 0 ≤ upperBound p m s := by
    rw [upperBound_def]; exact div_nonneg hA.le (by positivity)
  have hsq := (pow_le_pow_left₀ (firingRate_pos hp m hs).le hrate_le 2).trans_eq (mul_pow _ _ 2)
  rw [div_eq_mul_inv, ← one_div, inv_s_eq_const_mul_upperBound hp hm hs]
  exact (mul_le_mul_of_nonneg_right hsq
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hA.le) hu_nn)).trans_eq (by rw [div_pow]; ring)

/-! ### Subthreshold regime (`m < p.Vth * p.L`): all six partial derivatives vanish as `s → 0+` -/

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \mu / \partial \bar{\mu} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 44). -/
theorem tendsto_deriv_firingRate_mean_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingRate p x s) m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C_mu, _, _, _, _, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  let K : ℝ := (2 / (p.L * Real.sqrt p.L)) * C_mu ^ 2 *
    (Real.sqrt p.L / (p.Vth * p.L - m)) * Real.sqrt Real.pi
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_pow_div_exp_sq_atTop 3).comp (tendsto_upperBound_atTop_of_lt hp hm)).const_mul K))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev] with
    s (hs : 0 < s) ⟨_, _, hrate_le, _, _⟩ ⟨hdg0, _, hdg_ub, _, _, _⟩
  rw [deriv_firingRate_mean hp m hs, Real.norm_of_nonneg (by have := hdg0.le; positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sq_div_s_le_of_rate_le hp hm hs hrate_le)
    (by positivity)) hdg_ub hdg0.le (by positivity)).trans_eq ?_
  dsimp [K]; field_simp [(Real.exp_pos ((upperBound p m s) ^ 2)).ne']

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \mu / \partial \bar{\sigma} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 48). -/
theorem tendsto_deriv_firingRate_std_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingRate p m y) s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C_mu, _, _, _, _, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  let K : ℝ := (2 / p.L) * C_mu ^ 2 *
    (Real.sqrt p.L / (p.Vth * p.L - m)) * (Real.sqrt Real.pi + 1 / 2)
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_pow_div_exp_sq_atTop 4).comp (tendsto_upperBound_atTop_of_lt hp hm)).const_mul K))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev] with
    s (hs : 0 < s) ⟨_, _, hrate_le, _, _⟩ ⟨_, _, _, hudg0, hudg_ub, _⟩
  rw [deriv_firingRate_std hp m hs,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  have hudg_ub' : dawsonG (upperBound p m s) * upperBound p m s -
      dawsonG (lowerBound p m s) * lowerBound p m s ≤
      (Real.sqrt Real.pi + 1 / 2) * (upperBound p m s * Real.exp ((upperBound p m s) ^ 2)) := by
    linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sq_div_s_le_of_rate_le hp hm hs hrate_le)
    (by positivity)) hudg_ub' (by linarith) (by positivity)).trans_eq ?_
  dsimp [K]; field_simp [(Real.exp_pos ((upperBound p m s) ^ 2)).ne']

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \sigma / \partial \bar{\mu} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 52). -/
theorem tendsto_deriv_firingStd_mean_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ firingStd p x s) m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C_mu, C_s, _, _, _, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  obtain ⟨C_h1, _, _, _, hh_ev⟩ := eventually_dawsonH_ratios_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  let K : ℝ := (3 / (p.L * Real.sqrt p.L)) * C_s * C_mu * Real.sqrt Real.pi +
    (1 / (2 * Real.sqrt p.L)) * C_s * C_h1
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_sqrt_pow_div_exp_sq_atTop 11).comp
      (tendsto_upperBound_atTop_of_lt hp hm)).const_mul K))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev, hh_ev] with
    s (hs : 0 < s) ⟨hub1, _, hrate_le, hstd_s_le, _⟩ ⟨hdg0, _, hdg_ub, _, _, _⟩ ⟨hdh_ratio, _⟩
  set u := upperBound p m s
  set v := lowerBound p m s
  rw [deriv_firingStd_mean hp m hs, Real.norm_eq_abs]
  have hstd_s_pos : 0 < firingStd p m s / s := div_pos (firingStd_pos hp m hs) hs
  have hdH_pos : 0 < dawsonIntH u - dawsonIntH v :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hmu_dg : firingRate p m s * (dawsonG u - dawsonG v) ≤ (C_mu * Real.sqrt Real.pi) * u ^ 1 :=
    (mul_le_mul hrate_le hdg_ub hdg0.le (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos (u ^ 2)).ne'])
  have ht1 : (3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) * firingRate p m s *
      (dawsonG u - dawsonG v) ≤
      (3 / (p.L * Real.sqrt p.L)) * C_s * C_mu * Real.sqrt Real.pi *
        Real.sqrt (u ^ 11 / Real.exp (u ^ 2)) := by
    rw [mul_assoc _ (firingRate p m s)]
    calc (3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) *
          (firingRate p m s * (dawsonG u - dawsonG v))
        ≤ (3 / (p.L * Real.sqrt p.L)) * (C_s * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            ((C_mu * Real.sqrt Real.pi) * u ^ 1) := by
          have := mul_nonneg (firingRate_pos hp m hs).le hdg0.le; gcongr
      _ = ((3 / (p.L * Real.sqrt p.L)) * C_s * C_mu * Real.sqrt Real.pi) *
            (u ^ 1 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht2 : (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
      (|dawsonH u - dawsonH v| / (dawsonIntH u - dawsonIntH v)) ≤
      (1 / (2 * Real.sqrt p.L)) * C_s * C_h1 * Real.sqrt (u ^ 11 / Real.exp (u ^ 2)) :=
    calc (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
          (|dawsonH u - dawsonH v| / (dawsonIntH u - dawsonIntH v))
        ≤ (1 / (2 * Real.sqrt p.L)) * (C_s * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            (C_h1 * u ^ 3) := by gcongr
      _ = ((1 / (2 * Real.sqrt p.L)) * C_s * C_h1) *
            (u ^ 3 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos (mul_pos (mul_pos (by positivity) hstd_s_pos)
      (firingRate_pos hp m hs)) hdg0),
    abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos hdH_pos]
  dsimp [K]; linarith

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \sigma / \partial \bar{\sigma} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 59). -/
theorem tendsto_deriv_firingStd_std_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ firingStd p m y) s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C_mu, C_s, _, _, _, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  obtain ⟨_, C_h2, _, _, hh_ev⟩ := eventually_dawsonH_ratios_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  let K : ℝ := (3 / p.L) * C_s * C_mu * (Real.sqrt Real.pi + 1 / 2) + (1 / 2) * C_s * C_h2
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_sqrt_pow_div_exp_sq_atTop 11).comp
      (tendsto_upperBound_atTop_of_lt hp hm)).const_mul K))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev, hh_ev] with
    s (hs : 0 < s) ⟨hub1, _, hrate_le, hstd_s_le, _⟩ ⟨_, _, _, hudg0, hudg_ub, _⟩ ⟨_, hudh_ratio⟩
  set u := upperBound p m s
  set v := lowerBound p m s
  rw [deriv_firingStd_std hp m hs, Real.norm_eq_abs]
  have hstd_s_pos : 0 < firingStd p m s / s := div_pos (firingStd_pos hp m hs) hs
  have hdH_pos : 0 < dawsonIntH u - dawsonIntH v :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hmu_udg : firingRate p m s * (u * dawsonG u - v * dawsonG v) ≤
      (C_mu * (Real.sqrt Real.pi + 1 / 2)) * u ^ 2 :=
    (mul_le_mul hrate_le hudg_ub hudg0.le (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos (u ^ 2)).ne'])
  have ht1 : (3 / p.L) * (firingStd p m s / s) * firingRate p m s *
      (u * dawsonG u - v * dawsonG v) ≤
      (3 / p.L) * C_s * C_mu * (Real.sqrt Real.pi + 1 / 2) *
        Real.sqrt (u ^ 11 / Real.exp (u ^ 2)) := by
    rw [mul_assoc _ (firingRate p m s)]
    calc (3 / p.L) * (firingStd p m s / s) * (firingRate p m s * (u * dawsonG u - v * dawsonG v))
        ≤ (3 / p.L) * (C_s * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            ((C_mu * (Real.sqrt Real.pi + 1 / 2)) * u ^ 2) := by
          have := mul_nonneg (firingRate_pos hp m hs).le hudg0.le; gcongr
      _ = ((3 / p.L) * C_s * C_mu * (Real.sqrt Real.pi + 1 / 2)) *
            (u ^ 2 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht2 : (1 / 2) * (firingStd p m s / s) *
      (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v)) ≤
      (1 / 2) * C_s * C_h2 * Real.sqrt (u ^ 11 / Real.exp (u ^ 2)) :=
    calc (1 / 2) * (firingStd p m s / s) *
          (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v))
        ≤ (1 / 2) * (C_s * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) * (C_h2 * u ^ 4) := by gcongr
      _ = ((1 / 2) * C_s * C_h2) * (u ^ 4 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  rw [show (3 / p.L) * (firingStd p m s / s) * firingRate p m s * (dawsonG u * u - dawsonG v * v) -
      (1 / 2) * (firingStd p m s / s) *
        ((dawsonH u * u - dawsonH v * v) / (dawsonIntH u - dawsonIntH v)) =
      (3 / p.L) * (firingStd p m s / s) * firingRate p m s * (u * dawsonG u - v * dawsonG v) -
      (1 / 2) * (firingStd p m s / s) *
        ((u * dawsonH u - v * dawsonH v) / (dawsonIntH u - dawsonIntH v)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos (mul_pos (mul_pos (by positivity) hstd_s_pos)
      (firingRate_pos hp m hs)) hudg0),
    abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos hdH_pos]
  dsimp [K]; linarith

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \chi / \partial \bar{\mu} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 70). -/
theorem tendsto_deriv_linearResponse_mean_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible)
    {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun x ↦ linearResponse p x s) m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c_H, C_mu, _, C_chi, hc_H, hC_mu, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨_, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  obtain ⟨C_h1, _, _, _, hh_ev⟩ := eventually_dawsonH_ratios_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  let C_inv : ℝ := Real.sqrt p.L / (p.Vth * p.L - m)
  let K1 : ℝ := (1 / 2) * (2 / (p.L * Real.sqrt p.L)) * C_chi * C_mu * C_inv * Real.sqrt Real.pi
  let K2 : ℝ := (Real.sqrt 2 / p.L) * Real.sqrt (C_mu / c_H) * (Real.sqrt Real.pi + 1 / 2) * C_inv
  let K3 : ℝ := (1 / (2 * Real.sqrt p.L)) * C_chi * C_h1 * C_inv
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_sqrt_pow_div_exp_sq_atTop 13).comp
      (tendsto_upperBound_atTop_of_lt hp hm)).const_mul (K1 + K2 + K3)))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev, hh_ev] with
    s (hs : 0 < s) ⟨hub1, hdH_ge, hrate_le, _, hchi_le⟩
    ⟨hdg0, _, hdg_ub, hudg0, hudg_ub, _⟩ ⟨hdh_ratio, _⟩
  set u := upperBound p m s
  set v := lowerBound p m s
  rw [deriv_linearResponse_mean hp m hs, Real.norm_eq_abs]
  have hu_pos : 0 < u := by linarith
  have hrate_pos : 0 < firingRate p m s := firingRate_pos hp m hs
  have hchi_pos : 0 < linearResponse p m s := linearResponse_pos hp m hs
  have hdH_pos : 0 < dawsonIntH u - dawsonIntH v :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have ht1 : (1 / 2) * (linearResponse p m s / firingRate p m s) *
      ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) * (dawsonG u - dawsonG v)) ≤
      K1 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    rw [show (1 / 2) * (linearResponse p m s / firingRate p m s) *
        ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) * (dawsonG u - dawsonG v)) =
        (1 / 2) * (2 / (p.L * Real.sqrt p.L)) * linearResponse p m s *
          (firingRate p m s * (dawsonG u - dawsonG v)) * (1 / s) by
        field_simp [hrate_pos.ne', hs.ne'], inv_s_eq_const_mul_upperBound hp hm hs]
    have hmu_dg : firingRate p m s * (dawsonG u - dawsonG v) ≤ (C_mu * Real.sqrt Real.pi) * u :=
      (mul_le_mul hrate_le hdg_ub hdg0.le (by positivity)).trans_eq
        (by field_simp [(Real.exp_pos (u ^ 2)).ne'])
    calc (1 / 2) * (2 / (p.L * Real.sqrt p.L)) * linearResponse p m s *
          (firingRate p m s * (dawsonG u - dawsonG v)) * (C_inv * u)
        ≤ (1 / 2) * (2 / (p.L * Real.sqrt p.L)) * (C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            ((C_mu * Real.sqrt Real.pi) * u) * (C_inv * u) := by
          have := mul_nonneg hrate_pos.le hdg0.le; gcongr
      _ = K1 * (u ^ 2 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht2 : (Real.sqrt 2 / p.L) * Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) *
      (u * dawsonG u - v * dawsonG v) * (1 / s) ≤
      K2 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    have hquot : (firingRate p m s / (dawsonIntH u - dawsonIntH v)) * (Real.exp (u ^ 2)) ^ 2 ≤
        (C_mu / c_H) * (u ^ 3 / Real.exp (u ^ 2)) := by
      have hexp2 : Real.exp (2 * u ^ 2) = (Real.exp (u ^ 2)) ^ 2 := by
        rw [show 2 * u ^ 2 = (2 : ℕ) * u ^ 2 by norm_num, Real.exp_nat_mul]
      calc (firingRate p m s / (dawsonIntH u - dawsonIntH v)) * (Real.exp (u ^ 2)) ^ 2
          ≤ ((C_mu * (u / Real.exp (u ^ 2))) / (c_H * (Real.exp (2 * u ^ 2) / u ^ 2))) *
              (Real.exp (u ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hrate_le (by positivity) hdH_ge)
              (by positivity)
        _ = (C_mu / c_H) * (u ^ 3 / Real.exp (u ^ 2)) := by
            rw [hexp2]; field_simp [hc_H.ne', hu_pos.ne', (Real.exp_pos (u ^ 2)).ne']
    have hsr_prod : Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) *
        Real.exp (u ^ 2) ≤
        Real.sqrt (C_mu / c_H) * Real.sqrt (u ^ 3 / Real.exp (u ^ 2)) := by
      calc Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) * Real.exp (u ^ 2)
          = Real.sqrt ((firingRate p m s / (dawsonIntH u - dawsonIntH v)) *
              (Real.exp (u ^ 2)) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
        _ ≤ Real.sqrt ((C_mu / c_H) * (u ^ 3 / Real.exp (u ^ 2))) := Real.sqrt_le_sqrt hquot
        _ = _ := Real.sqrt_mul (div_nonneg hC_mu.le hc_H.le) _
    rw [inv_s_eq_const_mul_upperBound hp hm hs]
    calc (Real.sqrt 2 / p.L) * Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) *
          (u * dawsonG u - v * dawsonG v) * (C_inv * u)
        ≤ (Real.sqrt 2 / p.L) * Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) *
            ((Real.sqrt Real.pi + 1 / 2) * (u * Real.exp (u ^ 2))) * (C_inv * u) := by
          have := hudg0.le; gcongr
      _ = (Real.sqrt 2 / p.L) * (Real.sqrt Real.pi + 1 / 2) * C_inv * u ^ 2 *
            (Real.sqrt (firingRate p m s / (dawsonIntH u - dawsonIntH v)) * Real.exp (u ^ 2)) := by
          ring
      _ ≤ (Real.sqrt 2 / p.L) * (Real.sqrt Real.pi + 1 / 2) * C_inv * u ^ 2 *
            (Real.sqrt (C_mu / c_H) * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by gcongr
      _ = K2 * (u ^ 2 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht3 : (1 / (2 * Real.sqrt p.L)) * linearResponse p m s *
      (|dawsonH u - dawsonH v| / (dawsonIntH u - dawsonIntH v)) * (1 / s) ≤
      K3 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    rw [inv_s_eq_const_mul_upperBound hp hm hs]
    calc (1 / (2 * Real.sqrt p.L)) * linearResponse p m s *
          (|dawsonH u - dawsonH v| / (dawsonIntH u - dawsonIntH v)) * (C_inv * u)
        ≤ (1 / (2 * Real.sqrt p.L)) * (C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            (C_h1 * u ^ 3) * (C_inv * u) := by gcongr
      _ = K3 * (u ^ 4 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
  rw [abs_of_nonneg (by have := hdg0.le; positivity),
    abs_of_nonneg (by have := hudg0.le; positivity),
    abs_mul, abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos hdH_pos,
    abs_of_pos (one_div_pos.mpr hs)]
  linarith

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, $\partial \chi / \partial \bar{\sigma} \to 0$ as
$\bar{\sigma} \to 0^+$ (`derivatives.tex` line 73). -/
theorem tendsto_deriv_linearResponse_std_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ deriv (fun y ↦ linearResponse p m y) s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C_mu, _, C_chi, _, _, _, _, hmom⟩ := eventually_moments_subthreshold hp hm
  obtain ⟨C_g2, _, hdg_ev⟩ := eventually_dawsonG_bounds_subthreshold hp hm
  obtain ⟨_, C_h2, _, _, hh_ev⟩ := eventually_dawsonH_ratios_subthreshold hp hm
  have hL : 0 < p.L := hp.1
  have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  let C_inv : ℝ := Real.sqrt p.L / (p.Vth * p.L - m)
  let K1 : ℝ := (1 / 2) * (2 / p.L) * C_chi * C_mu * (Real.sqrt Real.pi + 1 / 2) * C_inv
  let K2 : ℝ := C_chi * (C_g2 / (Real.sqrt Real.pi / 4)) * C_inv
  let K3 : ℝ := (1 / 2) * C_chi * C_h2 * C_inv
  refine squeeze_zero_norm' ?_ (by simpa using
    (((tendsto_sqrt_pow_div_exp_sq_atTop 13).comp
      (tendsto_upperBound_atTop_of_lt hp hm)).const_mul (K1 + K2 + K3)))
  filter_upwards [self_mem_nhdsWithin, hmom, hdg_ev, hh_ev] with
    s (hs : 0 < s) ⟨hub1, _, hrate_le, _, hchi_le⟩
    ⟨hdg0, hdg_lb, _, hudg0, hudg_ub, hquad⟩ ⟨_, hudh_ratio⟩
  set u := upperBound p m s
  set v := lowerBound p m s
  rw [deriv_linearResponse_std hp m hs, Real.norm_eq_abs]
  have hrate_pos : 0 < firingRate p m s := firingRate_pos hp m hs
  have hchi_pos : 0 < linearResponse p m s := linearResponse_pos hp m hs
  have hdH_pos : 0 < dawsonIntH u - dawsonIntH v :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have ht1 : (1 / 2) * (linearResponse p m s / firingRate p m s) *
      ((2 / p.L) * ((firingRate p m s) ^ 2 / s) * (dawsonG u * u - dawsonG v * v)) ≤
      K1 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    rw [show (1 / 2) * (linearResponse p m s / firingRate p m s) *
        ((2 / p.L) * ((firingRate p m s) ^ 2 / s) * (dawsonG u * u - dawsonG v * v)) =
        (1 / 2) * (2 / p.L) * linearResponse p m s *
          (firingRate p m s * (u * dawsonG u - v * dawsonG v)) * (1 / s) by
        field_simp [hrate_pos.ne', hs.ne'], inv_s_eq_const_mul_upperBound hp hm hs]
    have hmu_udg : firingRate p m s * (u * dawsonG u - v * dawsonG v) ≤
        (C_mu * (Real.sqrt Real.pi + 1 / 2)) * u ^ 2 :=
      (mul_le_mul hrate_le hudg_ub hudg0.le (by positivity)).trans_eq
        (by field_simp [(Real.exp_pos (u ^ 2)).ne'])
    calc (1 / 2) * (2 / p.L) * linearResponse p m s *
          (firingRate p m s * (u * dawsonG u - v * dawsonG v)) * (C_inv * u)
        ≤ (1 / 2) * (2 / p.L) * (C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) *
            ((C_mu * (Real.sqrt Real.pi + 1 / 2)) * u ^ 2) * (C_inv * u) := by
          have := mul_nonneg hrate_pos.le hudg0.le; gcongr
      _ = K1 * (u ^ 3 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht2 : (linearResponse p m s / s) *
      (|2 * u ^ 2 * dawsonG u - 2 * v ^ 2 * dawsonG v + u - v| / (dawsonG u - dawsonG v)) ≤
      K2 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    have hratio_le :
        |2 * u ^ 2 * dawsonG u - 2 * v ^ 2 * dawsonG v + u - v| / (dawsonG u - dawsonG v) ≤
          (C_g2 / (Real.sqrt Real.pi / 4)) * u ^ 2 :=
      (div_le_div₀ (by positivity) hquad (by positivity) hdg_lb).trans_eq (by
        field_simp [(Real.exp_pos (u ^ 2)).ne', (show Real.sqrt Real.pi / 4 ≠ 0 by positivity)])
    rw [div_eq_mul_inv, ← one_div, inv_s_eq_const_mul_upperBound hp hm hs]
    calc linearResponse p m s * (C_inv * u) *
          (|2 * u ^ 2 * dawsonG u - 2 * v ^ 2 * dawsonG v + u - v| / (dawsonG u - dawsonG v))
        ≤ (C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) * (C_inv * u) *
            ((C_g2 / (Real.sqrt Real.pi / 4)) * u ^ 2) := by gcongr
      _ = K2 * (u ^ 3 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  have ht3 : (1 / 2) * (linearResponse p m s / s) *
      (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v)) ≤
      K3 * Real.sqrt (u ^ 13 / Real.exp (u ^ 2)) := by
    rw [show (1 / 2) * (linearResponse p m s / s) *
        (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v)) =
        (1 / 2) * (linearResponse p m s * (1 / s)) *
          (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v)) by ring,
      inv_s_eq_const_mul_upperBound hp hm hs]
    calc (1 / 2) * (linearResponse p m s * (C_inv * u)) *
          (|u * dawsonH u - v * dawsonH v| / (dawsonIntH u - dawsonIntH v))
        ≤ (1 / 2) * ((C_chi * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) * (C_inv * u)) *
            (C_h2 * u ^ 4) := by gcongr
      _ = K3 * (u ^ 5 * Real.sqrt (u ^ 3 / Real.exp (u ^ 2))) := by dsimp [K3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upow_mul_sqrt_u3_le hub1 (by omega)) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
  have hdg_nn : 0 ≤ dawsonG u * u - dawsonG v * v := by linarith
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * (linearResponse p m s / s) := by positivity
  rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos hdg0,
    abs_mul, abs_of_nonneg hhalf_nn, abs_div, abs_of_pos hdH_pos]
  linarith

end Papers.arxiv_2212_01480
