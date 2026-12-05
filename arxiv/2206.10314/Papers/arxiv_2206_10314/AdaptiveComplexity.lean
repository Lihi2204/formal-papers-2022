module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence
   Rates", arXiv:2206.10314, https://arxiv.org/abs/2206.10314, DOI:
   https://doi.org/10.1016/j.cma.2022.115582. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10314.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Adaptive Multilevel Monte Carlo Complexity Analysis

This module formalizes the multilevel mesh-hierarchy rate identities, asymptotic complexity
analysis across the three dimensional regimes ($d < 2p$, $d = 2p$, $d > 2p$), integer-level
oscillation bounds, tolerance-parameter remarks, and discrete adaptive error-indicator properties
from Beck, Liu, von Schwerin, and Tempone (*Goal-Oriented Adaptive Finite Element Multilevel Monte
Carlo with Convergence Rates*, `arXiv:2206.10314`).
-/

public section

namespace Papers.arxiv_2206_10314

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Private algebraic and analytic helpers -/

private lemma rpow_neg_two (x : ℝ) : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg_eq_inv_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_pow]

private lemma tendsto_rpow_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ α) (nhds 0) (nhds 0) := by
  simpa [Real.zero_rpow hα.ne'] using (Real.continuous_rpow_const hα.le).tendsto 0

private lemma tolSeq_pos {C tol₀ : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀) (ℓ : ℕ) :
    0 < tolSeq C tol₀ ℓ := by
  rw [tolSeq_apply]; exact mul_pos (pow_pos hC ℓ) htol₀

private lemma tolSeq_pred {C tol₀ : ℝ} (hC : C ≠ 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    tolSeq C tol₀ (ℓ - 1) = C⁻¹ * tolSeq C tol₀ ℓ := by
  cases ℓ with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel, tolSeq_apply, pow_succ]; field_simp [hC]

private lemma rpow_one_sub_div_add {a d p : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hp : 0 < p) :
    a * (a ^ (-(1 / (p + d)))) ^ p = a ^ (d / (p + d)) := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (neg_ne_zero.mpr (by positivity)), Real.zero_rpow hp.ne', mul_zero,
      Real.zero_rpow (by positivity)]
  · rw [← Real.rpow_mul hpos.le, mul_comm, ← Real.rpow_add_one hpos.ne']
    congr 1; field_simp [(add_pos hp hd).ne']; ring

private lemma hierarchyW_nonneg {C tol₀ d p e₂ : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀)
    (he₂ : 0 ≤ e₂) (ℓ : ℕ) : 0 ≤ hierarchyW C tol₀ d p e₂ ℓ := by
  cases ℓ with
  | zero => rw [hierarchyW_zero]; exact mul_nonneg he₂ (Real.rpow_nonneg htol₀.le _)
  | succ k =>
    rw [hierarchyW_succ]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (tolSeq_pos hC htol₀ _).le _)
      (add_nonneg zero_le_one (Real.rpow_nonneg hC.le _))) he₂

private lemma hierarchyConstK3_pos {e₂ v₁ : ℝ} (he₂ : 0 < e₂) (hv₁ : 0 < v₁) :
    0 < hierarchyConstK3 e₂ v₁ := by
  rw [hierarchyConstK3_apply]; exact mul_pos he₂ hv₁

private lemma hierarchyConstK5_pos {d p C θ Cξ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hθ : 0 < θ) (hCξ : 0 < Cξ) : 0 < hierarchyConstK5 d p C θ Cξ := by
  rw [hierarchyConstK5_apply]
  have hinv : 0 < C⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hC0).mpr hC1)
  have hpow : 0 < 1 + C ^ (d / p) := add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _)
  positivity

private lemma hierarchyConstK_pos_gt {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ)
    (hv₁ : 0 < v₁) (he₂ : 0 < e₂) : 0 < hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ := by
  rw [hierarchyConstK_apply, hierarchyConstK4_apply, ite_eq_right (not_lt.mpr hdp.le),
    ite_eq_right hdp.ne']
  have hα : 0 < d / (2 * p) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hdp)
  exact mul_pos (mul_pos (hierarchyConstK3_pos he₂ hv₁)
    (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)) _)))
    (hierarchyConstK5_pos hC0 hC1 hθ0 hCξ)

private lemma amlmcRealLevel_eq_div_log (C tol₀ θ tol : ℝ) :
    amlmcRealLevel C tol₀ θ tol = Real.log ((1 - θ) * tol / tol₀) / Real.log C := by
  rw [amlmcRealLevel_apply, Real.logb]

private lemma amlmcRealLevel_le_int (C tol₀ θ tol : ℝ) :
    amlmcRealLevel C tol₀ θ tol ≤ (amlmcIntLevel C tol₀ θ tol : ℝ) := by
  rw [amlmcIntLevel_apply]; exact Nat.le_ceil _

private lemma amlmcIntLevel_lt_add_one {C tol₀ θ tol : ℝ}
    (hL0 : 0 ≤ amlmcRealLevel C tol₀ θ tol) :
    (amlmcIntLevel C tol₀ θ tol : ℝ) < amlmcRealLevel C tol₀ θ tol + 1 := by
  rw [amlmcIntLevel_apply]; exact Nat.ceil_lt_add_one hL0

private lemma tendsto_amlmcRealLevel_atTop {C tol₀ θ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (amlmcRealLevel C tol₀ θ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlin : Tendsto (fun tol : ℝ ↦ (1 - θ) * tol / tol₀) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (((continuous_const.mul continuous_id).div_const tol₀).tendsto
      0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with tol htol
    exact div_pos (mul_pos (sub_pos.mpr hθ1) htol) htol₀
  have hdiv : Tendsto (fun tol : ℝ ↦ Real.log ((1 - θ) * tol / tol₀) / Real.log C)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [div_eq_mul_inv] using (Real.tendsto_log_nhdsGT_zero.comp hlin).atBot_mul_const_of_neg
      (inv_lt_zero.mpr (Real.log_neg hC0 hC1))
  exact hdiv.congr fun tol ↦ (amlmcRealLevel_eq_div_log C tol₀ θ tol).symm

private lemma tendsto_log_inv_atTop :
    Tendsto (fun tol : ℝ ↦ Real.log tol⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun tol ↦ by
    simp [Real.log_inv]

private lemma tendsto_amlmcRealLevel_div_log_inv {C tol₀ θ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦ amlmcRealLevel C tol₀ θ tol / Real.log tol⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / Real.log C)) := by
  set c : ℝ := Real.log ((1 - θ) / tol₀)
  have hconst : Tendsto (fun tol : ℝ ↦ c / (Real.log C * Real.log tol⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atBot
      (tendsto_log_inv_atTop.const_mul_atTop_of_neg (Real.log_neg hC0 hC1))
  have hlim : Tendsto (fun tol : ℝ ↦ c / (Real.log C * Real.log tol⁻¹) + (-1 / Real.log C))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / Real.log C)) := by
    simpa using hconst.add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol htol hlogpos
  have hlog_eq : Real.log ((1 - θ) * tol / tol₀) = c - Real.log tol⁻¹ := by
    rw [mul_div_right_comm, Real.log_mul (div_pos (sub_pos.mpr hθ1) htol₀).ne' htol.ne',
      Real.log_inv]; ring
  rw [amlmcRealLevel_eq_div_log, hlog_eq, sub_div, sub_div, div_div, div_right_comm,
    div_self hlogpos.ne']
  ring

private lemma tendsto_amlmcIntLevel_div_log_inv {C tol₀ θ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦ (amlmcIntLevel C tol₀ θ tol : ℝ) / Real.log tol⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / Real.log C)) := by
  have hreal := tendsto_amlmcRealLevel_div_log_inv hC0 hC1 htol₀ hθ1
  have hinv : Tendsto (fun tol : ℝ ↦ (1 : ℝ) / Real.log tol⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_inv_atTop
  have hupper : Tendsto (fun tol ↦
      amlmcRealLevel C tol₀ θ tol / Real.log tol⁻¹ + 1 / Real.log tol⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / Real.log C)) := by
    simpa using hreal.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hreal hupper ?_ ?_
  · filter_upwards [tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol hlog
    exact div_le_div_of_nonneg_right (amlmcRealLevel_le_int C tol₀ θ tol) hlog.le
  · filter_upwards [tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0),
      (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1).eventually
        (Filter.eventually_ge_atTop (0 : ℝ))] with tol hlog hL0
    rw [← add_div]; exact div_le_div_of_nonneg_right (amlmcIntLevel_lt_add_one hL0).le hlog.le

private lemma rpow_amlmcRealLevel {C tol₀ θ tol : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) (htol : 0 < tol) :
    C ^ amlmcRealLevel C tol₀ θ tol = (1 - θ) * tol / tol₀ := by
  rw [amlmcRealLevel_apply]
  exact Real.rpow_logb hC0 hC1.ne (div_pos (mul_pos (sub_pos.mpr hθ1) htol) htol₀)

private lemma tol0_mul_rpow_ratio {tol₀ θ tol r : ℝ} (htol₀ : 0 < tol₀) (hθ1 : θ < 1)
    (htol : 0 < tol) :
    tol₀ ^ (-r) * ((1 - θ) * tol / tol₀) ^ (-r) = (1 - θ) ^ (-r) * tol ^ (-r) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [Real.div_rpow (mul_pos h1θ htol).le htol₀.le, Real.mul_rpow h1θ.le htol.le,
    Real.rpow_neg htol₀.le, div_inv_eq_mul]
  calc (tol₀ ^ r)⁻¹ * ((1 - θ) ^ (-r) * tol ^ (-r) * tol₀ ^ r)
      = ((tol₀ ^ r)⁻¹ * tol₀ ^ r) * ((1 - θ) ^ (-r) * tol ^ (-r)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos htol₀ r).ne', one_mul]

private lemma amlmcGeometricSum_eq_gt {d p C L : ℝ} (hp : 0 < p) (hdp : 2 * p < d)
    (hC0 : 0 < C) (hC1 : C < 1) :
    amlmcGeometricSum d p C L =
      (C ^ ((1 - d / (2 * p)) * L) - 1) / (1 - C ^ (d / (2 * p) - 1)) := by
  rw [amlmcGeometricSum_apply, ite_eq_right hdp.ne']
  set α : ℝ := d / (2 * p) - 1
  have hα : 0 < α := sub_pos.mpr ((one_lt_div (by positivity)).mpr hdp)
  rw [show 1 - d / (2 * p) = -α by ring]
  have hCα_lt : C ^ α < 1 := Real.rpow_lt_one hC0.le hC1 hα
  have hCneg_gt : 1 < C ^ (-α) := by
    rw [Real.rpow_neg hC0.le]; exact (one_lt_inv₀ (Real.rpow_pos_of_pos hC0 α)).mpr hCα_lt
  have hmul : C ^ (-α) * C ^ α = 1 := by
    rw [← Real.rpow_add hC0, neg_add_cancel, Real.rpow_zero]
  rw [mul_div_assoc', div_eq_div_iff (sub_neg.mpr hCneg_gt).ne (sub_pos.mpr hCα_lt).ne']
  calc C ^ (-α) * (1 - C ^ (-α * L)) * (1 - C ^ α)
      = (C ^ (-α) - C ^ (-α) * C ^ α) * (1 - C ^ (-α * L)) := by ring
    _ = (C ^ (-α * L) - 1) * (1 - C ^ (-α)) := by rw [hmul]; ring

private lemma amlmcFactorT_div_rpow_eq_gt {d p C tol₀ θ V₀ v₁ tol L : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1)
    (htol : 0 < tol) :
    let α : ℝ := d / (2 * p) - 1
    let A : ℝ := Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)))
    let δ : ℝ := L - amlmcRealLevel C tol₀ θ tol
    amlmcFactorT d p C tol₀ V₀ v₁ L / tol ^ (2 - d / p) =
      tol₀ ^ (-(d / p)) *
        (A * tol ^ α + tol₀ *
          ((C ^ (-α * δ) * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α))) ^ 2 := by
  intro α A δ
  have hneg : 1 - d / (2 * p) = -α := by simp only [α]; ring
  have htol_pow : (tol ^ α) ^ 2 = (tol ^ (2 - d / p))⁻¹ := by
    rw [show 2 - d / p = -(2 * α) by simp only [α]; ring, Real.rpow_neg htol.le, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul htol.le]; congr 1; ring
  have hC_shift : C ^ ((1 - d / (2 * p)) * L) * tol ^ α =
      C ^ (-α * δ) * ((1 - θ) / tol₀) ^ (-α) := by
    rw [hneg, show L = amlmcRealLevel C tol₀ θ tol + δ by simp only [δ]; ring, mul_add,
      Real.rpow_add hC0, mul_comm (-α) (amlmcRealLevel C tol₀ θ tol), Real.rpow_mul hC0.le,
      rpow_amlmcRealLevel hC0 hC1 htol₀ hθ1 htol,
      show (1 - θ) * tol / tol₀ = ((1 - θ) / tol₀) * tol by ring,
      Real.mul_rpow (div_nonneg (sub_nonneg.mpr hθ1.le) htol₀.le) htol.le]
    have hcancel : tol ^ (-α) * tol ^ α = 1 := by
      rw [← Real.rpow_add htol, neg_add_cancel, Real.rpow_zero]
    calc ((1 - θ) / tol₀) ^ (-α) * tol ^ (-α) * C ^ (-α * δ) * tol ^ α
        = C ^ (-α * δ) * ((1 - θ) / tol₀) ^ (-α) * (tol ^ (-α) * tol ^ α) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [amlmcFactorT_apply, amlmcGeometricSum_eq_gt hp hdp hC0 hC1, mul_div_assoc]
  congr 1; rw [div_eq_mul_inv, ← htol_pow, ← mul_pow]; congr 1
  calc (A + tol₀ * ((C ^ ((1 - d / (2 * p)) * L) - 1) / (1 - C ^ α))) * tol ^ α
      = A * tol ^ α + tol₀ *
          ((C ^ ((1 - d / (2 * p)) * L) * tol ^ α - tol ^ α) / (1 - C ^ α)) := by ring
    _ = _ := by rw [hC_shift]

private lemma hierarchyConstK4_gt_sq_eq {d p C tol₀ θ V₀ v₁ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    let α : ℝ := d / (2 * p) - 1
    tol₀ ^ (-(d / p)) * (tol₀ * (((1 - θ) / tol₀) ^ (-α) / (1 - C ^ α))) ^ 2 =
      hierarchyConstK4 d p C tol₀ θ V₀ v₁ := by
  intro α
  rw [hierarchyConstK4_apply, ite_eq_right (not_lt.mpr hdp.le), ite_eq_right hdp.ne']
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [Real.div_rpow h1θ.le htol₀.le, mul_pow, div_pow, div_pow]
  have htol_pow : tol₀ ^ (-(d / p)) * (tol₀ ^ 2 / (tol₀ ^ (-α)) ^ 2) = 1 := by
    rw [← Real.rpow_natCast tol₀ 2, ← Real.rpow_natCast (tol₀ ^ (-α)) 2,
      ← Real.rpow_mul htol₀.le, ← Real.rpow_sub htol₀, ← Real.rpow_add htol₀,
      show -(d / p) + ((2 : ℕ) - -α * (2 : ℕ)) = 0 by
        simp only [α, Nat.cast_ofNat]; field_simp [hp.ne']; ring, Real.rpow_zero]
  have hθ_pow : ((1 - θ) ^ (-α)) ^ 2 = (1 - θ) ^ (2 - d / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1θ.le]
    congr 1; simp only [α, Nat.cast_ofNat]; field_simp [hp.ne']; ring
  calc tol₀ ^ (-(d / p)) *
        (tol₀ ^ 2 * (((1 - θ) ^ (-α)) ^ 2 / (tol₀ ^ (-α)) ^ 2 / (1 - C ^ α) ^ 2))
      = (tol₀ ^ (-(d / p)) * (tol₀ ^ 2 / (tol₀ ^ (-α)) ^ 2)) *
          ((1 - θ) ^ (-α)) ^ 2 * ((1 - C ^ α) ^ 2)⁻¹ := by ring
    _ = _ := by rw [htol_pow, one_mul, hθ_pow, rpow_neg_two]

private lemma tendsto_gt_work_model {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} {ι : Type*} {l : Filter ι}
    {t u : ι → ℝ} {u₀ : ℝ} (hp : 0 < p) (hdp : 2 * p < d) (htol₀ : 0 < tol₀) (hθ1 : θ < 1)
    (ht : Tendsto t l (nhds 0)) (hu : Tendsto u l (nhds u₀)) :
    let α : ℝ := d / (2 * p) - 1
    let A : ℝ := Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)))
    Tendsto (fun i ↦ (hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ) *
        (tol₀ ^ (-(d / p)) *
          (A * t i + tol₀ * ((u i * ((1 - θ) / tol₀) ^ (-α) - t i) / (1 - C ^ α))) ^ 2))
      l (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * u₀ ^ 2)) := by
  intro α A
  have hinner : Tendsto (fun i ↦
      A * t i + tol₀ * ((u i * ((1 - θ) / tol₀) ^ (-α) - t i) / (1 - C ^ α))) l
      (nhds (A * 0 + tol₀ * ((u₀ * ((1 - θ) / tol₀) ^ (-α) - 0) / (1 - C ^ α)))) :=
    ((tendsto_const_nhds (x := A)).mul ht).add
      ((tendsto_const_nhds (x := tol₀)).mul
        (((hu.mul tendsto_const_nhds).sub ht).div_const _))
  have hlim := (tendsto_const_nhds
      (x := hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ)).mul
    ((tendsto_const_nhds (x := tol₀ ^ (-(d / p)))).mul (hinner.pow 2))
  convert hlim using 1
  congr 1
  simp only [mul_zero, zero_add, sub_zero]
  rw [hierarchyConstK_apply,
    ← hierarchyConstK4_gt_sq_eq hp hdp htol₀ hθ1 (C := C) (V₀ := V₀) (v₁ := v₁)]
  ring

private lemma sum_range_succ_split (f : ℕ → ℝ) (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), f ℓ = f 0 + ∑ ℓ ∈ Ico 1 (L + 1), f ℓ := by
  rw [Finset.sum_range_succ', add_comm, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

private lemma hierarchyConstK_eq_mul_K4 (d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ) :
    hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ =
      (hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ) *
        hierarchyConstK4 d p C tol₀ θ V₀ v₁ := by
  rw [hierarchyConstK_apply]; ring

private lemma rpow_neg_alpha_sq {C d p : ℝ} (hC0 : 0 < C) (hp : p ≠ 0) :
    (C ^ (-(d / (2 * p) - 1))) ^ 2 = C ^ (2 - d / p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
  congr 1; simp only [Nat.cast_ofNat]; field_simp [hp]; ring

private lemma work_div_rpow_eq_factorT_div {a b tol d p : ℝ} (htol : 0 < tol) :
    (a / tol ^ 2 * b) / tol ^ (-(d / p)) = a * (b / tol ^ (2 - d / p)) := by
  have hpow : tol ^ 2 * tol ^ (-(d / p)) = tol ^ (2 - d / p) := by
    rw [← Real.rpow_natCast tol 2, ← Real.rpow_add htol, Nat.cast_ofNat, sub_eq_add_neg]
  rw [← hpow]; ring

private lemma sum_hierarchyW_tail_eq {d p C tol₀ e₂ : ℝ} (hd : 0 < d) (hp : 0 < p) (hC0 : 0 < C)
    (hC1 : C < 1) (htol₀ : 0 < tol₀) (L : ℕ) :
    ∑ ℓ ∈ Ico 1 (L + 1), hierarchyW C tol₀ d p e₂ ℓ =
      e₂ * (1 + C ^ (d / p)) * tol₀ ^ (-(d / p)) *
        ((C ^ (-(d / p) * (L : ℝ)) - 1) / (1 - C ^ (d / p))) := by
  set r : ℝ := C ^ (d / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hC0 _
  have hr_lt : r < 1 := Real.rpow_lt_one hC0.le hC1 (div_pos hd hp)
  have hr_ne : r⁻¹ ≠ 1 := ((one_lt_inv₀ hr_pos).mpr hr_lt).ne'
  have hterm : ∀ ℓ ∈ Ico 1 (L + 1),
      hierarchyW C tol₀ d p e₂ ℓ = (e₂ * (1 + r) * tol₀ ^ (-(d / p))) * (r⁻¹) ^ ℓ := fun ℓ hℓ ↦ by
    cases ℓ with
    | zero => exact absurd (Finset.mem_Ico.mp hℓ).1 (by norm_num)
    | succ k =>
      rw [hierarchyW_succ, tolSeq_apply, Real.mul_rpow (pow_nonneg hC0.le _) htol₀.le,
        ← Real.rpow_natCast C (k + 1), ← Real.rpow_mul hC0.le,
        show (r⁻¹) ^ (k + 1) = C ^ (((k + 1 : ℕ) : ℝ) * -(d / p)) by
          simp only [r]
          rw [← Real.rpow_neg hC0.le, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC0.le]
          congr 1; ring]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hshift : ∑ ℓ ∈ Ico 1 (L + 1), (r⁻¹) ^ ℓ = r⁻¹ * ∑ k ∈ range L, (r⁻¹) ^ k := by
    rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, pow_succ']
  have hrL : (r⁻¹) ^ L = C ^ (-(d / p) * (L : ℝ)) := by
    simp only [r]
    rw [← Real.rpow_neg hC0.le, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC0.le]
  rw [hshift, geom_sum_eq hr_ne, hrL]
  field_simp [hr_pos.ne', sub_ne_zero.mpr hr_ne, (sub_pos.mpr hr_lt).ne']

private lemma tendsto_upperSeq_zero {C tol₀ θ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun n : ℕ ↦ (tol₀ / (1 - θ)) * C ^ ((n : ℝ) + 1 / ((n : ℝ) + 2)))
      atTop (nhds 0) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine squeeze_zero (g := fun n : ℕ ↦ (tol₀ / (1 - θ)) * C ^ n)
    (fun n ↦ (mul_pos (div_pos htol₀ h1θ) (Real.rpow_pos_of_pos hC0 _)).le) (fun n ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1).const_mul (tol₀ / (1 - θ)))
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg htol₀.le h1θ.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hC0 hC1.le (le_add_of_nonneg_right (by positivity))

private lemma tendsto_amlmcFactorT_lt {d p C tol₀ θ V₀ v₁ : ℝ} (hp : 0 < p) (hdp : d < 2 * p)
    (hC0 : 0 < C) (hC1 : C < 1) :
    Tendsto (fun L : ℝ ↦ amlmcFactorT d p C tol₀ V₀ v₁ L) atTop
      (nhds (hierarchyConstK4 d p C tol₀ θ V₀ v₁)) := by
  have hβ : 0 < 1 - d / (2 * p) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hdp)
  have hpow0 : Tendsto (fun L : ℝ ↦ C ^ ((1 - d / (2 * p)) * L)) atTop (nhds 0) := by
    have hlog_neg : Real.log C * (1 - d / (2 * p)) < 0 :=
      mul_neg_of_neg_of_pos (Real.log_neg hC0 hC1) hβ
    refine (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlog_neg)).congr
      fun L ↦ by simp only [Function.comp_apply, id_eq]; rw [Real.rpow_def_of_pos hC0, mul_assoc]
  have hS : Tendsto (fun L : ℝ ↦ amlmcGeometricSum d p C L) atTop
      (nhds (C ^ (1 - d / (2 * p)) / (1 - C ^ (1 - d / (2 * p))))) := by
    have hlim : Tendsto (fun L : ℝ ↦
        C ^ (1 - d / (2 * p)) * ((1 - C ^ ((1 - d / (2 * p)) * L)) /
          (1 - C ^ (1 - d / (2 * p))))) atTop
        (nhds (C ^ (1 - d / (2 * p)) * ((1 - 0) / (1 - C ^ (1 - d / (2 * p)))))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hpow0).div_const _)
    rw [sub_zero, mul_one_div] at hlim
    exact hlim.congr fun L ↦ by rw [amlmcGeometricSum_apply, ite_eq_right hdp.ne]
  simp only [amlmcFactorT_apply, hierarchyConstK4_apply, ite_eq_left hdp]
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hS)).pow 2)

private lemma tendsto_amlmcFactorT_eq_of_ratio {d p C tol₀ θ V₀ v₁ : ℝ} (hd : d = 2 * p)
    (hp : 0 < p) (htol₀ : 0 < tol₀) {Lfun : ℝ → ℝ}
    (hL : Tendsto (fun tol ↦ Lfun tol / Real.log tol⁻¹) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-1 / Real.log C))) :
    Tendsto (fun tol ↦ amlmcFactorT d p C tol₀ V₀ v₁ (Lfun tol) / (Real.log tol⁻¹) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK4 d p C tol₀ θ V₀ v₁)) := by
  set A : ℝ := Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)))
  have hA0 : Tendsto (fun tol : ℝ ↦ A / Real.log tol⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_inv_atTop
  have hlim : Tendsto (fun tol : ℝ ↦
      tol₀ ^ (-(d / p)) * (A / Real.log tol⁻¹ + tol₀ * (Lfun tol / Real.log tol⁻¹)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tol₀ ^ (-(d / p)) * (0 + tol₀ * (-1 / Real.log C)) ^ 2)) :=
    tendsto_const_nhds.mul ((hA0.add (tendsto_const_nhds.mul hL)).pow 2)
  have htarget : tol₀ ^ (-(d / p)) * (0 + tol₀ * (-1 / Real.log C)) ^ 2 =
      hierarchyConstK4 d p C tol₀ θ V₀ v₁ := by
    rw [hierarchyConstK4_apply, ite_eq_right (not_lt.mpr hd.ge), ite_eq_left hd,
      show d / p = 2 by rw [hd]; field_simp [hp.ne'], rpow_neg_two, zero_add, mul_pow, div_pow,
      neg_one_sq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 htol₀.ne'), one_mul, one_div,
      rpow_neg_two]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol _
  rw [amlmcFactorT_apply, amlmcGeometricSum_apply, ite_eq_left hd, mul_div_assoc, ← div_pow,
    add_div, mul_div_assoc]

/-! ### Section 1: Multilevel Hierarchy Rates and $K_3$ in Cases (i) and (ii) -/

/-- The leading-order bias difference between consecutive levels of a tolerance-scaled mesh
family factors as $\mathrm{TOL}_\ell (C^{-1} - 1) K_1(\omega)$. -/
theorem scaledMeshFamily_diff_eq {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    {C tol₀ p : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀) (hp : 0 < p) (ρ f : D → Ω → ℝ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : Ω) (hf : ∀ᵐ x ∂ν, 0 ≤ f x ω) :
    ∫ x, ρ x ω * ((scaledMeshFamily C tol₀ p f (ℓ - 1) x ω) ^ p -
      (scaledMeshFamily C tol₀ p f ℓ x ω) ^ p) ∂ν =
      tolSeq C tol₀ ℓ * (C⁻¹ - 1) * hierarchyK1 ν p ρ f ω := by
  have htℓ := tolSeq_pos hC htol₀ ℓ
  have htp := tolSeq_pos hC htol₀ (ℓ - 1)
  have hcongr : (fun x ↦ ρ x ω * ((scaledMeshFamily C tol₀ p f (ℓ - 1) x ω) ^ p -
      (scaledMeshFamily C tol₀ p f ℓ x ω) ^ p)) =ᵐ[ν]
      (fun x ↦ (tolSeq C tol₀ ℓ * (C⁻¹ - 1)) * (ρ x ω * (f x ω) ^ p)) := by
    filter_upwards [hf] with x hx
    rw [scaledMeshFamily_apply, scaledMeshFamily_apply,
      Real.mul_rpow (Real.rpow_nonneg htp.le _) hx, Real.mul_rpow (Real.rpow_nonneg htℓ.le _) hx,
      ← Real.rpow_mul htp.le, ← Real.rpow_mul htℓ.le, one_div_mul_cancel hp.ne', Real.rpow_one,
      Real.rpow_one, tolSeq_pred hC.ne' hℓ]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, hierarchyK1_apply]

/-- The single-level element-count integral of a tolerance-scaled mesh family scales as
$\mathrm{TOL}_\ell^{-d/p} K_2(\omega)$. -/
theorem scaledMeshFamily_work_eq {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    {C tol₀ d p : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀) (f : D → Ω → ℝ)
    (ℓ : ℕ) (ω : Ω) (hf : ∀ᵐ x ∂ν, 0 ≤ f x ω) :
    ∫ x, (scaledMeshFamily C tol₀ p f ℓ x ω) ^ (-d) ∂ν =
      (tolSeq C tol₀ ℓ) ^ (-(d / p)) * hierarchyK2 ν d f ω := by
  have htℓ := tolSeq_pos hC htol₀ ℓ
  have hcongr : (fun x ↦ (scaledMeshFamily C tol₀ p f ℓ x ω) ^ (-d)) =ᵐ[ν]
      (fun x ↦ (tolSeq C tol₀ ℓ) ^ (-(d / p)) * (f x ω) ^ (-d)) := by
    filter_upwards [hf] with x hx
    rw [scaledMeshFamily_apply, Real.mul_rpow (Real.rpow_nonneg htℓ.le _) hx,
      ← Real.rpow_mul htℓ.le, show 1 / p * -d = -(d / p) by ring]
  rw [integral_congr_ae hcongr, integral_const_mul, hierarchyK2_apply]

/-- The modeled level variance for $\ell \ge 1$ equals `hierarchyV` applied to
$\mathrm{Var}(K_1)$. -/
theorem variance_scaledMeshFamily_diff_eq {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (C tol₀ p V₀ : ℝ) (ρ f : D → Ω → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    variance (fun ω ↦ tolSeq C tol₀ ℓ * (C⁻¹ - 1) * hierarchyK1 ν p ρ f ω) μ =
      hierarchyV C tol₀ V₀ (variance (hierarchyK1 ν p ρ f) μ) ℓ := by
  cases ℓ with
  | zero => omega
  | succ k => rw [variance_const_mul, mul_pow, hierarchyV_succ]

/-- The expected two-mesh per-sample work at level $\ell \ge 1$ equals `hierarchyW` applied to
$\mathbb{E}[K_2]$. -/
theorem meanWork_scaledMeshFamily_pair_eq {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) {C tol₀ d p : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀)
    (f : D → Ω → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∫ ω, (tolSeq C tol₀ ℓ) ^ (-(d / p)) * hierarchyK2 ν d f ω ∂μ) +
      (∫ ω, (tolSeq C tol₀ (ℓ - 1)) ^ (-(d / p)) * hierarchyK2 ν d f ω ∂μ) =
      hierarchyW C tol₀ d p (∫ ω, hierarchyK2 ν d f ω ∂μ) ℓ := by
  cases ℓ with
  | zero => omega
  | succ k =>
    have ht := tolSeq_pos hC htol₀ (k + 1)
    rw [integral_const_mul, integral_const_mul, hierarchyW_succ]
    have hpred : (tolSeq C tol₀ k) ^ (-(d / p)) =
        C ^ (d / p) * (tolSeq C tol₀ (k + 1)) ^ (-(d / p)) := by
      have h1 : tolSeq C tol₀ k = C⁻¹ * tolSeq C tol₀ (k + 1) := by
        simpa using tolSeq_pred hC.ne' (Nat.succ_pos k)
      rw [h1, Real.mul_rpow (inv_nonneg.mpr hC.le) ht.le, Real.inv_rpow hC.le,
        Real.rpow_neg hC.le, inv_inv]
    simp only [Nat.add_sub_cancel]; rw [hpred]; ring

/-- Product identity for $V_\ell W_\ell$ at all levels $\ell \ge 1$. -/
theorem hierarchyV_mul_hierarchyW_eq {C tol₀ d p V₀ v₁ e₂ : ℝ} (hC : 0 < C) (htol₀ : 0 < tol₀)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    hierarchyV C tol₀ V₀ v₁ ℓ * hierarchyW C tol₀ d p e₂ ℓ =
      tol₀ ^ (2 - d / p) * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) * v₁ * e₂ *
        C ^ ((2 - d / p) * (ℓ : ℝ)) := by
  cases ℓ with
  | zero => omega
  | succ k =>
    rw [hierarchyV_succ, hierarchyW_succ]
    have ht := tolSeq_pos hC htol₀ (k + 1)
    have hpow : (tolSeq C tol₀ (k + 1)) ^ 2 * (tolSeq C tol₀ (k + 1)) ^ (-(d / p)) =
        tol₀ ^ (2 - d / p) * C ^ ((2 - d / p) * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (tolSeq C tol₀ (k + 1)) 2, ← Real.rpow_add ht,
        show ((2 : ℕ) : ℝ) + -(d / p) = 2 - d / p by norm_num; ring,
        tolSeq_apply, Real.mul_rpow (pow_nonneg hC.le _) htol₀.le,
        ← Real.rpow_natCast C (k + 1), ← Real.rpow_mul hC.le, mul_comm ((k + 1 : ℕ) : ℝ),
        mul_comm (C ^ _)]
    calc (tolSeq C tol₀ (k + 1)) ^ 2 * (C⁻¹ - 1) ^ 2 * v₁ *
          ((tolSeq C tol₀ (k + 1)) ^ (-(d / p)) * (1 + C ^ (d / p)) * e₂)
        = ((tolSeq C tol₀ (k + 1)) ^ 2 * (tolSeq C tol₀ (k + 1)) ^ (-(d / p))) *
            ((C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) * v₁ * e₂) := by ring
      _ = _ := by rw [hpow]; ring

/-- The modeled multilevel hierarchy $(V_\ell, \mathrm{TOL}_\ell, W_\ell)$ satisfies the standard
geometric MLMC complexity assumption with $\kappa = C^{-1}$, $q_s = 2$, $q_w = 1$, and
$\gamma = d / p$. -/
theorem hierarchy_satisfies_assumption2 {C tol₀ d p V₀ v₁ e₂ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hd : 0 < d) (hp : 0 < p) (hV₀ : 0 < V₀) (hv₁ : 0 ≤ v₁) (he₂ : 0 < e₂) :
    MLMCComplexityAssumption C⁻¹ 2 1 (d / p)
      (max V₀ (tol₀ ^ 2 * (C⁻¹ - 1) ^ 2 * v₁))
      tol₀
      (tol₀ ^ (-(d / p)) * (1 + C ^ (d / p)) * e₂)
      (hierarchyV C tol₀ V₀ v₁) (tolSeq C tol₀) (hierarchyW C tol₀ d p e₂) := by
  have hinv_pos : 0 < C⁻¹ := inv_pos.mpr hC0
  have hCdp : 0 < 1 + C ^ (d / p) := add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _)
  refine ⟨(one_lt_inv₀ hC0).mpr hC1, by norm_num, by norm_num, div_pos hd hp,
    by linarith [min_le_left (2 : ℝ) (d / p)], lt_of_lt_of_le hV₀ (le_max_left _ _), htol₀,
    by positivity, ?_, ?_, ?_⟩
  · intro ℓ
    cases ℓ with
    | zero =>
      rw [hierarchyV_zero]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact ⟨hV₀.le, le_max_left _ _⟩
    | succ k =>
      rw [hierarchyV_succ]
      have hpow : (C ^ (k + 1)) ^ 2 = (C⁻¹) ^ (-(2 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        rw [Real.inv_rpow hC0.le, neg_mul, Real.rpow_neg hC0.le, inv_inv,
          ← Real.rpow_natCast C (k + 1), ← Real.rpow_natCast (C ^ ((k + 1 : ℕ) : ℝ)) 2,
          ← Real.rpow_mul hC0.le]; congr 1; simp [mul_comm]
      refine ⟨by positivity, ?_⟩
      rw [tolSeq_apply, mul_pow, hpow]
      calc (C⁻¹) ^ (-(2 : ℝ) * ((k + 1 : ℕ) : ℝ)) * tol₀ ^ 2 * (C⁻¹ - 1) ^ 2 * v₁
          = (tol₀ ^ 2 * (C⁻¹ - 1) ^ 2 * v₁) * (C⁻¹) ^ (-(2 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hinv_pos.le _)
  · intro ℓ
    rw [tolSeq_apply, abs_of_pos (mul_pos (pow_pos hC0 ℓ) htol₀),
      show C ^ ℓ = (C⁻¹) ^ (-(1 : ℝ) * (ℓ : ℝ)) by
        rw [Real.inv_rpow hC0.le, neg_mul, one_mul, Real.rpow_neg hC0.le, inv_inv,
          Real.rpow_natCast], mul_comm]
  · intro ℓ
    refine ⟨hierarchyW_nonneg hC0 htol₀ he₂.le ℓ, ?_⟩
    cases ℓ with
    | zero =>
      rw [hierarchyW_zero]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ 1 + C ^ (d / p) := le_add_of_nonneg_right (Real.rpow_nonneg hC0.le _)
      have hle : tol₀ ^ (-(d / p)) * 1 * e₂ ≤ tol₀ ^ (-(d / p)) * (1 + C ^ (d / p)) * e₂ := by
        gcongr
      linarith
    | succ k =>
      rw [hierarchyW_succ, tolSeq_apply, Real.mul_rpow (pow_nonneg hC0.le _) htol₀.le,
        show (C ^ (k + 1)) ^ (-(d / p)) = (C⁻¹) ^ (d / p * ((k + 1 : ℕ) : ℝ)) by
          rw [Real.inv_rpow hC0.le, ← Real.rpow_neg hC0.le, ← Real.rpow_natCast C (k + 1),
            ← Real.rpow_mul hC0.le]; congr 1; ring]
      exact le_of_eq (by ring)

/-- Explicit formula for the problem-dependent constant $K_3 = \mathbb{E}[K_2]\,\mathrm{Var}(K_1)$
in the fully adaptive regime (case (i)), expressed in terms of the joint quasi-norm of $\rho$ and
the coefficient of variation of $Y_i(\omega) = \int_{\mathcal{D}} \rho(x;\omega)^{d/(p+d)}\,dx$. -/
theorem hierarchyConstK3_case_i {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) [SFinite ν] [SFinite μ] {d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ρ : D → Ω → ℝ) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hint : Integrable (Function.uncurry fun x ω ↦ (ρ x ω) ^ (d / (p + d))) (ν.prod μ))
    (hI : 0 < ∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν) :
    let I := ∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν
    let f : D → Ω → ℝ := fun x ω ↦ I ^ (-(1 / p)) * (ρ x ω) ^ (-(1 / (p + d)))
    let Y : Ω → ℝ := fun ω ↦ ∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν
    (∀ ω, hierarchyK1 ν p ρ f ω = Y ω / ∫ ω', Y ω' ∂μ) ∧
      variance (hierarchyK1 ν p ρ f) μ = (coeffOfVariation μ Y) ^ 2 ∧
      (∫ ω, hierarchyK2 ν d f ω ∂μ) = errorDensityQuasiNorm ν μ d p ρ ^ (d / p) ∧
      hierarchyConstK3 (∫ ω, hierarchyK2 ν d f ω ∂μ) (variance (hierarchyK1 ν p ρ f) μ) =
        errorDensityQuasiNorm ν μ d p ρ ^ (d / p) * (coeffOfVariation μ Y) ^ 2 := by
  intro I f Y
  have hswap : ∫ ω', Y ω' ∂μ = I := by simpa only [Y, I] using (integral_integral_swap hint).symm
  have hK1 : ∀ ω, hierarchyK1 ν p ρ f ω = Y ω / ∫ ω', Y ω' ∂μ := fun ω ↦ by
    rw [hierarchyK1_apply, hswap]
    have hfun : (fun x ↦ ρ x ω * (f x ω) ^ p) = (fun x ↦ I⁻¹ * (ρ x ω) ^ (d / (p + d))) := by
      ext x; simp only [f]
      rw [Real.mul_rpow (Real.rpow_nonneg hI.le _) (Real.rpow_nonneg (hρ x ω) _),
        ← Real.rpow_mul hI.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one,
        ← mul_assoc, mul_comm (ρ x ω), mul_assoc, rpow_one_sub_div_add (hρ x ω) hd hp]
    rw [hfun, integral_const_mul]; exact (div_eq_inv_mul (Y ω) I).symm
  have hvar : variance (hierarchyK1 ν p ρ f) μ = (coeffOfVariation μ Y) ^ 2 := by
    rw [show hierarchyK1 ν p ρ f = fun ω ↦ (∫ ω', Y ω' ∂μ)⁻¹ * Y ω by
      ext ω; rw [hK1 ω, div_eq_inv_mul], variance_const_mul, coeffOfVariation_apply, div_pow,
      Real.sq_sqrt (variance_nonneg Y μ), inv_pow, div_eq_inv_mul]
  have hK2 : (∫ ω, hierarchyK2 ν d f ω ∂μ) = errorDensityQuasiNorm ν μ d p ρ ^ (d / p) := by
    have hK2_pt : ∀ ω, hierarchyK2 ν d f ω = I ^ (d / p) * Y ω := fun ω ↦ by
      rw [hierarchyK2_apply]
      have hfun : (fun x ↦ (f x ω) ^ (-d)) =
          (fun x ↦ I ^ (d / p) * (ρ x ω) ^ (d / (p + d))) := by
        ext x; simp only [f]
        rw [Real.mul_rpow (Real.rpow_nonneg hI.le _) (Real.rpow_nonneg (hρ x ω) _),
          ← Real.rpow_mul hI.le, ← Real.rpow_mul (hρ x ω),
          show -(1 / p) * -d = d / p by ring, show -(1 / (p + d)) * -d = d / (p + d) by ring]
      rw [hfun, integral_const_mul]
    simp_rw [hK2_pt]; rw [integral_const_mul, hswap]
    have hqn : errorDensityQuasiNorm ν μ d p ρ = I ^ ((p + d) / d) := by
      rw [errorDensityQuasiNorm_apply]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp; rw [abs_of_nonneg (hρ x ω)]))
    rw [hqn, ← Real.rpow_mul hI.le, ← Real.rpow_add_one hI.ne']
    congr 1; field_simp [hd.ne', hp.ne']; ring
  exact ⟨hK1, hvar, hK2, by rw [hierarchyConstK3_apply, hK2, hvar]⟩

/-- Explicit formula for the problem-dependent constant $K_3 = \mathbb{E}[K_2]\,\mathrm{Var}(K_1)$
under adaptive selection of spatially uniform meshes (case (ii)). -/
theorem hierarchyConstK3_case_ii {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) {d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ρ : D → Ω → ℝ) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ ω, (∫ x, ρ x ω ∂ν) ^ (d / (p + d)) ∂μ) :
    let Y : Ω → ℝ := fun ω ↦ (∫ x, ρ x ω ∂ν) ^ (d / (p + d))
    let I := ∫ ω, Y ω ∂μ
    let f : D → Ω → ℝ := fun _ ω ↦ (∫ x, ρ x ω ∂ν) ^ (-(1 / (p + d))) / I ^ (1 / p)
    (∀ ω, hierarchyK1 ν p ρ f ω = Y ω / ∫ ω', Y ω' ∂μ) ∧
      variance (hierarchyK1 ν p ρ f) μ = (coeffOfVariation μ Y) ^ 2 ∧
      (∫ ω, hierarchyK2 ν d f ω ∂μ) =
        (∫ _ : D, (1 : ℝ) ∂ν) * errorDensitySpatialL1QuasiNorm ν μ d p ρ ^ (d / p) ∧
      hierarchyConstK3 (∫ ω, hierarchyK2 ν d f ω ∂μ) (variance (hierarchyK1 ν p ρ f) μ) =
        (∫ _ : D, (1 : ℝ) ∂ν) * errorDensitySpatialL1QuasiNorm ν μ d p ρ ^ (d / p) *
          (coeffOfVariation μ Y) ^ 2 := by
  intro Y I f
  have hS_nn : ∀ ω, 0 ≤ ∫ x, ρ x ω ∂ν := fun ω ↦ integral_nonneg fun x ↦ hρ x ω
  have hK1 : ∀ ω, hierarchyK1 ν p ρ f ω = Y ω / ∫ ω', Y ω' ∂μ := fun ω ↦ by
    rw [hierarchyK1_apply]; simp only [f]
    rw [integral_mul_const, Real.div_rpow (Real.rpow_nonneg (hS_nn ω) _) (Real.rpow_nonneg hI.le _),
      ← Real.rpow_mul hI.le, one_div_mul_cancel hp.ne', Real.rpow_one,
      mul_div_assoc', rpow_one_sub_div_add (hS_nn ω) hd hp]
  have hvar : variance (hierarchyK1 ν p ρ f) μ = (coeffOfVariation μ Y) ^ 2 := by
    rw [show hierarchyK1 ν p ρ f = fun ω ↦ (∫ ω', Y ω' ∂μ)⁻¹ * Y ω by
      ext ω; rw [hK1 ω, div_eq_inv_mul], variance_const_mul, coeffOfVariation_apply, div_pow,
      Real.sq_sqrt (variance_nonneg Y μ), inv_pow, div_eq_inv_mul]
  have hK2 : (∫ ω, hierarchyK2 ν d f ω ∂μ) =
      (∫ _ : D, (1 : ℝ) ∂ν) * errorDensitySpatialL1QuasiNorm ν μ d p ρ ^ (d / p) := by
    have hK2_pt : ∀ ω, hierarchyK2 ν d f ω = (∫ _ : D, (1 : ℝ) ∂ν) * (I ^ (d / p) * Y ω) :=
      fun ω ↦ by
        rw [hierarchyK2_apply]; simp only [f]
        rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
        congr 1
        rw [Real.div_rpow (Real.rpow_nonneg (hS_nn ω) _) (Real.rpow_nonneg hI.le _),
          ← Real.rpow_mul (hS_nn ω), ← Real.rpow_mul hI.le,
          show -(1 / (p + d)) * -d = d / (p + d) by ring,
          show 1 / p * -d = -(d / p) by ring, Real.rpow_neg hI.le, div_inv_eq_mul, mul_comm]
    simp_rw [hK2_pt]; rw [integral_const_mul, integral_const_mul]
    congr 1
    have hqn : errorDensitySpatialL1QuasiNorm ν μ d p ρ = I ^ ((p + d) / d) := by
      rw [errorDensitySpatialL1QuasiNorm_apply]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp [Y]; congr 1
        exact integral_congr_ae (Eventually.of_forall fun x ↦ abs_of_nonneg (hρ x ω)))
    rw [hqn, ← Real.rpow_mul hI.le, ← Real.rpow_add_one hI.ne']
    congr 1; field_simp [hd.ne', hp.ne']; ring
  exact ⟨hK1, hvar, hK2, by rw [hierarchyConstK3_apply, hK2, hvar]⟩

/-! ### Section 2: Algebraic Identity and Asymptotic Complexity -/

/-- For every natural number $L$, the finite geometric sum
$\sum_{\ell=1}^L (C^{1 - d/(2p)})^\ell$ equals `amlmcGeometricSum d p C L`. -/
theorem amlmcGeometricSum_nat {d p C : ℝ} (hC0 : 0 < C) (hC1 : C ≠ 1) (hp : p ≠ 0) (L : ℕ) :
    ∑ ℓ ∈ Ico 1 (L + 1), (C ^ (1 - d / (2 * p))) ^ ℓ = amlmcGeometricSum d p C (L : ℝ) := by
  rw [amlmcGeometricSum_apply]
  by_cases hdp : d = 2 * p
  · rw [ite_eq_left hdp, hdp, div_self (mul_ne_zero two_ne_zero hp), sub_self, Real.rpow_zero]
    simp
  · rw [ite_eq_right hdp]
    set r : ℝ := C ^ (1 - d / (2 * p))
    have hexp_ne : 1 - d / (2 * p) ≠ 0 := fun h ↦
      hdp ((div_eq_one_iff_eq (mul_ne_zero two_ne_zero hp)).mp (by linarith))
    have hr_ne : r ≠ 1 := fun hr1 ↦ by
      have hlog : Real.log r = 0 := by rw [hr1, Real.log_one]
      rw [Real.log_rpow hC0] at hlog
      rcases mul_eq_zero.mp hlog with h | h
      · exact hexp_ne h
      · exact hC1 ((Real.log_eq_zero.mp h).resolve_left hC0.ne' |>.resolve_right (by linarith))
    have hshift : ∑ ℓ ∈ Ico 1 (L + 1), r ^ ℓ = r * ∑ k ∈ range L, r ^ k := by
      rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, pow_succ']
    rw [hshift, geom_sum_eq hr_ne,
      show r ^ L = C ^ ((1 - d / (2 * p)) * (L : ℝ)) by
        rw [← Real.rpow_natCast r L, ← Real.rpow_mul hC0.le],
      ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Exact algebraic factorization of the continuous-sample MLMC work on the modeled multilevel
hierarchy at any integer deepest level $L$. -/
theorem mlmcContinuousWork_hierarchy_eq {d p C tol₀ θ Cξ V₀ v₁ e₂ tol : ℝ}
    (hp : 0 < p) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ : 0 < θ)
    (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) (htol : 0 < tol) (L : ℕ) :
    mlmcContinuousWork L θ Cξ tol (hierarchyV C tol₀ V₀ v₁) (hierarchyW C tol₀ d p e₂) =
      (hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ / tol ^ 2) *
        amlmcFactorT d p C tol₀ V₀ v₁ (L : ℝ) := by
  have hV_nn : ∀ ℓ < L + 1, 0 ≤ hierarchyV C tol₀ V₀ v₁ ℓ := fun ℓ _ ↦ by
    cases ℓ with
    | zero => rw [hierarchyV_zero]; exact hV₀.le
    | succ k => rw [hierarchyV_succ]; positivity
  have hopt : mlmcOptSampleReal L θ Cξ tol (hierarchyV C tol₀ V₀ v₁) (hierarchyW C tol₀ d p e₂) =
      mlmcOptimalSampleReal (L + 1) (2 * (θ * tol / Cξ) ^ 2)
        (hierarchyV C tol₀ V₀ v₁) (hierarchyW C tol₀ d p e₂) :=
    funext (mlmcOptSampleReal_def L θ Cξ tol _ _)
  rw [mlmcContinuousWork_apply, hopt,
    mlmcTotalCost_mlmcOptimalSampleReal_eq _ hV_nn
      (fun ℓ _ ↦ hierarchyW_nonneg hC0 htol₀ he₂.le ℓ),
    show 2 / (2 * (θ * tol / Cξ) ^ 2) = (Cξ / (θ * tol)) ^ 2 by
      field_simp [hθ.ne', htol.ne', hCξ.ne']]
  have hinv_pos : 0 < C⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hC0).mpr hC1)
  have hCdp_pos : 0 < 1 + C ^ (d / p) := add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _)
  set M : ℝ := Real.sqrt (e₂ * v₁) * (C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)) *
    tol₀ ^ (-(d / (2 * p)))
  have hM_sq : M ^ 2 = e₂ * v₁ * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) * tol₀ ^ (-(d / p)) := by
    have htol_sq : (tol₀ ^ (-(d / (2 * p)))) ^ 2 = tol₀ ^ (-(d / p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htol₀.le]; congr 1; simp; ring
    calc M ^ 2 = (Real.sqrt (e₂ * v₁)) ^ 2 * (C⁻¹ - 1) ^ 2 * (Real.sqrt (1 + C ^ (d / p))) ^ 2 *
          (tol₀ ^ (-(d / (2 * p)))) ^ 2 := by simp only [M]; ring
      _ = _ := by rw [Real.sq_sqrt (mul_pos he₂ hv₁).le, Real.sq_sqrt hCdp_pos.le, htol_sq]
  have hsum_split : ∑ ℓ ∈ range (L + 1),
        Real.sqrt (hierarchyV C tol₀ V₀ v₁ ℓ * hierarchyW C tol₀ d p e₂ ℓ) =
      M * (Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p))) +
        tol₀ * amlmcGeometricSum d p C (L : ℝ)) := by
    rw [sum_range_succ_split, ← amlmcGeometricSum_nat hC0 hC1.ne hp.ne', mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [hierarchyV_zero, hierarchyW_zero]
      have htol_rt : Real.sqrt (tol₀ ^ (-(d / p))) = tol₀ ^ (-(d / (2 * p))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htol₀.le]; congr 1; ring
      have hsqrt0 : Real.sqrt (V₀ * (e₂ * tol₀ ^ (-(d / p)))) =
          Real.sqrt (e₂ * v₁) * Real.sqrt (V₀ / v₁) * tol₀ ^ (-(d / (2 * p))) := by
        rw [← Real.sqrt_mul (mul_pos he₂ hv₁).le, ← htol_rt,
          ← Real.sqrt_mul (mul_nonneg (mul_pos he₂ hv₁).le (div_nonneg hV₀.le hv₁.le))]
        congr 1; field_simp [hv₁.ne']
      rw [hsqrt0]; simp only [M]
      field_simp [hinv_pos.ne', (Real.sqrt_pos.mpr hCdp_pos).ne']
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [hierarchyV_mul_hierarchyW_eq hC0 htol₀ (Finset.mem_Ico.mp hℓ).1]
      have hM_nn : 0 ≤ M := by simp only [M]; positivity
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      have hpow_sq : ((C ^ (1 - d / (2 * p))) ^ ℓ) ^ 2 = C ^ ((2 - d / p) * (ℓ : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC0.le]
        congr 1; push_cast; ring
      have htol_prod : tol₀ ^ (-(d / p)) * tol₀ ^ 2 = tol₀ ^ (2 - d / p) := by
        rw [← Real.rpow_natCast tol₀ 2, ← Real.rpow_add htol₀]; congr 1; simp; ring
      calc tol₀ ^ (2 - d / p) * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) * v₁ * e₂ *
            C ^ ((2 - d / p) * (ℓ : ℝ))
          = (tol₀ ^ (-(d / p)) * tol₀ ^ 2) * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) * v₁ * e₂ *
              ((C ^ (1 - d / (2 * p))) ^ ℓ) ^ 2 := by rw [htol_prod, hpow_sq]
        _ = (M * (tol₀ * (C ^ (1 - d / (2 * p))) ^ ℓ)) ^ 2 := by rw [mul_pow, hM_sq]; ring
  rw [hsum_split, mul_pow, hM_sq, hierarchyConstK3_apply, hierarchyConstK5_apply,
    amlmcFactorT_apply]
  field_simp [hθ.ne', htol.ne']

/-- Asymptotic complexity of continuous-level adaptive MLMC in the variance-dominated regime
$d < 2p$: $\mathcal{W}_{\mathrm{MLMC}} / \mathrm{TOL}^{-2} \to K$ as $\mathrm{TOL} \to 0^+$. -/
theorem cor_amlmc_complexity_lt {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : d < 2 * p) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦ amlmcContinuousWorkReal d p C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  rw [hierarchyConstK_eq_mul_K4]
  refine ((tendsto_const_nhds.mul
    ((tendsto_amlmcFactorT_lt (tol₀ := tol₀) (θ := θ) (V₀ := V₀) (v₁ := v₁) hp hdp hC0 hC1).comp
      (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tol htol
  rw [Function.comp_apply, amlmcContinuousWorkReal_apply, rpow_neg_two]; field_simp [htol.ne']

/-- Asymptotic complexity of integer-level adaptive MLMC in the variance-dominated regime
$d < 2p$: the integer ceiling constraint on $L$ does not change the limiting constant. -/
theorem cor_amlmc_complexity_int_lt {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : d < 2 * p) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    Tendsto (fun tol ↦ amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  rw [hierarchyConstK_eq_mul_K4]
  refine (tendsto_const_nhds.mul
    ((tendsto_amlmcFactorT_lt (tol₀ := tol₀) (θ := θ) (V₀ := V₀) (v₁ := v₁) hp hdp hC0 hC1).comp
      (tendsto_atTop_mono (amlmcRealLevel_le_int C tol₀ θ)
        (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tol htol
  rw [Function.comp_apply, amlmcContinuousWorkInt_apply,
    mlmcContinuousWork_hierarchy_eq hp hC0 hC1 htol₀ hθ0 hCξ hV₀ hv₁ he₂ htol, rpow_neg_two]
  field_simp [htol.ne']

/-- Asymptotic complexity of continuous-level adaptive MLMC in the critical regime $d = 2p$:
$\mathcal{W}_{\mathrm{MLMC}} / (\mathrm{TOL}^{-2} (\log \mathrm{TOL}^{-1})^2) \to K$. -/
theorem cor_amlmc_complexity_eq {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hd : d = 2 * p) (hp : 0 < p)
    (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal d p C tol₀ θ Cξ V₀ v₁ e₂ tol /
          (tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  rw [hierarchyConstK_eq_mul_K4]
  refine (tendsto_const_nhds.mul
    (tendsto_amlmcFactorT_eq_of_ratio (θ := θ) (V₀ := V₀) (v₁ := v₁) hd hp htol₀
      (tendsto_amlmcRealLevel_div_log_inv hC0 hC1 htol₀ hθ1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol htol hlog
  rw [amlmcContinuousWorkReal_apply, rpow_neg_two]; field_simp [htol.ne', hlog.ne']

/-- Asymptotic complexity of integer-level adaptive MLMC in the critical regime $d = 2p$: the
integer ceiling constraint on $L$ does not change the limiting constant. -/
theorem cor_amlmc_complexity_int_eq {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hd : d = 2 * p) (hp : 0 < p)
    (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    Tendsto (fun tol ↦
        amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ tol /
          (tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  rw [hierarchyConstK_eq_mul_K4]
  refine (tendsto_const_nhds.mul
    (tendsto_amlmcFactorT_eq_of_ratio (θ := θ) (V₀ := V₀) (v₁ := v₁) hd hp htol₀
      (tendsto_amlmcIntLevel_div_log_inv hC0 hC1 htol₀ hθ1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol htol hlog
  rw [amlmcContinuousWorkInt_apply,
    mlmcContinuousWork_hierarchy_eq hp hC0 hC1 htol₀ hθ0 hCξ hV₀ hv₁ he₂ htol, rpow_neg_two]
  field_simp [htol.ne', hlog.ne']

/-- Asymptotic complexity of continuous-level adaptive MLMC in the work-dominated regime
$d > 2p$: $\mathcal{W}_{\mathrm{MLMC}} / \mathrm{TOL}^{-d/p} \to K$ as $\mathrm{TOL} \to 0^+$. -/
theorem cor_amlmc_complexity_gt {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal d p C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(d / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  have hα : 0 < d / (2 * p) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hdp)
  have hlim := tendsto_gt_work_model (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (C := C) (Cξ := Cξ) (V₀ := V₀) (v₁ := v₁) (e₂ := e₂)
    hp hdp htol₀ hθ1 ((tendsto_rpow_zero hα).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tol htol
  rw [amlmcContinuousWorkReal_apply, work_div_rpow_eq_factorT_div htol,
    amlmcFactorT_div_rpow_eq_gt hp hdp hC0 hC1 htol₀ hθ1 htol]
  simp only [sub_self, mul_zero, Real.rpow_zero]

/-- Non-vacuity witness showing all three complexity regimes are inhabited by concrete parameters
($C = 1/4, \mathrm{TOL}_0 = 2, \theta = 1/2, C_\xi = 2, V_0 = v_1 = e_2 = 1, p = 2$,
with $d \in \{2, 4, 6\}$). -/
theorem cor_amlmc_complexity_nonvacuous :
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal 2 2 (1 / 4) 2 (1 / 2) 2 1 1 1 tol / tol ^ (-(2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK 2 2 (1 / 4) 2 (1 / 2) 2 1 1 1)) ∧
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal 4 2 (1 / 4) 2 (1 / 2) 2 1 1 1 tol /
          (tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK 4 2 (1 / 4) 2 (1 / 2) 2 1 1 1)) ∧
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal 6 2 (1 / 4) 2 (1 / 2) 2 1 1 1 tol / tol ^ (-(6 / 2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK 6 2 (1 / 4) 2 (1 / 2) 2 1 1 1)) :=
  ⟨cor_amlmc_complexity_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    cor_amlmc_complexity_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    cor_amlmc_complexity_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Section 3: Integer-Level Sharp Bounds and Errata Counterexamples -/

/-- Sharp asymptotic lower and upper oscillation bounds for integer-level adaptive MLMC when
$d > 2p$: for every $\varepsilon > 0$, eventually as $\mathrm{TOL} \to 0^+$, the normalized work
lies in $[K - \varepsilon, K C^{2 - d/p} + \varepsilon]$. -/
theorem remark2_int_eventually_bounds {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ - ε ≤
        amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(d / p)) ∧
      amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(d / p)) ≤
        hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (2 - d / p) + ε := by
  set α : ℝ := d / (2 * p) - 1
  have hα : 0 < α := sub_pos.mpr ((one_lt_div (by positivity)).mpr hdp)
  have hdenom_pos : 0 < 1 - C ^ α := sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)
  set A : ℝ := Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)))
  have hA_nn : 0 ≤ A := by
    have hinv : 0 < C⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hC0).mpr hC1)
    have h1 : 0 < 1 + C ^ (d / p) := add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _)
    positivity
  set c35 : ℝ := hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ
  have hc35_pos : 0 < c35 :=
    mul_pos (hierarchyConstK3_pos he₂ hv₁) (hierarchyConstK5_pos hC0 hC1 hθ0 hCξ)
  have htolα : Tendsto (fun tol : ℝ ↦ tol ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_rpow_zero hα).mono_left nhdsWithin_le_nhds
  have hlo_lim := tendsto_gt_work_model (C := C) (Cξ := Cξ) (V₀ := V₀) (v₁ := v₁) (e₂ := e₂)
    hp hdp htol₀ hθ1 htolα (tendsto_const_nhds (x := (1 : ℝ)))
  rw [one_pow, mul_one] at hlo_lim
  have hhi_lim := tendsto_gt_work_model (C := C) (Cξ := Cξ) (V₀ := V₀) (v₁ := v₁) (e₂ := e₂)
    hp hdp htol₀ hθ1 htolα (tendsto_const_nhds (x := C ^ (-α)))
  rw [rpow_neg_alpha_sq hC0 hp.ne'] at hhi_lim
  filter_upwards [self_mem_nhdsWithin, hlo_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hε)),
    hhi_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)),
    (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1).eventually
      (Filter.eventually_ge_atTop (0 : ℝ)),
    htolα.eventually (Iio_mem_nhds
      (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hθ1) htol₀) (-α)))] with
    tol htol hlo_gt hhi_lt hL0 ht_lt
  rw [amlmcContinuousWorkInt_apply,
    mlmcContinuousWork_hierarchy_eq hp hC0 hC1 htol₀ hθ0 hCξ hV₀ hv₁ he₂ htol,
    work_div_rpow_eq_factorT_div htol,
    amlmcFactorT_div_rpow_eq_gt hp hdp hC0 hC1 htol₀ hθ1 htol]
  set δ : ℝ := (amlmcIntLevel C tol₀ θ tol : ℝ) - amlmcRealLevel C tol₀ θ tol
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (amlmcRealLevel_le_int C tol₀ θ tol)
  have hδ1 : δ ≤ 1 := by linarith [amlmcIntLevel_lt_add_one hL0]
  have hCδ_ge : 1 ≤ C ^ (-α * δ) := by
    rw [← Real.rpow_zero C]; exact Real.rpow_le_rpow_of_exponent_ge hC0 hC1.le (by nlinarith)
  have hCδ_le : C ^ (-α * δ) ≤ C ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_ge hC0 hC1.le (by nlinarith)
  have hq_pos : 0 < ((1 - θ) / tol₀) ^ (-α) :=
    Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hθ1) htol₀) _
  have hmid_lo : A * tol ^ α + tol₀ * ((1 * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) ≤
      A * tol ^ α +
        tol₀ * ((C ^ (-α * δ) * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) := by
    have h1 := mul_le_mul_of_nonneg_right hCδ_ge hq_pos.le; gcongr
  have hmid_hi : A * tol ^ α +
        tol₀ * ((C ^ (-α * δ) * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) ≤
      A * tol ^ α +
        tol₀ * ((C ^ (-α) * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) := by
    have h1 := mul_le_mul_of_nonneg_right hCδ_le hq_pos.le; gcongr
  have hlo_nn : 0 ≤ A * tol ^ α +
      tol₀ * ((1 * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) := by
    have h1 : 0 ≤ 1 * ((1 - θ) / tol₀) ^ (-α) - tol ^ α := by linarith
    have h2 : 0 ≤ A * tol ^ α := mul_nonneg hA_nn (Real.rpow_nonneg htol.le _)
    have h3 : 0 ≤ tol₀ * ((1 * ((1 - θ) / tol₀) ^ (-α) - tol ^ α) / (1 - C ^ α)) := by positivity
    linarith
  exact ⟨le_trans hlo_gt.le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_nn hmid_lo 2)
        (Real.rpow_nonneg htol₀.le _)) hc35_pos.le),
    le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans hlo_nn hmid_lo) hmid_hi 2)
        (Real.rpow_nonneg htol₀.le _)) hc35_pos.le) hhi_lt.le⟩

/-- Along the exact-integer tolerance sequence
$\mathrm{TOL}_n = (\mathrm{TOL}_0 / (1-\theta)) C^n$, the normalized integer-level work attains
the lower limit $K$ when $d > 2p$. -/
theorem remark2_int_subseq_lower {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    let tolSeqN : ℕ → ℝ := fun n ↦ (tol₀ / (1 - θ)) * C ^ n
    Tendsto (fun n ↦
        amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ (tolSeqN n) / (tolSeqN n) ^ (-(d / p)))
      atTop (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂)) := by
  intro tolSeqN
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have htol_pos : ∀ n, 0 < tolSeqN n := fun n ↦ mul_pos (div_pos htol₀ h1θ) (pow_pos hC0 n)
  have htol_tendsto : Tendsto tolSeqN atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall htol_pos⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1).const_mul (tol₀ / (1 - θ))
  refine ((cor_amlmc_complexity_gt (Cξ := Cξ) (V₀ := V₀) (v₁ := v₁) (e₂ := e₂)
    hp hdp hC0 hC1 htol₀ hθ1).comp htol_tendsto).congr fun n ↦ ?_
  have hL : amlmcRealLevel C tol₀ θ (tolSeqN n) = (n : ℝ) := by
    rw [amlmcRealLevel_apply,
      show (1 - θ) * tolSeqN n / tol₀ = C ^ (n : ℝ) by
        simp only [tolSeqN, Real.rpow_natCast]; field_simp [h1θ.ne', htol₀.ne'],
      Real.logb_rpow hC0 hC1.ne]
  have hLint : amlmcIntLevel C tol₀ θ (tolSeqN n) = n := by
    rw [amlmcIntLevel_apply, hL, Nat.ceil_natCast]
  simp only [Function.comp_apply, amlmcContinuousWorkReal_apply, amlmcContinuousWorkInt_apply]
  rw [mlmcContinuousWork_hierarchy_eq hp hC0 hC1 htol₀ hθ0 hCξ hV₀ hv₁ he₂ (htol_pos n),
    hLint, hL]

/-- Along the near-integer tolerance sequence
$\mathrm{TOL}_n = (\mathrm{TOL}_0 / (1-\theta)) C^{n + 1/(n+2)}$, the normalized integer-level
work converges to the sharp upper limit $K C^{2 - d/p}$ when $d > 2p$. -/
theorem remark2_int_subseq_upper {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    let tolSeqN : ℕ → ℝ := fun n ↦ (tol₀ / (1 - θ)) * C ^ ((n : ℝ) + 1 / ((n : ℝ) + 2))
    Tendsto (fun n ↦
        amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ (tolSeqN n) / (tolSeqN n) ^ (-(d / p)))
      atTop (nhds (hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (2 - d / p))) := by
  intro tolSeqN
  set α : ℝ := d / (2 * p) - 1
  have hα : 0 < α := sub_pos.mpr ((one_lt_div (by positivity)).mpr hdp)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have htol_pos : ∀ n, 0 < tolSeqN n := fun n ↦
    mul_pos (div_pos htol₀ h1θ) (Real.rpow_pos_of_pos hC0 _)
  have hδ : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hCδ : Tendsto (fun n : ℕ ↦ C ^ (-α * (1 - 1 / ((n : ℝ) + 2)))) atTop (nhds (C ^ (-α))) :=
    (Real.continuousAt_const_rpow hC0.ne').tendsto.comp
      (by simpa using (tendsto_const_nhds (x := -α)).mul hδ)
  have hlim := tendsto_gt_work_model (C := C) (Cξ := Cξ) (V₀ := V₀) (v₁ := v₁) (e₂ := e₂)
    hp hdp htol₀ hθ1 ((tendsto_rpow_zero hα).comp (tendsto_upperSeq_zero hC0 hC1 htol₀ hθ1)) hCδ
  rw [rpow_neg_alpha_sq hC0 hp.ne'] at hlim
  refine hlim.congr fun n ↦ ?_
  have hL : amlmcRealLevel C tol₀ θ (tolSeqN n) = (n : ℝ) + 1 / ((n : ℝ) + 2) := by
    rw [amlmcRealLevel_apply,
      show (1 - θ) * tolSeqN n / tol₀ = C ^ ((n : ℝ) + 1 / ((n : ℝ) + 2)) by
        simp only [tolSeqN]; field_simp [h1θ.ne', htol₀.ne'], Real.logb_rpow hC0 hC1.ne]
  have hLint : amlmcIntLevel C tol₀ θ (tolSeqN n) = n + 1 := by
    rw [amlmcIntLevel_apply, hL, Nat.ceil_eq_iff (Nat.succ_ne_zero n)]
    have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hfrac_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [amlmcContinuousWorkInt_apply,
    mlmcContinuousWork_hierarchy_eq hp hC0 hC1 htol₀ hθ0 hCξ hV₀ hv₁ he₂ (htol_pos n),
    work_div_rpow_eq_factorT_div (htol_pos n),
    amlmcFactorT_div_rpow_eq_gt hp hdp hC0 hC1 htol₀ hθ1 (htol_pos n),
    show (amlmcIntLevel C tol₀ θ (tolSeqN n) : ℝ) - amlmcRealLevel C tol₀ θ (tolSeqN n) =
      1 - 1 / ((n : ℝ) + 2) by rw [hLint, hL]; push_cast; ring]
  rfl

/-- Counterexample refuting the unsquared upper oscillation factor $K C^{1 - d/(2p)}$ for
integer-level adaptive MLMC when $d > 2p$: the true upper limit $K C^{2 - d/p}$ is strictly larger
for all admissible parameters and is exceeded along an explicit sequence $\mathrm{TOL}_n \to 0^+$.
-/
theorem erratum_remark2_limsup_counterexample {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hp : 0 < p)
    (hdp : 2 * p < d) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (1 - d / (2 * p)) <
      hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (2 - d / p) ∧
    ∃ tolSeqN : ℕ → ℝ,
      (∀ n, 0 < tolSeqN n) ∧
      Tendsto tolSeqN atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (1 - d / (2 * p)) <
          amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ (tolSeqN n) /
            (tolSeqN n) ^ (-(d / p)) := by
  have hKpos := hierarchyConstK_pos_gt (tol₀ := tol₀) (V₀ := V₀)
    hp hdp hC0 hC1 hθ0 hθ1 hCξ hv₁ he₂
  have hexp_lt : 2 - d / p < 1 - d / (2 * p) := by
    have h1 : 1 < d / (2 * p) := (one_lt_div (by positivity)).mpr hdp
    have h2 : d / p = 2 * (d / (2 * p)) := by field_simp [hp.ne']
    linarith
  have hstrict : hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (1 - d / (2 * p)) <
      hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ * C ^ (2 - d / p) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hC0 hC1 hexp_lt) hKpos
  exact ⟨hstrict, fun n ↦ (tol₀ / (1 - θ)) * C ^ ((n : ℝ) + 1 / ((n : ℝ) + 2)),
    fun n ↦ mul_pos (div_pos htol₀ (sub_pos.mpr hθ1)) (Real.rpow_pos_of_pos hC0 _),
    tendsto_upperSeq_zero hC0 hC1 htol₀ hθ1,
    (remark2_int_subseq_upper hp hdp hC0 hC1 htol₀ hθ0 hθ1 hCξ hV₀ hv₁ he₂).eventually
      (Ioi_mem_nhds hstrict)⟩

/-- Disproof of the extraneous $\mathrm{TOL}_0^{-d/p}$ factor in the $d = 2p$ limit formula when
$\mathrm{TOL}_0 \neq 1$: the true limiting constant is independent of $\mathrm{TOL}_0$. -/
theorem erratum_appC_d_eq_2p_factor {d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hd : d = 2 * p) (hp : 0 < p)
    (htol₀ : 0 < tol₀) (htol₀_ne : tol₀ ≠ 1) (hC0 : 0 < C) (hC1 : C < 1) (hθ0 : 0 < θ)
    (hCξ : 0 < Cξ) (hv₁ : 0 < v₁) (he₂ : 0 < e₂) :
    hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ ≠
      hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ * tol₀ ^ (-(d / p)) *
        (Real.log C) ^ (-(2 : ℝ)) := by
  rw [hierarchyConstK_apply, hierarchyConstK4_apply, ite_eq_right (not_lt.mpr hd.ge),
    ite_eq_left hd]
  intro heq
  have hc_ne : hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ *
      (Real.log C) ^ (-(2 : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hierarchyConstK3_pos he₂ hv₁).ne'
      (hierarchyConstK5_pos (d := d) (p := p) hC0 hC1 hθ0 hCξ).ne')
      (by rw [rpow_neg_two]; exact inv_ne_zero (pow_ne_zero 2 (Real.log_neg hC0 hC1).ne))
  have hpow1 : tol₀ ^ (-(d / p)) = 1 :=
    (mul_left_cancel₀ hc_ne (show _ * 1 = _ * tol₀ ^ (-(d / p)) by linarith)).symm
  rw [show d / p = 2 by rw [hd]; field_simp [hp.ne'], rpow_neg_two] at hpow1
  have hsq : tol₀ ^ 2 = 1 := by simpa using congrArg Inv.inv hpow1
  exact htol₀_ne (by nlinarith)

/-- When $d > 2p$, the discrete ceiling-work sum $\sum_{\ell=0}^L W_\ell$ is of the same
order $\mathrm{TOL}^{-d/p}$ as the leading continuous work term and therefore does not vanish
relative to $\mathrm{TOL}^{-d/p}$ as $\mathrm{TOL} \to 0^+$. -/
theorem erratum_appC_ceiling_term_not_negligible {d p C tol₀ θ e₂ : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1) (he₂ : 0 < e₂) :
    (∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      e₂ * (1 + C ^ (d / p)) * (1 - θ) ^ (-(d / p)) ≤
        (∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ) /
          tol ^ (-(d / p))) ∧
    (∀ ε > 0, ∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      e₂ * (1 + C ^ (d / p)) * (1 - θ) ^ (-(d / p)) / (1 - C ^ (d / p)) - ε ≤
        (∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ) /
          tol ^ (-(d / p))) ∧
    ¬ Tendsto (fun tol ↦
        (∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ) /
          tol ^ (-(d / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdp : 0 < d / p := div_pos hd hp
  have hr_lt : C ^ (d / p) < 1 := Real.rpow_lt_one hC0.le hC1 hdp
  have hW_nn := hierarchyW_nonneg (d := d) (p := p) hC0 htol₀ he₂.le
  have hC_ge : ∀ tol > 0, ((1 - θ) * tol / tol₀) ^ (-(d / p)) ≤
      C ^ (-(d / p) * (amlmcIntLevel C tol₀ θ tol : ℝ)) := fun tol htol ↦ by
    rw [← rpow_amlmcRealLevel hC0 hC1 htol₀ hθ1 htol, ← Real.rpow_mul hC0.le,
      mul_comm (amlmcRealLevel C tol₀ θ tol)]
    exact Real.rpow_le_rpow_of_exponent_ge hC0 hC1.le
      (mul_le_mul_of_nonpos_left (amlmcRealLevel_le_int C tol₀ θ tol) (neg_nonpos.mpr hdp.le))
  have hsingle : ∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      e₂ * (1 + C ^ (d / p)) * (1 - θ) ^ (-(d / p)) ≤
        (∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ) /
          tol ^ (-(d / p)) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))] with tol htol hpos
    set L := amlmcIntLevel C tol₀ θ tol
    have hL1 : 1 ≤ L := by
      simp only [L, amlmcIntLevel_apply]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hWL_eq : hierarchyW C tol₀ d p e₂ L =
        e₂ * (1 + C ^ (d / p)) * tol₀ ^ (-(d / p)) * C ^ (-(d / p) * (L : ℝ)) := by
      cases hL : L with
      | zero => omega
      | succ k =>
        rw [hierarchyW_succ, tolSeq_apply, Real.mul_rpow (pow_nonneg hC0.le _) htol₀.le,
          ← Real.rpow_natCast C (k + 1), ← Real.rpow_mul hC0.le, mul_comm ((k + 1 : ℕ) : ℝ)]; ring
    rw [le_div_iff₀ (Real.rpow_pos_of_pos htol _)]
    calc e₂ * (1 + C ^ (d / p)) * (1 - θ) ^ (-(d / p)) * tol ^ (-(d / p))
        = e₂ * (1 + C ^ (d / p)) *
            (tol₀ ^ (-(d / p)) * ((1 - θ) * tol / tol₀) ^ (-(d / p))) := by
          rw [tol0_mul_rpow_ratio htol₀ hθ1 htol]; ring
      _ ≤ e₂ * (1 + C ^ (d / p)) * (tol₀ ^ (-(d / p)) * C ^ (-(d / p) * (L : ℝ))) := by
          have := hC_ge tol htol; gcongr
      _ = hierarchyW C tol₀ d p e₂ L := by rw [hWL_eq]; ring
      _ ≤ ∑ ℓ ∈ range (L + 1), hierarchyW C tol₀ d p e₂ ℓ :=
          Finset.single_le_sum (fun ℓ _ ↦ hW_nn ℓ) (Finset.mem_range.mpr (Nat.lt_succ_self L))
  refine ⟨hsingle, ?_, ?_⟩
  · intro ε hε
    have htol_dp : Tendsto (fun tol : ℝ ↦
        e₂ * (1 + C ^ (d / p)) * tol₀ ^ (-(d / p)) / (1 - C ^ (d / p)) * tol ^ (d / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((tendsto_rpow_zero hdp).mono_left nhdsWithin_le_nhds).const_mul
        (e₂ * (1 + C ^ (d / p)) * tol₀ ^ (-(d / p)) / (1 - C ^ (d / p)))
    filter_upwards [self_mem_nhdsWithin, htol_dp.eventually (Iio_mem_nhds hε)] with tol htol herr
    set L := amlmcIntLevel C tol₀ θ tol
    set r : ℝ := C ^ (d / p)
    have hsub : ∑ ℓ ∈ Ico 1 (L + 1), hierarchyW C tol₀ d p e₂ ℓ ≤
        ∑ ℓ ∈ range (L + 1), hierarchyW C tol₀ d p e₂ ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2) (fun ℓ _ _ ↦ hW_nn ℓ)
    have hsum_ge : e₂ * (1 + r) * tol₀ ^ (-(d / p)) *
        ((((1 - θ) * tol / tol₀) ^ (-(d / p)) - 1) / (1 - r)) ≤
        ∑ ℓ ∈ range (L + 1), hierarchyW C tol₀ d p e₂ ℓ := by
      refine le_trans ?_ (sum_hierarchyW_tail_eq hd hp hC0 hC1 htol₀ L ▸ hsub)
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
      have := hC_ge tol htol; gcongr
    have hdiv_ge := div_le_div_of_nonneg_right hsum_ge (Real.rpow_nonneg htol.le (-(d / p)))
    have htr : tol ^ (-(d / p)) ≠ 0 := (Real.rpow_pos_of_pos htol _).ne'
    have htol_inv : (1 : ℝ) / tol ^ (-(d / p)) = tol ^ (d / p) := by
      rw [Real.rpow_neg htol.le, one_div, inv_inv]
    have hlhs : e₂ * (1 + r) * tol₀ ^ (-(d / p)) *
          ((((1 - θ) * tol / tol₀) ^ (-(d / p)) - 1) / (1 - r)) / tol ^ (-(d / p)) =
        e₂ * (1 + r) * (1 - θ) ^ (-(d / p)) / (1 - r) -
          e₂ * (1 + r) * tol₀ ^ (-(d / p)) / (1 - r) * tol ^ (d / p) := by
      calc e₂ * (1 + r) * tol₀ ^ (-(d / p)) *
            ((((1 - θ) * tol / tol₀) ^ (-(d / p)) - 1) / (1 - r)) / tol ^ (-(d / p))
          = e₂ * (1 + r) * (tol₀ ^ (-(d / p)) * ((1 - θ) * tol / tol₀) ^ (-(d / p))) /
              (1 - r) / tol ^ (-(d / p)) -
              e₂ * (1 + r) * tol₀ ^ (-(d / p)) / (1 - r) * (1 / tol ^ (-(d / p))) := by ring
        _ = _ := by
            rw [tol0_mul_rpow_ratio htol₀ hθ1 htol, htol_inv]; field_simp [htr]
    linarith
  · intro htend
    have hc₀ : 0 < e₂ * (1 + C ^ (d / p)) * (1 - θ) ^ (-(d / p)) := by
      have : 0 < 1 + C ^ (d / p) := add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _)
      have : 0 < 1 - θ := sub_pos.mpr hθ1; positivity
    have hcontra : ∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [hsingle, htend.eventually (Iio_mem_nhds hc₀)] with tol h1 h2; linarith
    have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsGT_neBot 0
    exact (Filter.Eventually.exists hcontra).elim fun _ h ↦ h

/-- When $d \le 2p$, the discrete ceiling-work sum $\sum_{\ell=0}^L W_\ell$ is asymptotically
negligible relative to the leading MLMC work rate ($\mathrm{TOL}^{-2}$ for $d < 2p$, or
$\mathrm{TOL}^{-2} (\log \mathrm{TOL}^{-1})^2$ for $d = 2p$). -/
theorem ceiling_term_negligible_of_le_two_mul {d p C tol₀ θ e₂ : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hdp : d ≤ 2 * p) (hC0 : 0 < C) (hC1 : C < 1) (htol₀ : 0 < tol₀) (hθ1 : θ < 1)
    (he₂ : 0 < e₂) :
    Tendsto (fun tol ↦
        (∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ) /
          (if d < 2 * p then tol ^ (-(2 : ℝ))
           else tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdp_pos : 0 < d / p := div_pos hd hp
  set r : ℝ := C ^ (d / p)
  have hr_lt : r < 1 := Real.rpow_lt_one hC0.le hC1 hdp_pos
  have hW_nn := hierarchyW_nonneg (d := d) (p := p) hC0 htol₀ he₂.le
  set K0 : ℝ := e₂ * tol₀ ^ (-(d / p))
  set K1 : ℝ := e₂ * (1 + r) * (1 - θ) ^ (-(d / p)) * C ^ (-(d / p)) / (1 - r)
  have hM_bound : ∀ᶠ tol in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∑ ℓ ∈ range (amlmcIntLevel C tol₀ θ tol + 1), hierarchyW C tol₀ d p e₂ ℓ ≤
        K0 + K1 * tol ^ (-(d / p)) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_amlmcRealLevel_atTop hC0 hC1 htol₀ hθ1).eventually
        (Filter.eventually_ge_atTop (0 : ℝ))] with tol htol hL0
    set L := amlmcIntLevel C tol₀ θ tol
    rw [sum_range_succ_split, hierarchyW_zero, sum_hierarchyW_tail_eq hd hp hC0 hC1 htol₀ L]
    have hC_le : C ^ (-(d / p) * (L : ℝ)) ≤
        ((1 - θ) * tol / tol₀) ^ (-(d / p)) * C ^ (-(d / p)) := by
      calc C ^ (-(d / p) * (L : ℝ))
          ≤ C ^ (-(d / p) * (amlmcRealLevel C tol₀ θ tol + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge hC0 hC1.le
              (mul_le_mul_of_nonpos_left (amlmcIntLevel_lt_add_one hL0).le
                (neg_nonpos.mpr hdp_pos.le))
        _ = C ^ (-(d / p) * amlmcRealLevel C tol₀ θ tol) * C ^ (-(d / p)) := by
            rw [mul_add, mul_one, Real.rpow_add hC0]
        _ = ((1 - θ) * tol / tol₀) ^ (-(d / p)) * C ^ (-(d / p)) := by
            rw [mul_comm (-(d / p)), Real.rpow_mul hC0.le,
              rpow_amlmcRealLevel hC0 hC1 htol₀ hθ1 htol]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
    have htail : e₂ * (1 + r) * tol₀ ^ (-(d / p)) *
        ((C ^ (-(d / p) * (L : ℝ)) - 1) / (1 - r)) ≤ K1 * tol ^ (-(d / p)) := by
      calc e₂ * (1 + r) * tol₀ ^ (-(d / p)) * ((C ^ (-(d / p) * (L : ℝ)) - 1) / (1 - r))
          ≤ e₂ * (1 + r) * tol₀ ^ (-(d / p)) * (C ^ (-(d / p) * (L : ℝ)) / (1 - r)) := by
            gcongr; linarith
        _ ≤ e₂ * (1 + r) * tol₀ ^ (-(d / p)) *
              (((1 - θ) * tol / tol₀) ^ (-(d / p)) * C ^ (-(d / p)) / (1 - r)) := by gcongr
        _ = e₂ * (1 + r) * (tol₀ ^ (-(d / p)) * ((1 - θ) * tol / tol₀) ^ (-(d / p))) *
              C ^ (-(d / p)) / (1 - r) := by ring
        _ = K1 * tol ^ (-(d / p)) := by
            rw [tol0_mul_rpow_ratio htol₀ hθ1 htol]; simp only [K1]; ring
    linarith
  by_cases hlt : d < 2 * p
  · simp only [ite_eq_left hlt]
    have hgap : 0 < 2 - d / p := sub_pos.mpr ((div_lt_iff₀ hp).mpr hlt)
    have hlim0 : Tendsto (fun tol : ℝ ↦ K0 * tol ^ 2 + K1 * tol ^ (2 - d / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht1 : Tendsto (fun tol : ℝ ↦ K0 * tol ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul K0
      have ht2 : Tendsto (fun tol : ℝ ↦ K1 * tol ^ (2 - d / p))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((tendsto_rpow_zero hgap).mono_left nhdsWithin_le_nhds).const_mul K1
      simpa using ht1.add ht2
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [self_mem_nhdsWithin] with tol htol
      exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hW_nn ℓ) (Real.rpow_nonneg htol.le _)
    · filter_upwards [self_mem_nhdsWithin, hM_bound] with tol htol hbd
      refine le_trans (div_le_div_of_nonneg_right hbd (Real.rpow_nonneg htol.le _)) (le_of_eq ?_)
      rw [add_div, rpow_neg_two, div_inv_eq_mul, ← rpow_neg_two, mul_div_assoc,
        ← Real.rpow_sub htol]
      congr 1; congr 2; ring
  · have heq : d = 2 * p := le_antisymm hdp (not_lt.mp hlt)
    have hdp2 : d / p = 2 := by rw [heq]; field_simp [hp.ne']
    simp only [ite_eq_right hlt]
    have hlim0 : Tendsto (fun tol : ℝ ↦ (K0 * tol ^ 2 + K1) / (Real.log tol⁻¹) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      ((((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul K0).add
        tendsto_const_nhds).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_inv_atTop)
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [self_mem_nhdsWithin] with tol htol
      exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hW_nn ℓ)
        (mul_nonneg (Real.rpow_nonneg htol.le _) (sq_nonneg _))
    · filter_upwards [self_mem_nhdsWithin, hM_bound,
        tendsto_log_inv_atTop.eventually (Filter.eventually_gt_atTop 0)] with tol htol hbd hlog
      have hden_pos : 0 < tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2 :=
        mul_pos (Real.rpow_pos_of_pos htol _) (sq_pos_of_pos hlog)
      refine le_trans (div_le_div_of_nonneg_right hbd hden_pos.le) (le_of_eq ?_)
      rw [hdp2, rpow_neg_two]; field_simp [htol.ne', hlog.ne']

/-! ### Section 4: Parameter Remarks and Discrete Adaptive Error Indicators -/

/-- Elementary variance inequality for the difference of two square-integrable random variables:
$\mathrm{Var}(X - Y) \le 2\,\mathrm{Var}(X) + 2\,\mathrm{Var}(Y)$. -/
theorem variance_sub_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (fun ω ↦ X ω - Y ω) μ ≤ 2 * variance X μ + 2 * variance Y μ := by
  have hXY : MemLp (fun ω ↦ X ω - Y ω) 2 μ := hX.sub hY
  rw [variance_eq_integral hXY.aemeasurable, variance_eq_integral hX.aemeasurable,
    variance_eq_integral hY.aemeasurable,
    integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two),
    ← integral_const_mul, ← integral_const_mul]
  have hsqX : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ := (hX.sub (memLp_const _)).integrable_sq
  have hsqY : Integrable (fun ω ↦ (Y ω - μ[Y]) ^ 2) μ := (hY.sub (memLp_const _)).integrable_sq
  have hsqXY : Integrable (fun ω ↦ (X ω - Y ω - (μ[X] - μ[Y])) ^ 2) μ :=
    (hXY.sub (memLp_const _)).integrable_sq
  rw [← integral_add (hsqX.const_mul 2) (hsqY.const_mul 2)]
  refine integral_mono hsqXY ((hsqX.const_mul 2).add (hsqY.const_mul 2)) fun ω ↦ ?_
  nlinarith [sq_nonneg ((X ω - μ[X]) + (Y ω - μ[Y]))]

/-- Repaired upper bound on $\mathrm{Var}(Q_\ell - Q_{\ell-1})$ obtained from the variance
difference inequality: the multiplicative factor is $2(C^{-2} + 1)$, which dominates
$(C^{-1} - 1)^2$. -/
theorem remark4_repaired_variance_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q Q_ℓ Q_prev : Ω → ℝ} {C tol₀ v₁ : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hC : 0 < C)
    (hmem1 : MemLp (fun ω ↦ Q ω - Q_ℓ ω) 2 μ) (hmem2 : MemLp (fun ω ↦ Q ω - Q_prev ω) 2 μ)
    (hvar1 : variance (fun ω ↦ Q ω - Q_ℓ ω) μ = (tolSeq C tol₀ ℓ) ^ 2 * v₁)
    (hvar2 : variance (fun ω ↦ Q ω - Q_prev ω) μ = (tolSeq C tol₀ (ℓ - 1)) ^ 2 * v₁) :
    variance (fun ω ↦ Q_ℓ ω - Q_prev ω) μ ≤
      2 * (C⁻¹ ^ 2 + 1) * (tolSeq C tol₀ ℓ) ^ 2 * v₁ ∧
    (C⁻¹ - 1) ^ 2 ≤ 2 * (C⁻¹ ^ 2 + 1) := by
  refine ⟨?_, by nlinarith [sq_nonneg (C⁻¹ + 1)]⟩
  rw [show (fun ω ↦ Q_ℓ ω - Q_prev ω) = fun ω ↦ (Q ω - Q_prev ω) - (Q ω - Q_ℓ ω) by ext ω; ring]
  have hle := variance_sub_le_two_mul_add hmem2 hmem1
  rw [hvar2, hvar1, tolSeq_pred hC.ne' hℓ, mul_pow] at hle; linarith

/-- Numerical counterexample at $C = 1/4$ showing that $2(C^2 + 1)$ fails to dominate
$(C^{-1} - 1)^2$, $(C^{-1} - 1)$, or even its own square against $(C^{-1} - 1)^2$. -/
theorem erratum_remark4_factor_counterexample :
    let C : ℝ := 1 / 4
    2 * (C ^ 2 + 1) < (C⁻¹ - 1) ^ 2 ∧
      (2 * (C ^ 2 + 1)) ^ 2 < (C⁻¹ - 1) ^ 2 ∧
      2 * (C ^ 2 + 1) < C⁻¹ - 1 := by
  norm_num

/-- When $d \ge 2p$, the regime factor $K_4$ is independent of the coarsest-level tolerance
$\mathrm{TOL}_0$. -/
theorem hierarchyConstK4_indep_tol0_of_ge {d p C tol₀₁ tol₀₂ θ V₀ v₁ : ℝ} (hdp : 2 * p ≤ d) :
    hierarchyConstK4 d p C tol₀₁ θ V₀ v₁ = hierarchyConstK4 d p C tol₀₂ θ V₀ v₁ := by
  simp only [hierarchyConstK4_apply, ite_eq_right (not_lt.mpr hdp)]

/-- When $d < 2p$, the factor $K_4(C, \mathrm{TOL}_0, \theta)$ admits an explicit unique global
minimizer $\mathrm{TOL}_0^* \in (0, \infty)$. -/
theorem hierarchyConstK4_unique_minimizer {d p C θ V₀ v₁ : ℝ} (hd : 0 < d) (hdp : d < 2 * p)
    (hC0 : 0 < C) (hC1 : C < 1) (hV₀ : 0 < V₀) (hv₁ : 0 < v₁) :
    let A : ℝ := Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p)))
    let B : ℝ := C ^ (1 - d / (2 * p)) / (1 - C ^ (1 - d / (2 * p)))
    let tol₀Star : ℝ := (d / (2 * p - d)) * (A / B)
    0 < tol₀Star ∧
      (∀ t > 0, hierarchyConstK4 d p C tol₀Star θ V₀ v₁ ≤ hierarchyConstK4 d p C t θ V₀ v₁) ∧
      (∀ t > 0, hierarchyConstK4 d p C t θ V₀ v₁ = hierarchyConstK4 d p C tol₀Star θ V₀ v₁ ↔
        t = tol₀Star) := by
  intro A B tol₀Star
  have hp : 0 < p := by linarith
  set α : ℝ := d / (2 * p)
  have hα_pos : 0 < α := div_pos hd (by positivity)
  have h1α : 0 < 1 - α := sub_pos.mpr ((div_lt_one (by positivity)).mpr hdp)
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (div_pos hV₀ hv₁))
    (mul_pos (sub_pos.mpr ((one_lt_inv₀ hC0).mpr hC1))
      (Real.sqrt_pos.mpr (add_pos zero_lt_one (Real.rpow_pos_of_pos hC0 _))))
  have hB_pos : 0 < B :=
    div_pos (Real.rpow_pos_of_pos hC0 _) (sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 h1α))
  have hstar_pos : 0 < tol₀Star :=
    mul_pos (div_pos hd (sub_pos.mpr hdp)) (div_pos hA_pos hB_pos)
  have hstar_eq : tol₀Star = (α / (1 - α)) * (A / B) := by
    simp only [tol₀Star, α]
    rw [show 1 - d / (2 * p) = (2 * p - d) / (2 * p) by field_simp [hp.ne']]
    field_simp [hp.ne', (sub_pos.mpr hdp).ne']
  set g : ℝ → ℝ := fun t ↦ A * t ^ (-α) + B * t ^ (1 - α)
  set cMin : ℝ := (A / (1 - α)) ^ (1 - α) * (B / α) ^ α
  have hK4_eq : ∀ t > 0, hierarchyConstK4 d p C t θ V₀ v₁ = (g t) ^ 2 := fun t ht ↦ by
    rw [hierarchyConstK4_apply, ite_eq_left hdp]
    have ht_sq : (t ^ (-α)) ^ 2 = t ^ (-(d / p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1; simp only [α, Nat.cast_ofNat]; field_simp [hp.ne']
    have ht_mul : t * t ^ (-α) = t ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    calc t ^ (-(d / p)) * (A + t * B) ^ 2 = (t ^ (-α) * (A + t * B)) ^ 2 := by rw [mul_pow, ht_sq]
      _ = (A * t ^ (-α) + B * (t * t ^ (-α))) ^ 2 := by ring
      _ = (g t) ^ 2 := by rw [ht_mul]
  have hg_pos : ∀ t > 0, 0 < g t := fun t ht ↦
    add_pos (mul_pos hA_pos (Real.rpow_pos_of_pos ht _))
      (mul_pos hB_pos (Real.rpow_pos_of_pos ht _))
  have hgeom_eq : ∀ t > 0,
      (A / (1 - α) * t ^ (-α)) ^ (1 - α) * (B / α * t ^ (1 - α)) ^ α = cMin ∧
      (1 - α) * (A / (1 - α) * t ^ (-α)) + α * (B / α * t ^ (1 - α)) = g t := fun t ht ↦ by
    refine ⟨?_, by simp only [g]; field_simp [h1α.ne', hα_pos.ne']⟩
    rw [Real.mul_rpow (div_nonneg hA_pos.le h1α.le) (Real.rpow_nonneg ht.le _),
      Real.mul_rpow (div_nonneg hB_pos.le hα_pos.le) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
    have htc : t ^ (-α * (1 - α)) * t ^ ((1 - α) * α) = 1 := by
      rw [← Real.rpow_add ht, show -α * (1 - α) + (1 - α) * α = 0 by ring, Real.rpow_zero]
    calc (A / (1 - α)) ^ (1 - α) * t ^ (-α * (1 - α)) * ((B / α) ^ α * t ^ ((1 - α) * α))
        = cMin * (t ^ (-α * (1 - α)) * t ^ ((1 - α) * α)) := by simp only [cMin]; ring
      _ = cMin := by rw [htc, mul_one]
  have hamgm : ∀ t > 0, cMin ≤ g t := fun t ht ↦ by
    have ⟨h1, h2⟩ := hgeom_eq t ht; rw [← h1, ← h2]
    exact Real.geom_mean_le_arith_mean2_weighted h1α.le hα_pos.le
      (mul_nonneg (div_nonneg hA_pos.le h1α.le) (Real.rpow_nonneg ht.le _))
      (mul_nonneg (div_nonneg hB_pos.le hα_pos.le) (Real.rpow_nonneg ht.le _)) (by ring)
  have hamgm_eq : ∀ t > 0, cMin = g t ↔ t = tol₀Star := fun t ht ↦ by
    have ⟨h1, h2⟩ := hgeom_eq t ht
    rw [← h1, ← h2, Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h1α hα_pos
      (mul_nonneg (div_nonneg hA_pos.le h1α.le) (Real.rpow_nonneg ht.le _))
      (mul_nonneg (div_nonneg hB_pos.le hα_pos.le) (Real.rpow_nonneg ht.le _)) (by ring),
      show t ^ (1 - α) = t * t ^ (-α) by rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one],
      hstar_eq]
    have hta : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    constructor
    · intro h
      have h1' : A / (1 - α) = B / α * t := mul_right_cancel₀ hta (by linarith)
      field_simp [h1α.ne', hα_pos.ne', hB_pos.ne'] at h1' ⊢; linarith
    · intro h; rw [h]; field_simp [h1α.ne', hα_pos.ne', hB_pos.ne']
  have hgstar : g tol₀Star = cMin := ((hamgm_eq tol₀Star hstar_pos).mpr rfl).symm
  have hcMin_nn : 0 ≤ cMin := by simp only [cMin]; positivity
  refine ⟨hstar_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hK4_eq tol₀Star hstar_pos, hK4_eq t ht, hgstar]
    exact pow_le_pow_left₀ hcMin_nn (hamgm t ht) 2
  · rw [hK4_eq t ht, hK4_eq tol₀Star hstar_pos, hgstar, ← hamgm_eq t ht,
      sq_eq_sq₀ (hg_pos t ht).le hcMin_nn, eq_comm]

/-- Complexity specialization to the 3D needle problem ($d = 3, p = 2$): adaptive MLMC achieves
optimal $\mathcal{O}(\mathrm{TOL}^{-2})$ work scaling. -/
theorem remark6_needle_3d {C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦ amlmcContinuousWorkReal 3 2 C tol₀ θ Cξ V₀ v₁ e₂ tol / tol ^ (-(2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK 3 2 C tol₀ θ Cξ V₀ v₁ e₂)) :=
  cor_amlmc_complexity_lt (by norm_num) (by norm_num) hC0 hC1 htol₀ hθ1

/-- Complexity specialization to the 4D needle problem ($d = 4, p = 2$): adaptive MLMC achieves
$\mathcal{O}(\mathrm{TOL}^{-2} (\log \mathrm{TOL}^{-1})^2)$ work scaling. -/
theorem remark6_needle_4d {C tol₀ θ Cξ V₀ v₁ e₂ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (htol₀ : 0 < tol₀) (hθ1 : θ < 1) :
    Tendsto (fun tol ↦
        amlmcContinuousWorkReal 4 2 C tol₀ θ Cξ V₀ v₁ e₂ tol /
          (tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hierarchyConstK 4 2 C tol₀ θ Cξ V₀ v₁ e₂)) :=
  cor_amlmc_complexity_eq (by norm_num) (by norm_num) hC0 hC1 htol₀ hθ1

/-- The magnitude of the signed global error estimate is bounded by the unsigned absolute error
estimate. -/
theorem abs_signedErrorEstimate_le_absErrorEstimate {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    |signedErrorEstimate s r| ≤ absErrorEstimate s r := by
  rw [signedErrorEstimate_apply, absErrorEstimate_apply]; exact Finset.abs_sum_le_sum_abs r s

/-- For nonzero approximate error density $\tilde{\rho}$ and nonnegative lower cutoff $\delta$,
the regularized error density has magnitude $\max\{|\tilde{\rho}|, \delta\}$ (and hence at least
$\delta$). -/
theorem abs_regularizedErrorDensity_eq {ρTilde δ : ℝ} (hρ : ρTilde ≠ 0) (hδ : 0 ≤ δ) :
    |regularizedErrorDensity ρTilde δ| = max |ρTilde| δ ∧
      δ ≤ |regularizedErrorDensity ρTilde δ| := by
  have hmax : 0 ≤ max |ρTilde| δ := le_trans hδ (le_max_right _ _)
  have habs : |regularizedErrorDensity ρTilde δ| = max |ρTilde| δ := by
    rw [regularizedErrorDensity_apply]
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · rw [sign_neg hneg]; simp [abs_of_nonneg hmax]
    · rw [sign_pos hpos]; simp [abs_of_nonneg hmax]
  exact ⟨habs, habs ▸ le_max_right _ _⟩

/-- Whenever $\delta \le |\tilde{\rho}|$, the lower-cutoff regularization leaves $\tilde{\rho}$
unchanged. -/
theorem regularizedErrorDensity_eq_self {ρTilde δ : ℝ} (h : δ ≤ |ρTilde|) :
    regularizedErrorDensity ρTilde δ = ρTilde := by
  rw [regularizedErrorDensity_apply, max_eq_left h]
  rcases lt_trichotomy ρTilde 0 with hneg | rfl | hpos
  · rw [sign_neg hneg, abs_of_neg hneg]; simp
  · simp
  · rw [sign_pos hpos, abs_of_pos hpos]; simp

/-- If the cellwise stopping condition holds with at most $\mathcal{N}_\ell$ cells, then the
signed global error estimate does not exceed $C_S \mathrm{TOL}_\ell$. -/
theorem signedErrorEstimate_le_of_meshStoppingCond {ι : Type*} {s : Finset ι} {r : ι → ℝ}
    {C_S tolL Ncal : ℝ} (hstop : meshStoppingCond s r C_S tolL Ncal) (hN : 0 < Ncal)
    (hcard : (s.card : ℝ) ≤ Ncal) (hCtol : 0 ≤ C_S * tolL) :
    signedErrorEstimate s r ≤ C_S * tolL := by
  rw [signedErrorEstimate_apply]; rw [meshStoppingCond_iff] at hstop
  calc ∑ K ∈ s, r K
      ≤ ∑ _K ∈ s, C_S * (tolL / Ncal) := Finset.sum_le_sum fun K hK ↦ (hstop K hK).le
    _ = (C_S * tolL) * ((s.card : ℝ) / Ncal) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_S * tolL) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hN).mpr hcard) hCtol
    _ = C_S * tolL := mul_one _

/-- If in addition the mesh has at least one cell, the stopping condition yields a strict
inequality on the signed global error estimate. -/
theorem signedErrorEstimate_lt_of_meshStoppingCond {ι : Type*} {s : Finset ι} {r : ι → ℝ}
    {C_S tolL Ncal : ℝ} (hstop : meshStoppingCond s r C_S tolL Ncal) (hs : s.Nonempty)
    (hN : 0 < Ncal) (hcard : (s.card : ℝ) ≤ Ncal) (hCtol : 0 ≤ C_S * tolL) :
    signedErrorEstimate s r < C_S * tolL := by
  rw [signedErrorEstimate_apply]; rw [meshStoppingCond_iff] at hstop
  calc ∑ K ∈ s, r K
      < ∑ _K ∈ s, C_S * (tolL / Ncal) := Finset.sum_lt_sum_of_nonempty hs fun K hK ↦ hstop K hK
    _ = (C_S * tolL) * ((s.card : ℝ) / Ncal) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_S * tolL) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hN).mpr hcard) hCtol
    _ = C_S * tolL := mul_one _

/-- When $C_R \le C_S$, any cell violating the stopping threshold automatically triggers the
refinement criterion. -/
theorem cellRefinementCond_of_not_meshStoppingCond {rK C_R C_S tolL Ncal : ℝ}
    (hC : C_R ≤ C_S) (hRatio : 0 ≤ tolL / Ncal) (hnot : ¬ rK < C_S * (tolL / Ncal)) :
    cellRefinementCond rK C_R tolL Ncal := by
  rw [cellRefinementCond_iff]
  exact le_trans (mul_le_mul_of_nonneg_right hC hRatio) (not_lt.mp hnot)

/-- The stochastic mesh acceptance criterion is monotone in the bias tolerance. -/
theorem stochAcceptanceCond_mono {D : Type*} [MeasurableSpace D] {ν : Measure D}
    {d p tol₁ tol₂ R : ℝ} {ρTilde h : D → ℝ} (hR : 0 < R) (htol : tol₁ ≤ tol₂)
    (hacc : stochAcceptanceCond ν d p tol₁ R ρTilde h) :
    stochAcceptanceCond ν d p tol₂ R ρTilde h := by
  rw [stochAcceptanceCond_iff] at hacc ⊢
  exact le_trans hacc (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htol hR.le)
    (abs_nonneg _))

/-- The optimal stochastic adaptive mesh satisfies the stochastic acceptance condition with
equality when $R = \int_{\mathcal{D}} \mathbb{E}[\rho^{d/(p+d)}]$. -/
theorem stochAcceptanceCond_optStochAdaptiveMesh {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] (ν : Measure D) (μ : Measure Ω) {d p tolBias : ℝ} (hd : 0 < d)
    (hp : 0 < p) (htol : 0 ≤ tolBias) (ρ : D → Ω → ℝ) (ω : Ω) (hρ : ∀ᵐ x ∂ν, 0 ≤ ρ x ω)
    (hR : 0 < ∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν) :
    stochAcceptanceCond ν d p tolBias
      (∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν)
      (fun x ↦ ρ x ω) (fun x ↦ optStochAdaptiveMesh ν μ d p tolBias ρ x ω) := by
  set R : ℝ := ∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν
  rw [stochAcceptanceCond_iff]
  have hcongr : (fun x ↦ ρ x ω * (optStochAdaptiveMesh ν μ d p tolBias ρ x ω) ^ p) =ᵐ[ν]
      (fun x ↦ (tolBias / R) * (ρ x ω) ^ (d / (p + d))) := by
    filter_upwards [hρ] with x hx
    rw [optStochAdaptiveMesh_apply,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg htol _) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg hx _),
      Real.div_rpow (Real.rpow_nonneg htol _) (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul htol, ← Real.rpow_mul hR.le, one_div_mul_cancel hp.ne',
      Real.rpow_one, Real.rpow_one, ← mul_assoc, mul_comm (ρ x ω), mul_assoc,
      rpow_one_sub_div_add hx hd hp]
  rw [integral_congr_ae hcongr, integral_const_mul, abs_mul,
    abs_of_nonneg (div_nonneg htol hR.le)]

end Papers.arxiv_2206_10314

end
