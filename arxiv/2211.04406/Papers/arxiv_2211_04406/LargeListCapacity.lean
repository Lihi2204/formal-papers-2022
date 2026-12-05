module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.EliasBassalygo
public import Papers.arxiv_2211_04406.SphericalImproved
public import Papers.arxiv_2211_04406.UnboundedPeriodicBound

import PaperLib.Geometry.Sphere.AsymptoticCovering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Large-`L` List-Decoding Capacities

This module formalizes Section 4 (`\label{sec:listdec-cap-large}`,
`\label{thm:listdec-cap-large-bdd}`, `\label{thm:avgrad-listdec-cap-large-bdd}`,
`\label{thm:listdec-cap-large-unbdd}`, `\label{thm:avgrad-listdec-cap-large-unbdd}`) of
`arXiv:2211.04406` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».listdec_cap_large_bdd_achievable`,
  `listdec_cap_large_bdd_converse`, `tendsto_boundedCapacity_atTop`,
  `largeLBoundedCapacity_eq`: bounded large-`L` list-decoding capacity
  `C_LD(P, N) = (1 / 2) * log (P / N)` for `0 < N ≤ P` (`\label{thm:listdec-cap-large-bdd}`).
- `Papers.«arxiv-2211.04406».tendsto_boundedAvgRadCapacity_atTop`,
  `largeLBoundedAvgRadCapacity_eq`, `largeLBoundedAvgRadCapacity_eq_zero_of_lt`: repaired bounded
  average-radius large-`L` capacity (`\label{thm:avgrad-listdec-cap-large-bdd}`) for `0 < N ≤ P`
  and vanishing for `0 < P < N`.
- `Papers.«arxiv-2211.04406».listdec_cap_large_unbdd_achievable`,
  `listdec_cap_large_unbdd_converse`, `tendsto_unboundedCapacity_atTop`,
  `largeLUnboundedCapacity_eq`: unbounded large-`L` list-decoding capacity
  `C_LD(N) = (1 / 2) * log (1 / (2πe N))` (`\label{thm:listdec-cap-large-unbdd}`).
- `Papers.«arxiv-2211.04406».tendsto_unboundedAvgRadCapacity_atTop`,
  `largeLUnboundedAvgRadCapacity_eq`: unbounded average-radius large-`L` capacity
  `\ol C_LD(N) = (1 / 2) * log (1 / (2πe N))` (`\label{thm:avgrad-listdec-cap-large-unbdd}`).

## Source correspondence

Corresponds to Section 4 (`\label{sec:listdec-cap-large}`, `\label{thm:listdec-cap-large-bdd}`,
`\label{thm:avgrad-listdec-cap-large-bdd}`, `\label{thm:listdec-cap-large-unbdd}`,
`\label{thm:avgrad-listdec-cap-large-unbdd}`) of `arXiv:2211.04406`.

## Formalization Notes

In Theorem 2 (`\label{thm:avgrad-listdec-cap-large-bdd}`, compiled line 389), the condition `N ≤ P`
is omitted: the compiled theorem asserts `\ol C_LD(P, N) = (1 / 2) log (P / N)` for all `P, N > 0`,
whereas for `0 < P < N`, `plotkin_boundedCapacity_eq_zero` gives `boundedAvgRadCapacity P N L = 0`
for every `L ≥ 2`, hence `largeLBoundedAvgRadCapacity P N = 0 ≠ (1 / 2) log (P / N) < 0`. This
module proves the repaired equality for `0 < N ≤ P` (`largeLBoundedAvgRadCapacity_eq`) and the
exact value `0` for `0 < P < N` (`largeLBoundedAvgRadCapacity_eq_zero_of_lt`).
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Private Helpers: Arithmetic, `EReal` Limits, and Covering Plumbing -/

private lemma log_two_gt_half_ll : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (3 / 4 : ℝ) ≤ Real.exp (-((1 : ℝ) / 4)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 4))]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (-((1 : ℝ) / 4)) = -((1 : ℝ) / 2) by norm_num,
    Real.exp_neg, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (1 / 2 : ℝ)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)

private lemma smul_closedBall_zero_one_ll {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
  ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨K⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hK.ne',
    one_smul]⟩⟩
  · subst h; rw [norm_smul, Real.norm_of_nonneg hK.le]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le), inv_mul_le_iff₀ hK]; simpa using hx

private lemma tendsto_ereal_of_bounds {f : ℕ → EReal} {lo hi : ℕ → ℝ} {c : ℝ}
    (hlo : Tendsto lo atTop (nhds c)) (hhi : Tendsto hi atTop (nhds c))
    (hle : ∀ᶠ L : ℕ in atTop, (lo L : EReal) ≤ f L)
    (hge : ∀ᶠ L : ℕ in atTop, f L ≤ (hi L : EReal)) :
    Tendsto f atTop (nhds (c : EReal)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_coe_real_ereal.tendsto c).comp hlo)
    ((continuous_coe_real_ereal.tendsto c).comp hhi) hle hge

private lemma limsup_ereal_le_of_tendsto {f : ℝ → ℝ} {g : ℝ → EReal} {R₀ : ℝ}
    (hf : Tendsto f atTop (nhds R₀)) (hle : ∀ᶠ K : ℝ in atTop, g K ≤ (f K : EReal)) :
    Filter.limsup g atTop ≤ (R₀ : EReal) := by
  have hstep : ∀ m : ℝ, R₀ < m → Filter.limsup g atTop ≤ (m : EReal) := fun m hm ↦
    Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ <|
      (hle.and (hf.eventually (Iio_mem_nhds hm))).mono
        fun _ ⟨hK, hKm⟩ ↦ hK.trans (EReal.coe_le_coe_iff.2 hKm.le)
  refine le_of_forall_gt fun a ha ↦ ?_
  induction a using EReal.rec with
  | top => exact (hstep (R₀ + 1) (by linarith)).trans_lt (EReal.coe_lt_top _)
  | bot => exact absurd ha (not_lt_of_ge bot_le)
  | coe r =>
    have hr := EReal.coe_lt_coe_iff.1 ha
    exact (hstep _ (by linarith : R₀ < (R₀ + r) / 2)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by linarith))

private lemma tendsto_log_add_div_zero (a : ℝ) :
    Tendsto (fun K : ℝ ↦ Real.log ((K + a) / K)) atTop (nhds 0) := by
  have h1 : Tendsto (fun K : ℝ ↦ 1 + a / K) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun K : ℝ ↦ (K + a) / K) atTop (nhds 1) :=
    h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ by field_simp [hK.ne'])
  simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h2

private lemma ncard_biUnion_finset_le_ll {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ i ∈ t, f i)).trans
      (Nat.add_le_add_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma exists_large_L_ceil {ε C : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hC : 5 / 2 ≤ C) :
    let ε' := (2 / 5 : ℝ) * ε
    let m := (1 / ε') * Real.log (1 / ε')
    let L := Nat.ceil m + 1
    2 ≤ L ∧ (L : ℝ) ≤ (C / ε) * Real.log (C / ε) + 2 ∧ 1 < m ∧
      1 / 2 < Real.log (1 / ε') := by
  intro ε' m L
  have hε'0 : 0 < ε' := by positivity
  have h1div_le : 1 / ε' ≤ C / ε := by
    rw [div_le_div_iff₀ hε'0 hε0]; dsimp only [ε']; nlinarith
  have h2le : 2 ≤ 1 / ε' := by rw [le_div_iff₀ hε'0]; dsimp [ε']; linarith
  have hlog_ge : 1 / 2 < Real.log (1 / ε') :=
    lt_of_lt_of_le log_two_gt_half_ll (Real.log_le_log two_pos h2le)
  have hm_gt1 : 1 < m := by dsimp [m]; nlinarith
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.ceil m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
    dsimp [L]; omega
  have hm_le : m ≤ (C / ε) * Real.log (C / ε) :=
    mul_le_mul h1div_le (Real.log_le_log (by positivity) h1div_le) (by linarith) (by positivity)
  have hceil_lt : (Nat.ceil m : ℝ) < m + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨hL2, by dsimp [L]; push_cast; linarith, hm_gt1, hlog_ge⟩

/-! ### Private Helpers: Finite-`n` Covering and Volume-Packing Bounds -/

private lemma bounded_shell_cover_ncard_le {n L K_rad : ℕ} (hn : 1 ≤ n)
    (hK_pos : 0 < K_rad) {P N δ α : ℝ} (hN : 0 < N) (hP : 0 < P) (hδ : 0 < δ) (hδN : δ < N)
    (hK_ge : Real.sqrt (P / δ) ≤ (K_rad : ℝ)) (hcos_pos : 0 < Real.cos α)
    (hsin_sq : (Real.sin α) ^ 2 = (N - δ) / P)
    {U : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hU_cov : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
      ⋃ u ∈ U, Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L C) :
    C.ncard ≤ (L - 1) * (1 + K_rad * U.card) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hC_fin : C.Finite := hC.finite hn hN
  have hC_ball : C ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) :=
    (isBoundedMultiplePacking_iff.1 hC).1
  have hball_bd : ∀ y : EuclideanSpace ℝ (Fin n),
      (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).ncard ≤ L - 1 := fun y ↦ by
    have hcard := isUnboundedMultiplePacking_iff.1 (isBoundedMultiplePacking_iff.1 hC).2 y
    have hfin := hC_fin.inter_of_left (closedBall y (Real.sqrt ((n : ℝ) * N)))
    have henc : (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard =
        ((C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).ncard : ℕ∞) := by
      rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hfin]
    rw [henc] at hcard; exact_mod_cast hcard
  set R_max : ℝ := Real.sqrt ((n : ℝ) * P)
  set step : ℝ := R_max / (K_rad : ℝ)
  have hKr_pos : (0 : ℝ) < K_rad := Nat.cast_pos.2 hK_pos
  have hstep_le : step ≤ Real.sqrt ((n : ℝ) * δ) := by
    dsimp [step, R_max]; rw [div_le_iff₀ hKr_pos]
    have h1 : Real.sqrt ((n : ℝ) * P) = Real.sqrt (P / δ) * Real.sqrt ((n : ℝ) * δ) := by
      rw [← Real.sqrt_mul (div_pos hP hδ).le]; congr 1; field_simp [hδ.ne']
    rw [h1, mul_comm (Real.sqrt ((n : ℝ) * δ))]
    exact mul_le_mul_of_nonneg_right hK_ge (Real.sqrt_nonneg _)
  let center : Fin K_rad → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun k u ↦ ((((k : ℕ) + 1 : ℝ) * step) * Real.cos α) • (u : EuclideanSpace ℝ (Fin n))
  have hcover : C ⊆ (C ∩ closedBall 0 (Real.sqrt ((n : ℝ) * N))) ∪
      ⋃ p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U,
        (C ∩ closedBall (center p.1 p.2) (Real.sqrt ((n : ℝ) * N))) := by
    intro x hxC
    have hxR : ‖x‖ ≤ R_max := mem_closedBall_zero_iff.1 (hC_ball hxC)
    by_cases hx0 : ‖x‖ ≤ Real.sqrt ((n : ℝ) * N)
    · exact Or.inl ⟨hxC, mem_closedBall_zero_iff.2 hx0⟩
    · right
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (Real.sqrt_nonneg _) (lt_of_not_ge hx0)
      have hstep_pos : 0 < step := div_pos (Real.sqrt_pos.2 (mul_pos hn_pos hP)) hKr_pos
      set idx : ℕ := min (K_rad - 1) (Nat.floor (‖x‖ / step))
      let k : Fin K_rad := ⟨idx, lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)⟩
      set rk : ℝ := ((idx : ℝ) + 1) * step
      have hrk_hi : ‖x‖ ≤ rk := by
        dsimp [rk, idx]
        by_cases hfl : Nat.floor (‖x‖ / step) ≤ K_rad - 1
        · rw [min_eq_right hfl]
          linarith [(div_lt_iff₀ hstep_pos).1 (Nat.lt_floor_add_one (‖x‖ / step))]
        · rw [min_eq_left (by omega),
            show ((K_rad - 1 : ℕ) : ℝ) + 1 = (K_rad : ℝ) by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]; ring,
            show (K_rad : ℝ) * step = R_max by dsimp [step]; field_simp [hKr_pos.ne']]
          exact hxR
      have hrk_lo : rk - step ≤ ‖x‖ := by
        dsimp [rk, idx]
        have hle_fl : ((min (K_rad - 1) (Nat.floor (‖x‖ / step)) : ℕ) : ℝ) ≤ ‖x‖ / step :=
          (Nat.cast_le.2 (Nat.min_le_right _ _)).trans (Nat.floor_le (by positivity))
        linarith [(le_div_iff₀ hstep_pos).1 hle_fl]
      have hunit : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      rcases Set.mem_iUnion₂.1 (hU_cov (Set.mem_univ ⟨‖x‖⁻¹ • x, hunit⟩)) with ⟨u, huU, hxu⟩
      refine Set.mem_iUnion₂.2 ⟨(k, u), Finset.mem_product.2 ⟨Finset.mem_univ k, huU⟩, hxC, ?_⟩
      rw [mem_closedBall, dist_eq_norm]; refine Real.le_sqrt_of_sq_le ?_
      have hinner : ‖x‖ * Real.cos α ≤ ⟪x, (u : EuclideanSpace ℝ (Fin n))⟫ := by
        have h1 : Real.cos α ≤ ⟪‖x‖⁻¹ • x, (u : EuclideanSpace ℝ (Fin n))⟫ :=
          Metric.mem_closedSphericalCap.1 hxu
        rw [inner_smul_left, RCLike.conj_to_real] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at h2
      have hexp : ‖x - center k u‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * (rk * Real.cos α) * ⟪x, (u : EuclideanSpace ℝ (Fin n))⟫ +
            (rk * Real.cos α) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
          Real.norm_eq_abs, sq_abs, inner_smul_right]
        dsimp [center, k, rk]; ring
      have hcs : ‖x - center k u‖ ^ 2 ≤
          ‖x‖ ^ 2 * (Real.sin α) ^ 2 + (rk - ‖x‖) ^ 2 * (Real.cos α) ^ 2 := by
        have hprod := mul_le_mul_of_nonneg_left hinner
          (mul_nonneg (by positivity : (0 : ℝ) ≤ rk) hcos_pos.le)
        have h2 : ‖x‖ ^ 2 - 2 * (rk * Real.cos α) * (‖x‖ * Real.cos α) + (rk * Real.cos α) ^ 2 =
            ‖x‖ ^ 2 * (Real.sin α) ^ 2 + (rk - ‖x‖) ^ 2 * (Real.cos α) ^ 2 := by
          rw [show (Real.sin α) ^ 2 = 1 - (Real.cos α) ^ 2 by linarith [Real.sin_sq_add_cos_sq α]]
          ring
        linarith
      have hterm1 : ‖x‖ ^ 2 * (Real.sin α) ^ 2 ≤ (n : ℝ) * (N - δ) := by
        have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) * P := by
          calc ‖x‖ ^ 2 ≤ R_max ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
            _ = (n : ℝ) * P := Real.sq_sqrt (by positivity)
        calc ‖x‖ ^ 2 * (Real.sin α) ^ 2 ≤ ((n : ℝ) * P) * ((N - δ) / P) := by
              rw [hsin_sq]; exact mul_le_mul_of_nonneg_right hsq (div_pos (sub_pos.2 hδN) hP).le
          _ = (n : ℝ) * (N - δ) := by field_simp [hP.ne']
      have hterm2 : (rk - ‖x‖) ^ 2 * (Real.cos α) ^ 2 ≤ (n : ℝ) * δ := by
        have hsq : (rk - ‖x‖) ^ 2 ≤ (n : ℝ) * δ := by
          calc (rk - ‖x‖) ^ 2 ≤ (Real.sqrt ((n : ℝ) * δ)) ^ 2 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 2
            _ = (n : ℝ) * δ := Real.sq_sqrt (by positivity)
        have hcos1 : (Real.cos α) ^ 2 ≤ 1 := by
          linarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.sin α)]
        exact (mul_le_mul_of_nonneg_left hcos1 (sq_nonneg _)).trans (by linarith)
      linarith
  have hfin_uni : (⋃ p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U,
      (C ∩ closedBall (center p.1 p.2) (Real.sqrt ((n : ℝ) * N)))).Finite :=
    ((Finset.univ : Finset (Fin K_rad)) ×ˢ U).finite_toSet.biUnion
      fun _ _ ↦ hC_fin.inter_of_left _
  calc C.ncard
      ≤ ((C ∩ closedBall 0 (Real.sqrt ((n : ℝ) * N))) ∪
          ⋃ p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U,
            (C ∩ closedBall (center p.1 p.2) (Real.sqrt ((n : ℝ) * N)))).ncard :=
        Set.ncard_le_ncard hcover ((hC_fin.inter_of_left _).union hfin_uni)
    _ ≤ (C ∩ closedBall 0 (Real.sqrt ((n : ℝ) * N))).ncard +
          (⋃ p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U,
            (C ∩ closedBall (center p.1 p.2) (Real.sqrt ((n : ℝ) * N)))).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (L - 1) + ∑ p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U,
          (C ∩ closedBall (center p.1 p.2) (Real.sqrt ((n : ℝ) * N))).ncard :=
        Nat.add_le_add (hball_bd 0)
          (ncard_biUnion_finset_le_ll _ _ fun _ _ ↦ hC_fin.inter_of_left _)
    _ ≤ (L - 1) + ∑ _p ∈ (Finset.univ : Finset (Fin K_rad)) ×ˢ U, (L - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun p _ ↦ hball_bd (center p.1 p.2)) _
    _ = (L - 1) * (1 + K_rad * U.card) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring

private lemma unbounded_ball_ncard_mul_volume_le {n L : ℕ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    {N K : ℝ} (hN : 0 < N) (hK : 0 < K) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsUnboundedMultiplePacking n N L C) :
    ((C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).ncard : ℝ) *
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * N)))).toReal ≤
      (L - 1 : ℝ) *
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n))
          (K + Real.sqrt ((n : ℝ) * N)))).toReal := by
  classical
  set rN : ℝ := Real.sqrt ((n : ℝ) * N)
  have hrN_nn : 0 ≤ rN := Real.sqrt_nonneg _
  have hCK_fin : (C ∩ closedBall 0 K).Finite := hC.finite_inter_closedBall hn hN hK.le
  let s : Finset (EuclideanSpace ℝ (Fin n)) := hCK_fin.toFinset
  let B_out : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (K + rN)
  have hint : ∀ c ∈ s, IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y)
      B_out volume := fun _ _ ↦
    (integrableOn_const (measure_closedBall_lt_top.ne)).indicator
      isClosed_closedBall.measurableSet
  have hpt : ∀ y ∈ B_out,
      (∑ c ∈ s, (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y) ≤ (L - 1 : ℝ) := by
    intro y _
    have hle_nat : (s.filter fun c ↦ y ∈ closedBall c rN).card ≤ L - 1 := by
      have hsub : ((s.filter fun c ↦ y ∈ closedBall c rN :
            Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ⊆
          C ∩ closedBall y rN := by
        intro c hc
        rcases Finset.mem_filter.1 (Finset.mem_coe.1 hc) with ⟨hcs, hcy⟩
        exact ⟨(hCK_fin.mem_toFinset.1 hcs).1, by rwa [mem_closedBall, dist_comm]⟩
      have h1 := Set.encard_le_encard hsub
      rw [Set.encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1.trans ((isUnboundedMultiplePacking_iff.1 hC) y)
    have hsum_card : (∑ c ∈ s, (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y) =
        ((s.filter fun c ↦ y ∈ closedBall c rN).card : ℝ) := by
      simp [Set.indicator, Finset.sum_boole]
    rw [hsum_card, show (L - 1 : ℝ) = ((L - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hL1, Nat.cast_one]]
    exact_mod_cast hle_nat
  have hle_int : ∫ y in B_out,
      (∑ c ∈ s, (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y) ∂volume ≤
      (L - 1 : ℝ) * (volume B_out).toReal := by
    calc ∫ y in B_out, (∑ c ∈ s, (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y) ∂volume
        ≤ ∫ _y in B_out, (L - 1 : ℝ) ∂volume :=
          setIntegral_mono_on (integrable_finsetSum s hint)
            (integrableOn_const (measure_closedBall_lt_top.ne))
            isClosed_closedBall.measurableSet hpt
      _ = (L - 1 : ℝ) * (volume B_out).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hterm_eq : ∀ c ∈ s, ∫ y in B_out, (closedBall c rN).indicator (fun _ ↦ (1 : ℝ)) y ∂volume =
      (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) rN)).toReal := fun c hc ↦ by
    have hcK : ‖c‖ ≤ K := mem_closedBall_zero_iff.1 ((hCK_fin.mem_toFinset.1 hc).2)
    have hsub_ball : closedBall c rN ⊆ B_out := fun y hy ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖y - c‖ ≤ rN := by simpa [mem_closedBall, dist_eq_norm] using hy
      have htri : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (y - c) c
      linarith
    rw [setIntegral_indicator isClosed_closedBall.measurableSet, Set.inter_eq_right.2 hsub_ball,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_real_closedBall_eq n hrN_nn c, ← volume_real_closedBall_eq n hrN_nn 0]
  rw [integral_finsetSum s hint, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
    show s.card = (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).ncard from
      (Set.ncard_eq_toFinset_card _ hCK_fin).symm] at hle_int
  exact hle_int

private lemma eventually_plotkin_ratio_le {P N : ℝ} (hP : 0 < P) (hlt : N < P) :
    ∀ᶠ L : ℕ in atTop, 2 ≤ L ∧ N / P ≤ ((L : ℝ) - 1) / (L : ℝ) := by
  refine (eventually_ge_atTop 2).and ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (P / (P - N)) + 1)] with L hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hLge : P / (P - N) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈P / (P - N)⌉₊ ≤ L))
  have hmul : P ≤ (L : ℝ) * (P - N) := (div_le_iff₀ (sub_pos.2 hlt)).1 hLge
  rw [div_le_div_iff₀ hP hLpos]; linarith

public section

/-! ### 1. Bounded Large-`L` List-Decoding Capacity (`\label{thm:listdec-cap-large-bdd}`) -/

/-- Bounded large-`L` achievability (`\label{thm:listdec-cap-large-bdd}` item 1): for `0 < N ≤ P`
and `0 < ε ≤ 1 / 2`, there exists `L ≥ 2` with `L ≤ (6 / ε) * log (6 / ε) + 2` achieving rate
`(1 / 2) * log (P / N) - ε` under both average-radius and regular list-decoding. -/
theorem listdec_cap_large_bdd_achievable {P N ε : ℝ} (hN : 0 < N) (hNP : N ≤ P)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ (6 / ε) * Real.log (6 / ε) + 2 ∧
      (((1 / 2) * Real.log (P / N) - ε : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L ∧
      (((1 / 2) * Real.log (P / N) - ε : ℝ) : EReal) ≤ boundedCapacity P N L := by
  have hP : 0 < P := lt_of_lt_of_le hN hNP
  set ε' : ℝ := (2 / 5 : ℝ) * ε
  set m : ℝ := (1 / ε') * Real.log (1 / ε')
  set L : ℕ := Nat.ceil m + 1
  obtain ⟨hL2, hL_le, hm_gt1, hlog_ge⟩ :=
    exists_large_L_ceil hε0 hε_half (by norm_num : (5 / 2 : ℝ) ≤ 6)
  have hε'0 : 0 < ε' := by positivity
  have havg : (((1 / 2) * Real.log (P / N) - ε : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
    by_cases hcond : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)
    · have hlt : N < P := by
        have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
        exact (div_lt_one hP).1 (lt_of_le_of_lt hcond (by rw [div_lt_one hLpos]; linarith))
      have hgap := sphericalImprovedBound_large_L_gap hN hlt hε'0 (by dsimp [ε']; linarith)
        (L := L) le_rfl
      rw [show (5 / 2 : ℝ) * ε' = ε by dsimp [ε']; ring] at hgap
      exact (EReal.coe_le_coe_iff.2 hgap).trans (lb_spherical_improved hL2 hP hN hcond)
    · push Not at hcond
      have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
      have hLm1_ge : m ≤ (L : ℝ) - 1 := by dsimp [L]; push_cast; linarith [Nat.le_ceil m]
      have hLm1_pos : 0 < (L : ℝ) - 1 := by linarith
      have hPN_lt : P / N < (L : ℝ) / ((L : ℝ) - 1) := by
        simpa [inv_div] using (inv_lt_inv₀ (div_pos hN hP) (div_pos hLm1_pos hLpos)).2 hcond
      have hlog_lt : Real.log (P / N) < 1 / ((L : ℝ) - 1) := by
        linarith [Real.log_lt_log (div_pos hP hN) hPN_lt,
          Real.log_le_sub_one_of_pos (div_pos hLpos hLm1_pos),
          show (L : ℝ) / ((L : ℝ) - 1) - 1 = 1 / ((L : ℝ) - 1) by field_simp [hLm1_pos.ne']; ring]
      have hinv_le : 1 / ((L : ℝ) - 1) ≤ 2 * ε' :=
        (one_div_le_one_div_of_le (by linarith) hLm1_ge).trans <| by
          rw [show 1 / m = ε' / Real.log (1 / ε') by
            dsimp [m]; field_simp [hε'0.ne', (by positivity : Real.log (1 / ε') ≠ 0)],
            div_le_iff₀ (by positivity)]
          nlinarith
      have hneg : (1 / 2) * Real.log (P / N) - ε ≤ 0 := by dsimp [ε'] at *; linarith
      exact (EReal.coe_le_coe_iff.2 hneg).trans (zero_le_boundedAvgRadCapacity hL2)
  exact ⟨L, hL2, hL_le, havg,
    havg.trans (boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega))⟩

/-- Bounded exponential list-size converse (`\label{thm:listdec-cap-large-bdd}` item 2): for
`0 < N ≤ P` and `0 < ε`, eventually for all `n`, any `(P, N, L - 1)`-multiple packing `C ⊆ ℝⁿ`
with `1 ≤ L` and rate at least `(1 / 2) * log (P / N) + ε` must satisfy
`exp (n * (ε / 2)) ≤ L`. -/
theorem listdec_cap_large_bdd_converse {P N ε : ℝ} (hN : 0 < N) (hNP : N ≤ P) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ), 1 ≤ L → ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsBoundedMultiplePacking n P N L C →
      (((1 / 2) * Real.log (P / N) + ε : ℝ) : EReal) ≤ boundedRate n C →
        Real.exp ((n : ℝ) * (ε / 2)) ≤ (L : ℝ) := by
  have hP : 0 < P := lt_of_lt_of_le hN hNP
  set δ : ℝ := N * (1 - Real.exp (-(ε / 2)))
  have hδ_pos : 0 < δ := mul_pos hN (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
  have hNsub : N - δ = N * Real.exp (-(ε / 2)) := by dsimp [δ]; ring
  have hNsub_pos : 0 < N - δ := by rw [hNsub]; positivity
  set s : ℝ := Real.sqrt ((N - δ) / P)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hNsub_pos hP)
  have hs_lt1 : s < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (div_pos hNsub_pos hP).le (by rw [div_lt_one hP]; linarith)
  set α : ℝ := Real.arcsin s
  have hα0 : 0 < α := Real.arcsin_pos.2 hs_pos
  have hα_half : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hs_lt1
  have hsin_sq : (Real.sin α) ^ 2 = (N - δ) / P := by
    rw [Real.sin_arcsin (by linarith) hs_lt1.le]; exact Real.sq_sqrt (div_pos hNsub_pos hP).le
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_half⟩
  have hlog_sin : Real.log (1 / Real.sin α) = (1 / 2) * Real.log (P / N) + ε / 4 := by
    have h1 : Real.log (1 / Real.sin α) = (1 / 2) * Real.log ((1 / Real.sin α) ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    have hinv_sq : (1 / Real.sin α) ^ 2 = (P / N) * Real.exp (ε / 2) := by
      rw [one_div, inv_pow, hsin_sq, inv_div, hNsub, div_mul_eq_div_div,
        div_eq_mul_inv (P / N), ← Real.exp_neg, neg_neg]
    rw [h1, hinv_sq, Real.log_mul (div_pos hP hN).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  set K_rad : ℕ := Nat.ceil (Real.sqrt (P / δ)) + 1
  have hK_ge : Real.sqrt (P / δ) ≤ (K_rad : ℝ) := by
    have := Nat.le_ceil (Real.sqrt (P / δ)); dsimp [K_rad]; push_cast; linarith
  have hK_log : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((K_rad : ℝ) + 1)) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ((K_rad : ℝ) + 1))
  filter_upwards [eventually_ge_atTop 1,
    Metric.exists_sphericalCap_cover_limsup_le hα0 (by linarith [Real.pi_pos]) (ε / 8)
      (by positivity),
    hK_log.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8))]
      with n hn ⟨U, hU_cov, hU_card⟩ hKlog
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro L hL1 C hC hrate
  have hC_fin : C.Finite := hC.finite hn hN
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [boundedRate_empty hn] at hrate; exact absurd hrate (not_le_of_gt (EReal.bot_lt_coe _))
  · have hcard_le := bounded_shell_cover_ncard_le hn (by dsimp [K_rad]; omega) hN hP hδ_pos
      (by linarith) hK_ge hcos_pos hsin_sq hU_cov hC
    have hC_pos : 0 < C.ncard := (Set.ncard_pos hC_fin).2 hC_ne
    have hU_ge1 : 1 ≤ U.card := by
      rcases Set.mem_iUnion₂.1 (hU_cov (Set.mem_univ
        ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩)) with ⟨u, huU, _⟩
      exact Finset.card_pos.2 ⟨u, huU⟩
    have hcard_real : (C.ncard : ℝ) ≤ (L : ℝ) * (((K_rad : ℝ) + 1) * (U.card : ℝ)) := by
      have h1 : (C.ncard : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (1 + (K_rad : ℝ) * (U.card : ℝ)) := by
        exact_mod_cast hcard_le
      have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ge1
      exact h1.trans (mul_le_mul (Nat.cast_le.2 (Nat.sub_le L 1)) (by linarith)
        (by positivity) (Nat.cast_nonneg L))
    rw [boundedRate_eq_of_finite_nonempty hC_fin hC_ne, EReal.coe_le_coe_iff] at hrate
    have hlog_C : (n : ℝ) * ((1 / 2) * Real.log (P / N) + ε) ≤ Real.log (C.ncard : ℝ) := by
      have := mul_le_mul_of_nonneg_left hrate hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL1
    have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.2 hU_ge1
    have hlog_le : Real.log (C.ncard : ℝ) ≤
        Real.log (L : ℝ) + Real.log ((K_rad : ℝ) + 1) + Real.log (U.card : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.2 hC_pos) hcard_real
      rw [Real.log_mul hLpos.ne' (by positivity), Real.log_mul (by positivity) hUpos.ne'] at h1
      linarith
    have hlog_U : Real.log (U.card : ℝ) ≤ (n : ℝ) * ((1 / 2) * Real.log (P / N) + 3 * ε / 8) := by
      have h1 := (Real.log_le_log hUpos hU_card).trans_eq (Real.log_exp _)
      rw [hlog_sin] at h1; linarith
    have hlog_K : Real.log ((K_rad : ℝ) + 1) ≤ (n : ℝ) * (ε / 8) := by
      have := mul_le_mul_of_nonneg_left hKlog.le hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    simpa only [Real.exp_log hLpos] using Real.exp_le_exp.2 (by linarith :
      (n : ℝ) * (ε / 2) ≤ Real.log (L : ℝ))

/-- Convergence of bounded average-radius capacity to `(1 / 2) * log (P / N)` as `L → ∞` for
`0 < N ≤ P` (repaired `\label{thm:avgrad-listdec-cap-large-bdd}`). -/
theorem tendsto_boundedAvgRadCapacity_atTop {P N : ℝ} (hN : 0 < N) (hNP : N ≤ P) :
    Tendsto (fun L : ℕ ↦ boundedAvgRadCapacity P N L) atTop
      (nhds (((1 / 2) * Real.log (P / N) : ℝ) : EReal)) := by
  have hP : 0 < P := lt_of_lt_of_le hN hNP
  rcases eq_or_lt_of_le hNP with rfl | hlt
  · rw [div_self hN.ne', Real.log_one, mul_zero]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦ ?_)
    have h1 : ((L : ℝ) - 1) / (L : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.2 (by omega))]; linarith
    exact (plotkin_boundedCapacity_eq_zero hL hN hN (by nlinarith)).2.symm
  · exact tendsto_ereal_of_bounds
      (tendsto_sphericalImprovedBound_atTop hN hlt) (tendsto_eb_bound_atTop hP hN)
      ((eventually_plotkin_ratio_le hP hlt).mono fun _ ⟨hL2, hcond⟩ ↦
        lb_spherical_improved hL2 hP hN hcond)
      ((eventually_plotkin_ratio_le hP hlt).mono fun _ ⟨hL2, hcond⟩ ↦
        elias_bassalygo_bounded_avgRad hL2 hP hN hcond)

/-- Convergence of bounded list-decoding capacity to `(1 / 2) * log (P / N)` as `L → ∞` for
`0 < N ≤ P` (`\label{thm:listdec-cap-large-bdd}`). -/
theorem tendsto_boundedCapacity_atTop {P N : ℝ} (hN : 0 < N) (hNP : N ≤ P) :
    Tendsto (fun L : ℕ ↦ boundedCapacity P N L) atTop
      (nhds (((1 / 2) * Real.log (P / N) : ℝ) : EReal)) := by
  have hP : 0 < P := lt_of_lt_of_le hN hNP
  rcases eq_or_lt_of_le hNP with rfl | hlt
  · rw [div_self hN.ne', Real.log_one, mul_zero]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦ ?_)
    have h1 : ((L : ℝ) - 1) / (L : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.2 (by omega))]; linarith
    exact (plotkin_boundedCapacity_eq_zero hL hN hN (by nlinarith)).1.symm
  · exact tendsto_ereal_of_bounds
      (tendsto_sphericalImprovedBound_atTop hN hlt) (tendsto_eb_bound_atTop hP hN)
      ((eventually_plotkin_ratio_le hP hlt).mono fun _ ⟨hL2, hcond⟩ ↦
        (lb_spherical_improved hL2 hP hN hcond).trans
          (boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega)))
      ((eventually_plotkin_ratio_le hP hlt).mono fun _ ⟨hL2, hcond⟩ ↦
        elias_bassalygo_bounded hL2 hP hN hcond)

/-- Large-`L` bounded list-decoding capacity (`\label{thm:listdec-cap-large-bdd}`): for
`0 < N ≤ P`, `largeLBoundedCapacity P N = (1 / 2) * log (P / N)`. -/
theorem largeLBoundedCapacity_eq {P N : ℝ} (hN : 0 < N) (hNP : N ≤ P) :
    largeLBoundedCapacity P N = (((1 / 2) * Real.log (P / N) : ℝ) : EReal) := by
  rw [largeLBoundedCapacity_def]
  exact (tendsto_boundedCapacity_atTop hN hNP).limsup_eq

/-- Repaired large-`L` bounded average-radius list-decoding capacity
(`\label{thm:avgrad-listdec-cap-large-bdd}`): for `0 < N ≤ P`,
`largeLBoundedAvgRadCapacity P N = (1 / 2) * log (P / N)`. -/
theorem largeLBoundedAvgRadCapacity_eq {P N : ℝ} (hN : 0 < N) (hNP : N ≤ P) :
    largeLBoundedAvgRadCapacity P N = (((1 / 2) * Real.log (P / N) : ℝ) : EReal) := by
  rw [largeLBoundedAvgRadCapacity_def]
  exact (tendsto_boundedAvgRadCapacity_atTop hN hNP).limsup_eq

/-- Regime `0 < P < N` for bounded large-`L` capacities (erratum companion to
`\label{thm:avgrad-listdec-cap-large-bdd}`): when `0 < P < N`, `plotkin_boundedCapacity_eq_zero`
forces both `boundedCapacity P N L = 0` and `boundedAvgRadCapacity P N L = 0` for every `L ≥ 2`,
so `largeLBoundedAvgRadCapacity P N = 0` and `largeLBoundedCapacity P N = 0`. -/
theorem largeLBoundedAvgRadCapacity_eq_zero_of_lt {P N : ℝ} (hP : 0 < P) (hPN : P < N) :
    largeLBoundedAvgRadCapacity P N = 0 ∧ largeLBoundedCapacity P N = 0 := by
  have hzero : ∀ L : ℕ, 2 ≤ L → boundedCapacity P N L = 0 ∧ boundedAvgRadCapacity P N L = 0 :=
    fun L hL ↦ by
      have h1 : ((L : ℝ) - 1) / (L : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.2 (by omega))]; linarith
      exact plotkin_boundedCapacity_eq_zero hL hP (lt_trans hP hPN) (by nlinarith)
  rw [largeLBoundedAvgRadCapacity_def, largeLBoundedCapacity_def]
  exact ⟨(tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦
      (hzero L hL).2.symm)).limsup_eq,
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun L hL ↦
      (hzero L hL).1.symm)).limsup_eq⟩

/-! ### 2. Unbounded Large-`L` List-Decoding Capacity (`\label{thm:listdec-cap-large-unbdd}`) -/

/-- Unbounded large-`L` achievability (`\label{thm:listdec-cap-large-unbdd}` item 1): for `0 < N`
and `0 < ε ≤ 1 / 2`, there exists `L ≥ 2` with `L ≤ (4 / ε) * log (4 / ε) + 2` achieving rate
`(1 / 2) * log (1 / (2πe N)) - ε` under both average-radius and regular list-decoding. -/
theorem listdec_cap_large_unbdd_achievable {N ε : ℝ} (hN : 0 < N) (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ (4 / ε) * Real.log (4 / ε) + 2 ∧
      (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) - ε : ℝ) : EReal) ≤
        unboundedAvgRadCapacity N L ∧
      (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) - ε : ℝ) : EReal) ≤
        unboundedCapacity N L := by
  set ε' : ℝ := (2 / 5 : ℝ) * ε
  set L : ℕ := Nat.ceil ((1 / ε') * Real.log (1 / ε')) + 1
  obtain ⟨hL2, hL_le, _, _⟩ := exists_large_L_ceil hε0 hε_half (by norm_num : (5 / 2 : ℝ) ≤ 4)
  have hgap := unboundedPPPLowerBound_large_L_gap hN (by positivity : 0 < ε')
    (by dsimp [ε']; linarith) (L := L) le_rfl
  rw [show (5 / 2 : ℝ) * ε' = ε by dsimp [ε']; ring] at hgap
  have hppp := lb_unbounded_avgRad_periodic hN hL2
  exact ⟨L, hL2, hL_le, (EReal.coe_le_coe_iff.2 hgap).trans hppp.1,
    (EReal.coe_le_coe_iff.2 hgap).trans hppp.2⟩

/-- Unbounded exponential list-size converse (`\label{thm:listdec-cap-large-unbdd}` item 2): for
`0 < N` and `0 < ε`, eventually for all `n`, any `(N, L - 1)`-multiple packing `C ⊆ ℝⁿ` with
`1 ≤ L` and `unboundedRate n C ≥ (1 / 2) * log (1 / (2πe N)) + ε` must satisfy
`exp (n * (ε / 2)) ≤ L`. -/
theorem listdec_cap_large_unbdd_converse {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ), 1 ≤ L → ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsUnboundedMultiplePacking n N L C →
      (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) + ε : ℝ) : EReal) ≤
        unboundedRate n C →
        Real.exp ((n : ℝ) * (ε / 2)) ≤ (L : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos; have he : 0 < Real.exp 1 := Real.exp_pos 1
  set R_vol : ℝ := (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * N)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_closedBall_volume hN).eventually
      (Ioi_mem_nhds (by linarith : R_vol - ε / 2 < R_vol))] with n hn hvol
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro L hL1 C hC hrate
  set rN : ℝ := Real.sqrt ((n : ℝ) * N)
  have hrN_pos : 0 < rN := Real.sqrt_pos.2 (mul_pos hn_pos hN)
  set V_N : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) rN)).toReal
  have hVN_pos : 0 < V_N := by
    dsimp [V_N]; rw [volume_real_closedBall_eq n hrN_pos.le 0]
    exact mul_pos (pow_pos hrN_pos n) (Metric.unitBallVolume_pos n)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL1
  have hrate_le : unboundedRate n C ≤
      (((n : ℝ)⁻¹ * Real.log (L : ℝ) - (n : ℝ)⁻¹ * Real.log V_N : ℝ) : EReal) := by
    rw [unboundedRate_def, unboundedRateWith_def]
    refine limsup_ereal_le_of_tendsto
      (f := fun K : ℝ ↦ (n : ℝ)⁻¹ * Real.log (L : ℝ) - (n : ℝ)⁻¹ * Real.log V_N +
        Real.log ((K + rN) / K))
      (by simpa using tendsto_const_nhds.add (tendsto_log_add_div_zero rN)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    rw [smul_closedBall_zero_one_ll hK]
    have hCK_fin : (C ∩ closedBall 0 K).Finite := hC.finite_inter_closedBall hn hN hK.le
    rcases (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.encard_empty, ENat.toENNReal_zero, ENNReal.zero_div, ENNReal.log_zero,
        EReal.coe_mul_bot_of_pos (inv_pos.2 hn_pos)]
      exact bot_le
    · have hvol_ineq := unbounded_ball_ncard_mul_volume_le hn hL1 hN hK hC
      have hCK_pos : 0 < (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).ncard :=
        (Set.ncard_pos hCK_fin).2 hne
      have hvol_K_pos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal := by
        rw [volume_real_closedBall_eq n hK.le 0]
        exact mul_pos (pow_pos hK n) (Metric.unitBallVolume_pos n)
      have hcard_enn : ENat.toENNReal (C ∩ closedBall 0 K).encard =
          ENNReal.ofReal ((C ∩ closedBall 0 K).ncard : ℝ) := by
        rw [hCK_fin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hCK_fin]
        simp [ENNReal.ofReal_natCast]
      rw [hcard_enn,
        ← ENNReal.ofReal_toReal (measure_closedBall_lt_top
          (x := (0 : EuclideanSpace ℝ (Fin n))) (r := K)).ne,
        ← ENNReal.ofReal_div_of_pos hvol_K_pos,
        ENNReal.log_ofReal_of_pos (div_pos (Nat.cast_pos.2 hCK_pos) hvol_K_pos),
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hdensity_le : ((C ∩ closedBall 0 K).ncard : ℝ) /
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal ≤
          (L : ℝ) * ((K + rN) / K) ^ n / V_N := by
        have hratio : (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + rN))).toReal /
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal =
            ((K + rN) / K) ^ n := by
          rw [volume_real_closedBall_eq n (by linarith) 0, volume_real_closedBall_eq n hK.le 0,
            div_pow]; field_simp [(Metric.unitBallVolume_pos n).ne', hK.ne']
        have hL_ge : (L - 1 : ℝ) *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + rN))).toReal ≤
            (L : ℝ) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + rN))).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
        rw [div_le_div_iff₀ hvol_K_pos hVN_pos, ← hratio]
        have h3 : (L : ℝ) *
            ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + rN))).toReal /
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal) *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal =
            (L : ℝ) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + rN))).toReal := by
          field_simp [hvol_K_pos.ne']
        linarith
      have hlog_le := Real.log_le_log (div_pos (Nat.cast_pos.2 hCK_pos) hvol_K_pos) hdensity_le
      rw [Real.log_div (by positivity) hVN_pos.ne',
        Real.log_mul hLpos.ne' (pow_ne_zero n (div_pos (by linarith) hK).ne'),
        Real.log_pow] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hn_pos.le)
      have halg : (n : ℝ)⁻¹ *
            (Real.log (L : ℝ) + (n : ℝ) * Real.log ((K + rN) / K) - Real.log V_N) =
          (n : ℝ)⁻¹ * Real.log (L : ℝ) - (n : ℝ)⁻¹ * Real.log V_N + Real.log ((K + rN) / K) := by
        field_simp [hn_pos.ne']; ring
      linarith
  have hle := EReal.coe_le_coe_iff.1 (hrate.trans hrate_le)
  have hR_neg : (1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) = -R_vol := by
    dsimp [R_vol]; rw [one_div (2 * Real.pi * Real.exp 1 * N), Real.log_inv]; ring
  have hlogL : (n : ℝ) * (ε / 2) ≤ Real.log (L : ℝ) := by
    have h1 : ε / 2 ≤ (n : ℝ)⁻¹ * Real.log (L : ℝ) := by
      change R_vol - ε / 2 < (n : ℝ)⁻¹ * Real.log V_N at hvol; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
  simpa only [Real.exp_log hLpos] using Real.exp_le_exp.2 hlogL

/-- Convergence of unbounded average-radius capacity to `(1 / 2) * log (1 / (2πe N))` as `L → ∞`
(`\label{thm:avgrad-listdec-cap-large-unbdd}`). -/
theorem tendsto_unboundedAvgRadCapacity_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ unboundedAvgRadCapacity N L) atTop
      (nhds (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal)) :=
  tendsto_ereal_of_bounds (tendsto_unboundedPPPLowerBound_atTop hN)
    (tendsto_eb_unbounded_bound_atTop hN)
    ((eventually_ge_atTop 2).mono fun _ hL ↦ (lb_unbounded_avgRad_periodic hN hL).1)
    ((eventually_ge_atTop 2).mono fun _ hL ↦ elias_bassalygo_unbounded_avgRad hL hN)

/-- Convergence of unbounded list-decoding capacity to `(1 / 2) * log (1 / (2πe N))` as `L → ∞`
(`\label{thm:listdec-cap-large-unbdd}`). -/
theorem tendsto_unboundedCapacity_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ unboundedCapacity N L) atTop
      (nhds (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal)) :=
  tendsto_ereal_of_bounds (tendsto_unboundedPPPLowerBound_atTop hN)
    (tendsto_eb_unbounded_bound_atTop hN)
    ((eventually_ge_atTop 2).mono fun _ hL ↦ (lb_unbounded_avgRad_periodic hN hL).2)
    ((eventually_ge_atTop 2).mono fun _ hL ↦ elias_bassalygo_unbounded hL hN)

/-- Large-`L` unbounded list-decoding capacity (`\label{thm:listdec-cap-large-unbdd}`): for
`0 < N`, `largeLUnboundedCapacity N = (1 / 2) * log (1 / (2πe N))`. -/
theorem largeLUnboundedCapacity_eq {N : ℝ} (hN : 0 < N) :
    largeLUnboundedCapacity N =
      (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) := by
  rw [largeLUnboundedCapacity_def]
  exact (tendsto_unboundedCapacity_atTop hN).limsup_eq

/-- Large-`L` unbounded average-radius list-decoding capacity
(`\label{thm:avgrad-listdec-cap-large-unbdd}`): for `0 < N`,
`largeLUnboundedAvgRadCapacity N = (1 / 2) * log (1 / (2πe N))`. -/
theorem largeLUnboundedAvgRadCapacity_eq {N : ℝ} (hN : 0 < N) :
    largeLUnboundedAvgRadCapacity N =
      (((1 / 2) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) := by
  rw [largeLUnboundedAvgRadCapacity_def]
  exact (tendsto_unboundedAvgRadCapacity_atTop hN).limsup_eq

end

end Papers.arxiv_2211_04406
