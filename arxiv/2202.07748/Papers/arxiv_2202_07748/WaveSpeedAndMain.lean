module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.WaveSpeedContinuity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness of Travelling Waves, Remarks, and Non-Existence

Formalization of Sections 2.1--2.2 and 3.5 of Mitra, Hughes, Sonner,
Eberl, and Dockery (`arXiv:2202.07748`):

1. **Main Theorem 2.1**: small-$v$ zero crossing (`exists_small_v_zero_at`),
   existence and uniqueness of the travelling-wave speed `v > 0` (`theo_main`), and uniqueness of
   the travelling-wave profile `(M, S)` (`theo_main_tw_unique`).
2. **Physical remarks**: uniform bound `M ≤ 1 - ε < 1` avoiding the `m = 1` singularity
   (`isReducedTW_uniform_bound_lt_one`, `ms.tex:602-608`), vanishing front flux and particle speed
   limit `-(D(M)/M) M' → v` (`eq_particle_speed`, `ms.tex:1045-1053`), sharp-front Hölder
   asymptotics `M(ξ) / (-ξ)^(1/a) → (a v / L₀)^(1/a)` (`sharp_front_asymptotics`,
   `ms.tex:1056-1062`), and Monod formula for `s_{-∞}` (`sMinusInf_monod_eq`, `ms.tex:367-375`).
3. **Proposition 3.6**: non-existence when `𝒢(s_bar) < 0` or `λ ≥ 1`
   (`pros_nonExistence`, `ms.tex:1067-1075`).
4. **Non-vacuity**: explicit Monod + biofilm diffusion model satisfying all hypotheses of
   `theo_main` (`theo_main_monod_witness`).

## Main declarations

* `Papers.arxiv_2202_07748.exists_small_v_zero_at`
* `Papers.arxiv_2202_07748.theo_main`
* `Papers.arxiv_2202_07748.theo_main_tw_unique`
* `Papers.arxiv_2202_07748.isReducedTW_uniform_bound_lt_one`
* `Papers.arxiv_2202_07748.eq_particle_speed`
* `Papers.arxiv_2202_07748.sharp_front_asymptotics`
* `Papers.arxiv_2202_07748.sMinusInf_monod_eq`
* `Papers.arxiv_2202_07748.pros_nonExistence`
* `Papers.arxiv_2202_07748.theo_main_monod_witness`

## Source correspondence

- `ms.tex`:
  - Section 2.1 (`ms.tex:367-376`), Section 2.2 (, `ms.tex:443-449`),
    Section 3.1 remark (`ms.tex:602-608`), Section 3.5 (`ms.tex:1018-1075`).

## Formalization Notes

See `README.md#formalization-notes` for `ms.tex:1059`, where the sharp-front asymptotic omits
the exponent `1 / a` on the prefactor `a v / δ`: `sharp_front_asymptotics` proves the true limit
`(a * v / L₀) ^ (1 / a)`.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Small-$v$ Zero Arrival and Proof of Theorem 2.1 -/

section MainTheorem

/-- Small-wave-speed zero crossing: for every `s_hat ∈ [s_{-∞}, 1)`, there exists
`v_hat > 0` such that `limitMMap D f lam γ v s_hat = 0` for all `0 < v ≤ v_hat`. -/
theorem exists_small_v_zero_at {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    {s_hat : ℝ} (hs : s_hat ∈ Ico (sMinusInf f lam) 1) :
    ∃ v_hat > (0 : ℝ), ∀ v ∈ Ioc (0 : ℝ) v_hat, limitMMap D f lam γ v s_hat = 0 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsub_si : Icc s_hat 1 ⊆ Icc (sMinusInf f lam) 1 := Icc_subset_Icc_left hs.1
  have hsub_oc : Icc s_hat 1 ⊆ Ioc 0 1 := fun ρ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs.1.trans hρ.1), hρ.2⟩
  have h_ell_f_cont : ContinuousOn (fun ρ ↦ ell f lam γ ρ / f ρ) (Icc s_hat 1) :=
    ((hf.base.continuousOn_ell lam γ).mono hsub_oc).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  have h_inv_f_cont : ContinuousOn (fun ρ ↦ (f ρ)⁻¹) (Icc s_hat 1) :=
    (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self)).inv₀
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  let s_mid := (s_hat + 1) / 2
  have hs_mid_oo : s_mid ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hs.1.trans_lt (by dsimp [s_mid]; linarith [hs.2]), by dsimp [s_mid]; linarith [hs.2]⟩
  have hs_mid_cc : s_mid ∈ Icc s_hat 1 := ⟨by dsimp [s_mid]; linarith [hs.2], hs_mid_oo.2.le⟩
  let I_ell := ∫ ρ in s_hat..1, ell f lam γ ρ / f ρ
  let L_inv := ∫ ρ in s_hat..1, (f ρ)⁻¹
  have hI_ell_pos : 0 < I_ell := by
    refine intervalIntegral.integral_pos hs.2 h_ell_f_cont (fun ρ hρ ↦ ?_) ⟨s_mid, hs_mid_cc, ?_⟩
    · have hf_pos := hf.base.pos ρ (hsub_oc (Ioc_subset_Icc_self hρ))
      have hell_nn : 0 ≤ ell f lam γ ρ := by
        rcases eq_or_lt_of_le hρ.2 with rfl | hlt
        · rw [ell_one]
        · exact (hf.ell_pos_on_Ioo hγ ρ ⟨hs.1.trans_lt hρ.1, hlt⟩).le
      exact div_nonneg hell_nn hf_pos.le
    · exact div_pos (hf.ell_pos_on_Ioo hγ s_mid hs_mid_oo)
        (hf.base.pos s_mid (hsub_oc hs_mid_cc))
  have hL_inv_pos : 0 < L_inv := intervalIntegral.integral_pos hs.2 h_inv_f_cont
    (fun ρ hρ ↦ (inv_pos.mpr (hf.base.pos ρ (hsub_oc (Ioc_subset_Icc_self hρ)))).le)
    ⟨s_mid, hs_mid_cc, inv_pos.mpr (hf.base.pos s_mid (hsub_oc hs_mid_cc))⟩
  let ε := I_ell / (2 * L_inv)
  have hε_pos : 0 < ε := div_pos hI_ell_pos (mul_pos two_pos hL_inv_pos)
  obtain ⟨δ, hδ_pos, hbd⟩ := limitMMap_v_tendsto_zero_uniform hD hf hreg ε hε_pos
  refine ⟨δ / 2, half_pos hδ_pos, fun v hv ↦ ?_⟩
  have hv_oo : v ∈ Ioo 0 δ := ⟨hv.1, hv.2.trans_lt (half_lt_self hδ_pos)⟩
  by_contra hne
  have hpos := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
  have hI := limitMMap_integral_eq hD hf hreg hv.1 ⟨hs.1, hs.2.le⟩ hpos
  have hΦ_pos : 0 < phiFunc D (limitMMap D f lam γ v s_hat) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hpos
  have hi_m := limitMMap_intervalIntegrable_Icc hD hf hreg hv.1 ⟨hs.1, hs.2.le⟩
  have hi_rhs : IntervalIntegrable (fun ρ ↦ ε * (f ρ)⁻¹ - ell f lam γ ρ / f ρ) volume s_hat 1 :=
    (((uIcc_of_le hs.2.le ▸ h_inv_f_cont).intervalIntegrable.const_mul ε).sub
      (uIcc_of_le hs.2.le ▸ h_ell_f_cont).intervalIntegrable)
  have hint_le : ∫ ρ in s_hat..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ ≤
      ∫ ρ in s_hat..1, (ε * (f ρ)⁻¹ - ell f lam γ ρ / f ρ) :=
    intervalIntegral.integral_mono_on hs.2.le hi_m hi_rhs fun ρ hρ ↦ by
      have hf_pos := hf.base.pos ρ (hsub_oc hρ)
      have hm_lt := hbd v hv_oo ρ (hsub_si hρ)
      calc (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ
          = limitMMap D f lam γ v ρ * (f ρ)⁻¹ - ell f lam γ ρ / f ρ := by ring
        _ ≤ ε * (f ρ)⁻¹ - ell f lam γ ρ / f ρ := by gcongr
  have hrhs_eq : ∫ ρ in s_hat..1, (ε * (f ρ)⁻¹ - ell f lam γ ρ / f ρ) = -I_ell / 2 := by
    rw [intervalIntegral.integral_sub
      ((uIcc_of_le hs.2.le ▸ h_inv_f_cont).intervalIntegrable.const_mul ε)
      (uIcc_of_le hs.2.le ▸ h_ell_f_cont).intervalIntegrable,
      intervalIntegral.integral_const_mul]
    change ε * L_inv - I_ell = -I_ell / 2
    dsimp only [ε]
    field_simp [hL_inv_pos.ne']
    ring
  have hint_neg : ∫ ρ in s_hat..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ < 0 := by
    linarith [hint_le, hrhs_eq, hI_ell_pos]
  have hmul_neg : (v ^ 2 / γ) *
      ∫ ρ in s_hat..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ < 0 :=
    mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos hv.1) hγ) hint_neg
  linarith [hI, hΦ_pos, hmul_neg]

private lemma limitMMap_sMinusInf_integral_zero_of_exitS {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hex : orbitExitS D f lam γ v = sMinusInf f lam)
    (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    ∫ ρ in sMinusInf f lam..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ = 0 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let s_inf := sMinusInf f lam
  let g : ℝ → ℝ := fun ρ ↦ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ
  have hs_lt1 : s_inf < 1 := hf.sMinusInf_mem_Ioo_one.2
  have hg_int := limitMMap_intervalIntegrable_Icc hD hf hreg hv ⟨le_rfl, hs_lt1.le⟩
  have hnhds_le : 𝓝[>] s_inf ≤ 𝓝[Icc s_inf 1] s_inf := nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi s_inf) (Iio_mem_nhds hs_lt1))
      fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)
  have hlim_L : Tendsto (fun r ↦ phiFunc D (limitMMap D f lam γ v r)) (𝓝[>] s_inf) (𝓝 0) := by
    have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
    rw [phiFunc_zero] at hΦ0
    have hM_lim := (limitMMap_continuousOn hD hf hreg hv s_inf ⟨le_rfl, hs_lt1.le⟩).tendsto
    rw [h0] at hM_lim
    exact hΦ0.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hM_lim.mono_left hnhds_le, Eventually.of_forall fun _ ↦ limitMMap_mem_Ico⟩)
  have hlim_R : Tendsto (fun r ↦ (v ^ 2 / γ) * ∫ ρ in r..1, g ρ)
      (𝓝[>] s_inf) (𝓝 ((v ^ 2 / γ) * ∫ ρ in s_inf..1, g ρ)) := by
    have hprim : ContinuousOn (fun r ↦ ∫ ρ in s_inf..r, g ρ) (Icc s_inf 1) :=
      uIcc_of_le hs_lt1.le ▸ intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    have hprim_lim : Tendsto (fun r ↦ ∫ ρ in s_inf..r, g ρ) (𝓝[>] s_inf) (𝓝 0) := by
      have h1 := (hprim s_inf ⟨le_rfl, hs_lt1.le⟩).tendsto.mono_left hnhds_le
      rwa [intervalIntegral.integral_same] at h1
    have h_diff_lim : Tendsto (fun r ↦ (v ^ 2 / γ) * ((∫ ρ in s_inf..1, g ρ) -
        ∫ ρ in s_inf..r, g ρ)) (𝓝[>] s_inf) (𝓝 ((v ^ 2 / γ) * ∫ ρ in s_inf..1, g ρ)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.mul ((tendsto_const_nhds (x := ∫ ρ in s_inf..1, g ρ)).sub hprim_lim)
    refine h_diff_lim.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Ioi s_inf) (Iio_mem_nhds hs_lt1)] with r hr
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := s_inf) (b := r) (c := 1)
      (hg_int.mono_set (by rw [uIcc_of_le hr.1.le, uIcc_of_le hs_lt1.le]
                           exact Icc_subset_Icc_right hr.2.le))
      (hg_int.mono_set (by rw [uIcc_of_le hr.2.le, uIcc_of_le hs_lt1.le]
                           exact Icc_subset_Icc_left hr.1.le))
    rw [eq_sub_of_add_eq' hadj]
  have hev_eq : (fun r ↦ phiFunc D (limitMMap D f lam γ v r)) =ᶠ[𝓝[>] s_inf]
      fun r ↦ (v ^ 2 / γ) * ∫ ρ in r..1, g ρ := by
    filter_upwards [inter_mem_nhdsWithin (Ioi s_inf) (Iio_mem_nhds hs_lt1)] with r hr
    exact limitMMap_integral_eq hD hf hreg hv ⟨hr.1.le, hr.2.le⟩
      (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv (hex ▸ hr))
  have h_zero := tendsto_nhds_unique (hlim_L.congr' hev_eq) hlim_R
  exact (mul_eq_zero.mp h_zero.symm).resolve_left (div_pos (sq_pos_of_pos hv) hγ).ne'

private lemma exists_v_exitS_sMinusInf {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hG_pos : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s) :
    ∃ v > (0 : ℝ), orbitExitS D f lam γ v = sMinusInf f lam ∧
      limitMMap D f lam γ v (sMinusInf f lam) = 0 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let s_inf := sMinusInf f lam
  have hs_lt1 : s_inf < 1 := hf.sMinusInf_mem_Ioo_one.2
  obtain ⟨v_lo, hv_lo_pos, hv_lo⟩ := exists_small_v_zero_at hD hf hreg ⟨le_rfl, hs_lt1⟩
  obtain ⟨v_hi, hv_hi_gt1, hv_hi_gt_lo⟩ :=
    (((limitMMap_v_tendsto_one hD hf hreg hG_pos s_inf ⟨le_rfl, hs_lt1⟩).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and (eventually_gt_atTop v_lo)).exists
  have hv_hi_pos : 0 < v_hi := hv_lo_pos.trans hv_hi_gt_lo
  let V : Set ℝ := {v ∈ Ioo 0 (v_hi + 1) | limitMMap D f lam γ v s_inf = 0}
  have hv_lo_V : v_lo ∈ V :=
    ⟨⟨hv_lo_pos, by linarith⟩, hv_lo v_lo ⟨hv_lo_pos, le_rfl⟩⟩
  have hV_bdd : BddAbove V := ⟨v_hi + 1, fun _ h ↦ h.1.2.le⟩
  let v_star := sSup V
  have hv_star_ge : v_lo ≤ v_star := le_csSup hV_bdd hv_lo_V
  have hv_star_pos : 0 < v_star := hv_lo_pos.trans_le hv_star_ge
  have hv_le_hi : ∀ v ∈ V, v < v_hi := fun v hv ↦ by
    by_contra hge; push Not at hge
    have hm := limitMMap_v_mono hD hf hreg hv_hi_pos hge ⟨le_rfl, hs_lt1.le⟩
    rw [hv.2] at hm
    linarith [hv_hi_gt1]
  have hv_star_le_hi : v_star ≤ v_hi := csSup_le ⟨v_lo, hv_lo_V⟩ fun v hv ↦ (hv_le_hi v hv).le
  have hM_star_zero : limitMMap D f lam γ v_star s_inf = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
    have hcont := (limitMMap_v_continuousOn hD hf hreg
      ⟨le_rfl, hs_lt1.le⟩).continuousAt (Ioi_mem_nhds hv_star_pos)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hpos))
    obtain ⟨v, hv_V, hv_gt⟩ := (lt_csSup_iff hV_bdd ⟨v_lo, hv_lo_V⟩).mp
      (sub_lt_self v_star (half_pos hδ_pos))
    have h_v_pos : 0 < limitMMap D f lam γ v s_inf := by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_csSup hV_bdd hv_V))]
      linarith [hv_gt]
    exact h_v_pos.ne' hv_V.2
  refine ⟨v_star, hv_star_pos, ?_, hM_star_zero⟩
  by_contra hex_ne
  have hexit := orbitExitS_mem_Ico hD hf hreg hv_star_pos
  have hs₀_gt : s_inf < orbitExitS D f lam γ v_star := lt_of_le_of_ne hexit.1 (Ne.symm hex_ne)
  let s₀ := orbitExitS D f lam γ v_star
  have hs₀_lt1 : s₀ < 1 := hexit.2
  have hm_s₀_zero : limitMMap D f lam γ v_star s₀ = 0 :=
    limitMMap_orbitExitS_eq_zero_of_lt hD hf hreg hv_star_pos hs₀_gt
  let r_lo := (s_inf + s₀) / 2
  have hr_gt : s_inf < r_lo := by dsimp [r_lo]; linarith
  have hr_lt : r_lo < s₀ := by dsimp [r_lo]; linarith
  have hsub_oc : Icc r_lo s₀ ⊆ Ioc 0 1 := fun ρ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans (hr_gt.trans_le hρ.1), hρ.2.trans hs₀_lt1.le⟩
  obtain ⟨s_c, hs_c_mem, hs_c_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨r_lo, left_mem_Icc.mpr hr_lt.le⟩ ((hf.base.continuousOn_ell lam γ).mono hsub_oc)
  let c_ell := ell f lam γ s_c
  have hc_ell_pos : 0 < c_ell := hf.ell_pos_on_Ioo hγ s_c
    ⟨hr_gt.trans_le hs_c_mem.1, hs_c_mem.2.trans_lt hs₀_lt1⟩
  have h_ell_ge : ∀ ρ ∈ Icc r_lo s₀, c_ell ≤ ell f lam γ ρ := fun ρ hρ ↦ hs_c_min hρ
  let K_lo := (v_star ^ 2 / (γ * f 1)) * (c_ell / 2) * (s₀ - r_lo)
  have hf1_pos : 0 < f 1 := hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩
  have hK_lo_pos : 0 < K_lo := mul_pos (mul_pos (div_pos (sq_pos_of_pos hv_star_pos)
    (mul_pos hγ hf1_pos)) (half_pos hc_ell_pos)) (sub_pos.mpr hr_lt)
  have hv_lim_s₀ : Tendsto (fun v ↦ limitMMap D f lam γ v s₀) (𝓝[>] v_star) (𝓝 0) :=
    hm_s₀_zero ▸ limitMMap_v_tendsto_nhdsGT hD hf hreg hv_star_pos ⟨hs₀_gt.le, hs₀_lt1.le⟩
  have hv_lim_Φ : Tendsto (fun v ↦ phiFunc D (limitMMap D f lam γ v s₀)) (𝓝[>] v_star) (𝓝 0) := by
    have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
    rw [phiFunc_zero] at hΦ0
    exact hΦ0.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hv_lim_s₀, Eventually.of_forall fun _ ↦ limitMMap_mem_Ico⟩)
  have hv_hi_mem : ∀ᶠ v in 𝓝[>] v_star, v < v_hi + 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hv_star_le_hi]))
  obtain ⟨v, ⟨⟨hv_lt_c, hv_lt_K⟩, hv_lt_hi⟩, hv_gt_star⟩ :=
    ((hv_lim_s₀.eventually (Iio_mem_nhds (half_pos hc_ell_pos))).and
      (hv_lim_Φ.eventually (Iio_mem_nhds hK_lo_pos)) |>.and hv_hi_mem |>.and
      self_mem_nhdsWithin).exists
  have hv_pos : 0 < v := hv_star_pos.trans hv_gt_star
  have hv_not_V : v ∉ V := fun hv_in ↦ (le_csSup hV_bdd hv_in).not_gt hv_gt_star
  have hm_v_si_pos : 0 < limitMMap D f lam γ v s_inf := by
    refine lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm fun h0 ↦ hv_not_V ⟨⟨hv_pos, hv_lt_hi⟩, h0⟩)
  have hm_v_pos_all : ∀ ρ ∈ Ico s_inf 1, 0 < limitMMap D f lam γ v ρ := fun ρ hρ ↦ by
    rcases eq_or_lt_of_le hρ.1 with rfl | hgt
    · exact hm_v_si_pos
    · exact limitMMap_pos_upward hD hf hreg hv_pos le_rfl hρ.1 hρ.2 hm_v_si_pos
  have hsub_si : Icc r_lo s₀ ⊆ Icc s_inf 1 := fun ρ hρ ↦
    ⟨hr_gt.le.trans hρ.1, hρ.2.trans hs₀_lt1.le⟩
  have hM_cont : ContinuousOn (limitMMap D f lam γ v) (Icc r_lo s₀) :=
    (limitMMap_continuousOn hD hf hreg hv_pos).mono hsub_si
  have hΦ_cont : ContinuousOn (fun ρ ↦ phiFunc D (limitMMap D f lam γ v ρ)) (Icc r_lo s₀) :=
    hD.continuousOn_phiFunc.comp hM_cont fun _ _ ↦ limitMMap_mem_Ico
  have hM_lt_c : ∀ ρ ∈ Icc r_lo s₀, limitMMap D f lam γ v ρ < c_ell := by
    by_contra hnot; push Not at hnot
    let Z : Set ℝ := {ρ ∈ Icc r_lo s₀ | c_ell ≤ limitMMap D f lam γ v ρ}
    have hZ_cl : IsClosed Z := by
      convert hM_cont.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := c_ell)) using 1
      ext ρ; simp [Z]
    let ρ₁ := sSup Z
    have hρ₁_Z : ρ₁ ∈ Z := hZ_cl.csSup_mem hnot ⟨s₀, fun _ h ↦ h.1.2⟩
    have hρ₁_lt : ρ₁ < s₀ := lt_of_le_of_ne hρ₁_Z.1.2 fun h ↦ by
      have hle := h ▸ hρ₁_Z.2; linarith
    have h_lt_right : ∀ t ∈ Ioc ρ₁ s₀, limitMMap D f lam γ v t < c_ell := fun t ht ↦ by
      by_contra hge; push Not at hge
      exact (le_csSup (⟨s₀, fun _ q ↦ q.1.2⟩ : BddAbove Z)
        ⟨⟨hρ₁_Z.1.1.trans ht.1.le, ht.2⟩, hge⟩).not_gt ht.1
    have hΦ_strict :
        StrictMonoOn (fun t ↦ phiFunc D (limitMMap D f lam γ v t)) (Icc ρ₁ s₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ρ₁ s₀)
        (hΦ_cont.mono (Icc_subset_Icc_left hρ₁_Z.1.1)) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_oo : t ∈ Ioo s_inf 1 :=
        ⟨hr_gt.trans (hρ₁_Z.1.1.trans_lt ht.1), ht.2.trans hs₀_lt1⟩
      have ht_pos := hm_v_pos_all t ⟨ht_oo.1.le, ht_oo.2⟩
      rw [(limitMMap_phi_hasDerivAt hD hf hreg hv_pos ht_oo ht_pos).deriv]
      have ht_cc : t ∈ Icc r_lo s₀ := ⟨hρ₁_Z.1.1.trans ht.1.le, ht.2.le⟩
      have hf_pos := hf.base.pos t (hsub_oc ht_cc)
      exact mul_pos (div_pos (sq_pos_of_pos hv_pos) (mul_pos hγ hf_pos))
        (sub_pos.mpr ((h_lt_right t ⟨ht.1, ht.2.le⟩).trans_le (h_ell_ge t ht_cc)))
    have hΦ_lt := hΦ_strict ⟨le_rfl, hρ₁_lt.le⟩ ⟨hρ₁_lt.le, le_rfl⟩ hρ₁_lt
    have hm_lt := (hD.strictMonoOn_phiFunc.lt_iff_lt limitMMap_mem_Ico limitMMap_mem_Ico).mp hΦ_lt
    linarith [hρ₁_Z.2]
  have hΦ_mono : MonotoneOn (fun t ↦ phiFunc D (limitMMap D f lam γ v t)) (Icc r_lo s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r_lo s₀) hΦ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo s_inf 1 := ⟨hr_gt.trans ht.1, ht.2.trans hs₀_lt1⟩
        exact (limitMMap_phi_hasDerivAt hD hf hreg hv_pos ht_oo
          (hm_v_pos_all t ⟨ht_oo.1.le, ht_oo.2⟩)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo s_inf 1 := ⟨hr_gt.trans ht.1, ht.2.trans hs₀_lt1⟩
        rw [(limitMMap_phi_hasDerivAt hD hf hreg hv_pos ht_oo
          (hm_v_pos_all t ⟨ht_oo.1.le, ht_oo.2⟩)).deriv]
        have hf_pos := hf.base.pos t (hsub_oc (Ioo_subset_Icc_self ht))
        exact mul_nonneg (div_pos (sq_pos_of_pos hv_pos) (mul_pos hγ hf_pos)).le
          (sub_nonneg.mpr ((hM_lt_c t (Ioo_subset_Icc_self ht)).le.trans
            (h_ell_ge t (Ioo_subset_Icc_self ht))))
  have hM_le_half : ∀ t ∈ Icc r_lo s₀, limitMMap D f lam γ v t < c_ell / 2 := fun t ht ↦ by
    have hle := hΦ_mono ht ⟨hr_lt.le, le_rfl⟩ ht.2
    have hm_le := (hD.strictMonoOn_phiFunc.le_iff_le limitMMap_mem_Ico limitMMap_mem_Ico).mp hle
    exact hm_le.trans_lt hv_lt_c
  obtain ⟨c, hc_oo, hc_slope⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ phiFunc D (limitMMap D f lam γ v t))
    (fun t ↦ (v ^ 2 / (γ * f t)) * (ell f lam γ t - limitMMap D f lam γ v t)) hr_lt hΦ_cont
    fun t ht ↦ limitMMap_phi_hasDerivAt hD hf hreg hv_pos
      ⟨hr_gt.trans ht.1, ht.2.trans hs₀_lt1⟩
      (hm_v_pos_all t ⟨(hr_gt.trans ht.1).le, ht.2.trans hs₀_lt1⟩)
  have hc_cc : c ∈ Icc r_lo s₀ := Ioo_subset_Icc_self hc_oo
  have hfc_pos : 0 < f c := hf.base.pos c (hsub_oc hc_cc)
  have hfc_le : f c ≤ f 1 := hf.base.monotoneOn
    ⟨(hsub_oc hc_cc).1.le, (hsub_oc hc_cc).2⟩ ⟨zero_le_one, le_rfl⟩ (hsub_oc hc_cc).2
  have h_coef : v_star ^ 2 / (γ * f 1) ≤ v ^ 2 / (γ * f c) :=
    div_le_div₀ (sq_nonneg v) (sq_le_sq' (by linarith) hv_gt_star.le)
      (mul_pos hγ hfc_pos) (mul_le_mul_of_nonneg_left hfc_le hγ.le)
  have h_fac : c_ell / 2 ≤ ell f lam γ c - limitMMap D f lam γ v c := by
    linarith [h_ell_ge c hc_cc, hM_le_half c hc_cc]
  have h_der_ge : (v_star ^ 2 / (γ * f 1)) * (c_ell / 2) ≤
      (v ^ 2 / (γ * f c)) * (ell f lam γ c - limitMMap D f lam γ v c) :=
    mul_le_mul h_coef h_fac (half_pos hc_ell_pos).le
      (div_nonneg (sq_nonneg v) (mul_pos hγ hfc_pos).le)
  rw [hc_slope, le_div_iff₀ (sub_pos.mpr hr_lt)] at h_der_ge
  have hΦ_r_nn : 0 ≤ phiFunc D (limitMMap D f lam γ v r_lo) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩
      limitMMap_mem_Ico limitMMap_mem_Ico.1
  dsimp only [K_lo] at hv_lt_K
  linarith [h_der_ge, hv_lt_K, hΦ_r_nn]

private lemma exitS_eq_of_lt_false {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₁ : 0 < v₁) (hv₂ : v₁ < v₂)
    (hex₁ : orbitExitS D f lam γ v₁ = sMinusInf f lam)
    (h0₁ : limitMMap D f lam γ v₁ (sMinusInf f lam) = 0)
    (hex₂ : orbitExitS D f lam γ v₂ = sMinusInf f lam)
    (h0₂ : limitMMap D f lam γ v₂ (sMinusInf f lam) = 0) : False := by
  have hI₁ := limitMMap_sMinusInf_integral_zero_of_exitS hD hf hreg hv₁ hex₁ h0₁
  have hv₂_pos : 0 < v₂ := hv₁.trans hv₂
  have hI₂ := limitMMap_sMinusInf_integral_zero_of_exitS hD hf hreg hv₂_pos hex₂ h0₂
  let s_inf := sMinusInf f lam
  have hs_lt1 : s_inf < 1 := hf.sMinusInf_mem_Ioo_one.2
  have hi₁ := limitMMap_intervalIntegrable_Icc hD hf hreg hv₁ ⟨le_rfl, hs_lt1.le⟩
  have hi₂ := limitMMap_intervalIntegrable_Icc hD hf hreg hv₂_pos ⟨le_rfl, hs_lt1.le⟩
  have hsub_zero : ∫ ρ in s_inf..1,
      ((limitMMap D f lam γ v₂ ρ - ell f lam γ ρ) / f ρ -
        (limitMMap D f lam γ v₁ ρ - ell f lam γ ρ) / f ρ) = 0 := by
    rw [intervalIntegral.integral_sub hi₂ hi₁, hI₂, hI₁, sub_zero]
  have hsub_oc : Icc s_inf 1 ⊆ Ioc 0 1 := fun ρ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ.1, hρ.2⟩
  have hdiff_cont : ContinuousOn
      (fun ρ ↦ (limitMMap D f lam γ v₂ ρ - limitMMap D f lam γ v₁ ρ) / f ρ)
      (Icc s_inf 1) :=
    (((limitMMap_continuousOn hD hf hreg hv₂_pos).sub
      (limitMMap_continuousOn hD hf hreg hv₁))).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  let s_mid := (s_inf + 1) / 2
  have hs_mid_oo : s_mid ∈ Ioo s_inf 1 :=
    ⟨by dsimp [s_mid]; linarith [hs_lt1], by dsimp [s_mid]; linarith [hs_lt1]⟩
  have hm₂_mid_pos : 0 < limitMMap D f lam γ v₂ s_mid :=
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv₂_pos (hex₂ ▸ hs_mid_oo)
  have hm_lt_mid := limitMMap_v_strictMono_of_pos hD hf hreg hv₁ hv₂
    (Ioo_subset_Icc_self hs_mid_oo) hm₂_mid_pos
  have hpos_int : 0 < ∫ ρ in s_inf..1,
      (limitMMap D f lam γ v₂ ρ - limitMMap D f lam γ v₁ ρ) / f ρ :=
    intervalIntegral.integral_pos hs_lt1 hdiff_cont
      (fun ρ hρ ↦ div_nonneg (sub_nonneg.mpr (limitMMap_v_mono hD hf hreg hv₁ hv₂.le
        (Ioc_subset_Icc_self hρ))) (hf.base.pos ρ (hsub_oc (Ioc_subset_Icc_self hρ))).le)
      ⟨s_mid, Ioo_subset_Icc_self hs_mid_oo, div_pos (sub_pos.mpr hm_lt_mid)
        (hf.base.pos s_mid (hsub_oc (Ioo_subset_Icc_self hs_mid_oo)))⟩
  have heq_int : ∫ ρ in s_inf..1,
      (limitMMap D f lam γ v₂ ρ - limitMMap D f lam γ v₁ ρ) / f ρ = 0 :=
    (intervalIntegral.integral_congr fun ρ _ ↦ by ring).trans hsub_zero
  linarith

/-- Existence and uniqueness of the travelling wave: under `(P1)`--`(P2)`, the
parameter condition `(2.13)`, and `𝒢(s) > 0` on `(s_{-∞}, 1)`, there exists a unique wave speed
`v > 0` admitting a reduced travelling-wave solution `(M, S)` of `(2.11)`--`(2.12)` with
`D(M) M' ∈ C(ℝ)` and `S ∈ C^1(ℝ)`. -/
theorem theo_main {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hG_pos : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s) :
    ∃! v : ℝ, 0 < v ∧ ∃ M S : ℝ → ℝ, IsReducedTW D f lam γ v (sMinusInf f lam) M S := by
  obtain ⟨v_star, hv_star_pos, hex, h0⟩ := exists_v_exitS_sMinusInf hD hf hreg hG_pos
  refine ⟨v_star, ⟨hv_star_pos, connectingM D f lam γ v_star, connectingS D f lam γ v_star,
    connectingOrbit_isReducedTW_of_exitS_eq hD hf hreg hv_star_pos hex h0⟩, ?_⟩
  rintro v ⟨hv_pos, M, S, hTW⟩
  obtain ⟨hex_v, h0_v, _, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exitS_eq_of_lt_false hD hf hreg hv_pos hlt hex_v h0_v hex h0
  · exact exitS_eq_of_lt_false hD hf hreg hv_star_pos hgt hex h0 hex_v h0_v

/-- Uniqueness of both wave speed `v` and wave profile `(M, S)`: any two
reduced travelling-wave solutions under the same parameters agree identically on `ℝ`. -/
theorem theo_main_tw_unique {D f : ℝ → ℝ} {a b κ lam γ v₁ v₂ : ℝ} {M₁ S₁ M₂ S₂ : ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hG_pos : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s)
    (hTW₁ : IsReducedTW D f lam γ v₁ (sMinusInf f lam) M₁ S₁)
    (hTW₂ : IsReducedTW D f lam γ v₂ (sMinusInf f lam) M₂ S₂) :
    v₁ = v₂ ∧ EqOn M₁ M₂ univ ∧ EqOn S₁ S₂ univ := by
  obtain ⟨v, _, hv_uniq⟩ := theo_main hD hf hreg hG_pos
  have hv₁_pos : 0 < v₁ := (Eq.mp (isReducedTW_def D f lam γ v₁ (sMinusInf f lam) M₁ S₁) hTW₁).1
  have hv₂_pos : 0 < v₂ := (Eq.mp (isReducedTW_def D f lam γ v₂ (sMinusInf f lam) M₂ S₂) hTW₂).1
  have hv₁ : v₁ = v := hv_uniq v₁ ⟨hv₁_pos, M₁, S₁, hTW₁⟩
  have hv₂ : v₂ = v := hv_uniq v₂ ⟨hv₂_pos, M₂, S₂, hTW₂⟩
  subst hv₁; subst hv₂
  obtain ⟨_, _, hM₁, hS₁⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW₁
  obtain ⟨_, _, hM₂, hS₂⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW₂
  exact ⟨rfl, fun _ _ ↦ (hM₁ trivial).trans (hM₂ trivial).symm,
    fun _ _ ↦ (hS₁ trivial).trans (hS₂ trivial).symm⟩

end MainTheorem

/-! ## 2. Physical Remarks and Proposition 3.6 -/

section RemarksAndNonExistence

/-- Uniform upper bound away from `m = 1`: every reduced travelling-wave solution stays bounded away
from the `m = 1` singularity, `M(ξ) ≤ 1 - ε` uniformly on `ℝ` for some `ε > 0`. -/
theorem isReducedTW_uniform_bound_lt_one {D f : ℝ → ℝ} {a b κ lam γ v : ℝ} {M S : ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hTW : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    ∃ ε > (0 : ℝ), ∀ ξ : ℝ, M ξ ≤ 1 - ε := by
  have hv : 0 < v := (Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hTW).1
  obtain ⟨_, _, hM_eq, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨sMinusInf f lam, left_mem_Icc.mpr hf.sMinusInf_mem_Ioo_one.2.le⟩
    (limitMMap_continuousOn hD hf hreg hv)
  let m_max := limitMMap D f lam γ v s_max
  have hm_lt1 : m_max < 1 := limitMMap_mem_Ico.2
  refine ⟨1 - m_max, sub_pos.mpr hm_lt1, fun ξ ↦ ?_⟩
  rw [hM_eq trivial]
  rcases lt_or_ge ξ 0 with hξ | hξ
  · rw [connectingM_apply]
    have hS := (connectingS_mem_Ioo_and_zeta hD hf hreg hv
      (connectingXiBot_lt_zero hD hf hreg hv |> fun _ ↦ by
        obtain ⟨hex, h0, _, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
        rw [connectingXiBot_eq_bot hex h0]
        exact WithBot.bot_lt_coe ξ) hξ).1
    have hS_cc : connectingS D f lam γ v ξ ∈ Icc (sMinusInf f lam) 1 :=
      ⟨(orbitExitS_mem_Ico hD hf hreg hv).1.trans hS.1.le, hS.2.le⟩
    have hle : limitMMap D f lam γ v (connectingS D f lam γ v ξ) ≤ m_max := hs_max hS_cc
    linarith
  · rw [connectingM_of_nonneg hD hf hreg hv hξ]
    have hnn : 0 ≤ m_max := limitMMap_mem_Ico.1
    linarith

/-- Particle speed at the sharp front: for any reduced travelling-wave
solution `(M, S)` of `(2.11)`--`(2.12)` with wave speed `v > 0`, as `ξ ↗ 0`, the diffusive flux
`-D(M) M'` vanishes and the particle speed `-(D(M)/M) M'` converges to `v`. -/
theorem eq_particle_speed {D f : ℝ → ℝ} {a b κ lam γ v : ℝ} {M S : ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hTW : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    Tendsto (fun ξ ↦ -D (M ξ) * deriv M ξ) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun ξ ↦ -(D (M ξ) / M ξ) * deriv M ξ) (𝓝[<] 0) (𝓝 v) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨hv, hMS_mem, hM_cont, _, hS_c1, h_neg, _, _, _, h_right⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hTW
  obtain ⟨_, _, hM_eq, hS_eq⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
  have hM_lim : Tendsto M (𝓝[<] 0) (𝓝 0) :=
    ((h_right 0 le_rfl).1 ▸ (hM_cont.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
  have hS_lim : Tendsto S (𝓝[<] 0) (𝓝 1) :=
    ((h_right 0 le_rfl).2 ▸ (hS_c1.continuous.continuousAt (x := 0)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hS_lim_ioc : Tendsto S (𝓝[<] 0) (𝓝[Ioc 0 1] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨hS_lim, eventually_nhdsWithin_of_forall fun ξ (hξ : ξ < 0) ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans (h_neg ξ hξ).2.1.1, (h_neg ξ hξ).2.1.2.le⟩⟩
  have hell_lim : Tendsto (fun ξ ↦ ell f lam γ (S ξ)) (𝓝[<] 0) (𝓝 0) := by
    have h1 := (hf.base.continuousOn_ell lam γ 1 ⟨zero_lt_one, le_rfl⟩).tendsto
    rw [ell_one] at h1
    exact h1.comp hS_lim_ioc
  have hflux_lim : Tendsto (fun ξ ↦ -D (M ξ) * deriv M ξ) (𝓝[<] 0) (𝓝 0) := by
    have h_eq : Tendsto (fun ξ ↦ v * (M ξ - ell f lam γ (S ξ))) (𝓝[<] 0) (𝓝 0) := by
      simpa only [sub_zero, mul_zero] using
        (tendsto_const_nhds (x := v)).mul (hM_lim.sub hell_lim)
    refine h_eq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
    obtain ⟨hM_oo, _, hM_der⟩ := h_neg ξ hξ
    have hD_ne := (hD.pos _ hM_oo).ne'
    rw [hM_der.deriv, ell_apply]
    field_simp [hγ.ne', hD_ne]
    ring
  have hratio_lim : Tendsto (fun ξ ↦ ell f lam γ (S ξ) / M ξ) (𝓝[<] 0) (𝓝 0) := by
    have h1 := (limitMMap_tendsto_ratio_one_sub hD hf hreg hv).2.2.comp
      (connectingS_tendsto_nhdsLT_zero hD hf hreg hv)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
    dsimp only [Function.comp_apply]
    rw [hM_eq trivial, hS_eq trivial, connectingM_apply]
  have hspeed_lim : Tendsto (fun ξ ↦ -(D (M ξ) / M ξ) * deriv M ξ) (𝓝[<] 0) (𝓝 v) := by
    have h_eq : Tendsto (fun ξ ↦ v * (1 - ell f lam γ (S ξ) / M ξ)) (𝓝[<] 0) (𝓝 v) := by
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := v)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim)
    refine h_eq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
    obtain ⟨hM_oo, _, hM_der⟩ := h_neg ξ hξ
    have hD_ne := (hD.pos _ hM_oo).ne'
    rw [hM_der.deriv, ell_apply]
    field_simp [hγ.ne', hD_ne, hM_oo.1.ne']
    ring
  exact ⟨hflux_lim, hspeed_lim⟩

/-- Sharp-front asymptotics: under `D(m) / m^a → L₀ > 0` as `m ↘ 0`,
any travelling wave satisfies `M(ξ)^a / (-ξ) → a * v / L₀`,
`M(ξ) / (-ξ)^(1 / a) → (a * v / L₀)^(1 / a)` as `ξ ↗ 0`, and local `(1 / a)`-Hölder
continuity at `ξ = 0`. -/
theorem sharp_front_asymptotics {D f : ℝ → ℝ} {a b κ lam γ v : ℝ} {M S : ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hTW : IsReducedTW D f lam γ v (sMinusInf f lam) M S)
    {L₀ : ℝ} (hL₀_pos : 0 < L₀)
    (hL₀ : Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀)) :
    Tendsto (fun ξ ↦ M ξ ^ a / (-ξ)) (𝓝[<] 0) (𝓝 (a * v / L₀)) ∧
      Tendsto (fun ξ ↦ M ξ / (-ξ) ^ (1 / a)) (𝓝[<] 0) (𝓝 ((a * v / L₀) ^ (1 / a))) ∧
      ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ξ ∈ Ioc (-δ) 0,
        |M ξ - M 0| ≤ C * |ξ - 0| ^ (1 / a) := by
  have ha_pos : 0 < a := zero_lt_one.trans hD.one_lt_a
  obtain ⟨hv, _, hM_cont, _, _, h_neg, _, _, _, h_right⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hTW
  have hspeed := (eq_particle_speed hD hf hreg hTW).2
  have hM_lim : Tendsto M (𝓝[<] 0) (𝓝 0) :=
    ((h_right 0 le_rfl).1 ▸ (hM_cont.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
  have hM_gt_nhds : Tendsto M (𝓝[<] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hM_lim, eventually_nhdsWithin_of_forall fun ξ (hξ : ξ < 0) ↦ (h_neg ξ hξ).1.1⟩
  have hD_ratio : Tendsto (fun ξ ↦ D (M ξ) / M ξ ^ a) (𝓝[<] 0) (𝓝 L₀) := hL₀.comp hM_gt_nhds
  have h_prod_lim : Tendsto (fun ξ ↦ -(a * (M ξ ^ (a - 1) * deriv M ξ))) (𝓝[<] 0)
      (𝓝 (a * v / L₀)) := by
    have h1 : Tendsto (fun ξ ↦ a * (-(D (M ξ) / M ξ) * deriv M ξ / (D (M ξ) / M ξ ^ a)))
        (𝓝[<] 0) (𝓝 (a * (v / L₀))) :=
      tendsto_const_nhds.mul (hspeed.div hD_ratio hL₀_pos.ne')
    rw [← mul_div_assoc] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
    have hM_oo := (h_neg ξ hξ).1
    have hD_ne := (hD.pos _ hM_oo).ne'
    have hpow_ne := (Real.rpow_pos_of_pos hM_oo.1 a).ne'
    rw [Real.rpow_sub hM_oo.1 a 1, Real.rpow_one]
    field_simp [hM_oo.1.ne', hD_ne, hpow_ne]
  have h_pow_lim : Tendsto (fun ξ ↦ M ξ ^ a / (-ξ)) (𝓝[<] 0) (𝓝 (a * v / L₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_prod_lim ε hε
    refine ⟨δ, hδ_pos, fun ξ (hξ_lt : ξ < 0) hdist ↦ ?_⟩
    have hg_cont : ContinuousOn (fun t ↦ M t ^ a) (Icc ξ 0) :=
      (hM_cont.rpow_const fun _ ↦ Or.inr ha_pos.le).continuousOn
    have hg_der : ∀ t ∈ Ioo ξ 0,
        HasDerivAt (fun s ↦ M s ^ a) (a * M t ^ (a - 1) * deriv M t) t := fun t ht ↦ by
      have hM := h_neg t ht.2
      have hMd : HasDerivAt M (deriv M t) t := hM.2.2.deriv ▸ hM.2.2
      exact (hMd.rpow_const (p := a) (Or.inl hM.1.1.ne')).congr_deriv (by ring)
    obtain ⟨c, hc_oo, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ M t ^ a)
      (fun t ↦ a * M t ^ (a - 1) * deriv M t) hξ_lt hg_cont hg_der
    have hM0_pow : M 0 ^ a = 0 := by rw [(h_right 0 le_rfl).1, Real.zero_rpow ha_pos.ne']
    have heq_slope : M ξ ^ a / (-ξ) = -(a * (M c ^ (a - 1) * deriv M c)) := by
      have h1 : (0 - M ξ ^ a) / (0 - ξ) = a * M c ^ (a - 1) * deriv M c := by
        simpa only [hM0_pow] using hc_slope.symm
      have h2 : M ξ ^ a / (-ξ) = -((0 - M ξ ^ a) / (0 - ξ)) := by ring
      rw [h2, h1]; ring
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc_oo.2]
      rw [Real.dist_eq, sub_zero, abs_of_neg hξ_lt] at hdist
      linarith [hc_oo.1]
    rw [heq_slope]
    exact hball hc_oo.2 hc_dist
  have h_root_lim :
      Tendsto (fun ξ ↦ M ξ / (-ξ) ^ (1 / a)) (𝓝[<] 0) (𝓝 ((a * v / L₀) ^ (1 / a))) := by
    have hpos_val : 0 < a * v / L₀ := div_pos (mul_pos ha_pos hv) hL₀_pos
    have hc_rpow : ContinuousAt (fun y : ℝ ↦ y ^ (1 / a)) (a * v / L₀) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hpos_val.ne')
    refine (hc_rpow.tendsto.comp h_pow_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
    have hM_pos := (h_neg ξ hξ).1.1
    have hneg_ξ_pos : 0 < -ξ := neg_pos.mpr hξ
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow (Real.rpow_pos_of_pos hM_pos a).le hneg_ξ_pos.le,
      ← Real.rpow_mul hM_pos.le, mul_one_div_cancel ha_pos.ne', Real.rpow_one]
  refine ⟨h_pow_lim, h_root_lim, (a * v / L₀) ^ (1 / a) + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (div_pos (mul_pos ha_pos hv) hL₀_pos).le _)
      zero_lt_one
  · obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (h_root_lim.eventually (Iio_mem_nhds (lt_add_one ((a * v / L₀) ^ (1 / a)))))
    refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
    rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
    · simp only [sub_self, abs_zero]; positivity
    · have hξ_ball : ξ ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hξ_lt]
        linarith [hξ.1])
      have h_le : M ξ / (-ξ) ^ (1 / a) ≤ (a * v / L₀) ^ (1 / a) + 1 := (hball ⟨hξ_ball, hξ_lt⟩).le
      have hM_pos := (h_neg ξ hξ_lt).1.1
      have hneg_pos : 0 < (-ξ) ^ (1 / a) := Real.rpow_pos_of_pos (neg_pos.mpr hξ_lt) (1 / a)
      rw [div_le_iff₀ hneg_pos] at h_le
      rw [sub_zero, (h_right 0 le_rfl).1, sub_zero, abs_of_pos hM_pos, abs_of_neg hξ_lt]
      exact h_le

/-- Monod `s_{-∞}` formula: for the Monod source `f(s) = s / (κ + s)` with `0 < κ ≤ 1` and
`0 < λ < f(1)`, `s_{-∞}` satisfies `s_{-∞} + λ (1 - s_{-∞} - κ log s_{-∞}) = 1` and the
strict lower bound `exp(-(1 - λ) / (κ λ)) < s_{-∞}`. -/
theorem sMinusInf_monod_eq {κ lam : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hlam₀ : 0 < lam) (hlam₁ : lam < (fun s : ℝ ↦ s / (κ + s)) 1) :
    let f : ℝ → ℝ := fun s ↦ s / (κ + s)
    let s := sMinusInf f lam
    s + lam * (1 - s - κ * Real.log s) = 1 ∧ Real.exp (-(1 - lam) / (κ * lam)) < s := by
  intro f s
  have hf := monod_sourceAssump hκ₀ hκ₁ hlam₀ hlam₁
  have hs_oo := hf.sMinusInf_mem_Ioo_one
  have hg := hf.gFunc_sMinusInf
  rw [gFunc_apply, cumulRecip_monod hs_oo.1] at hg
  refine ⟨hg, ?_⟩
  have h1ml : 0 < 1 - lam := sub_pos.mpr hf.lam_lt_one
  have hlog_eq : -Real.log s = (1 - lam) * (1 - s) / (κ * lam) := by
    have hmul : (1 - lam) * (1 - s) = -(κ * lam * Real.log s) := by linarith [hg]
    field_simp [hκ₀.ne', hlam₀.ne']
    linarith [hmul]
  have hlog_lt : -Real.log s < (1 - lam) / (κ * lam) := by
    rw [hlog_eq]
    refine div_lt_div_of_pos_right ?_ (mul_pos hκ₀ hlam₀)
    nlinarith [hs_oo.1, h1ml]
  have hs_pos : 0 < s := hs_oo.1
  rw [← Real.exp_log hs_pos, neg_div]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Non-existence of travelling waves:
1. Under `(2.13)` (`ParameterRegime f lam γ`), if `𝒢(s_bar) < 0` for some `s_bar ∈ (s_{-∞}, 1)`,
   then no travelling-wave solution `(v, M, S)` with `v > 0` exists.
2. Under `(P2)` base assumptions with `1 ≤ λ` (so `f(1) ≤ λ`), we have `1 < g(s)` for all
   `s ∈ (0, 1)` (hence no `s_{-∞} ∈ (0, 1)` exists) and no `IsReducedTW` with `sInf ∈ (0, 1)`
   exists for any `v > 0`. -/
theorem pros_nonExistence {D f : ℝ → ℝ} {a b κ lam γ : ℝ} (hD : DiffusionAssump D a b) :
    (SourceAssump f κ lam → ParameterRegime f lam γ →
      (∃ s_bar ∈ Ioo (sMinusInf f lam) 1, gIntegral f lam γ s_bar < 0) →
      ¬ ∃ v > (0 : ℝ), ∃ M S : ℝ → ℝ, IsReducedTW D f lam γ v (sMinusInf f lam) M S) ∧
    (SourceBaseAssump f κ → 0 < γ → 1 ≤ lam →
      (∀ s ∈ Ioo (0 : ℝ) 1, 1 < gFunc f lam s) ∧
      (∀ sInf ∈ Ioo (0 : ℝ) 1, ∀ v > (0 : ℝ), ∀ M S : ℝ → ℝ,
        ¬ IsReducedTW D f lam γ v sInf M S)) := by
  refine ⟨fun hf hreg ⟨s_bar, hs_bar, hG_neg⟩ ⟨v, hv, M, S, hTW⟩ ↦ ?_,
    fun hf_base hγ hlam ↦ ?_⟩
  · obtain ⟨hex, _, _, _⟩ := isReducedTW_eq_connectingOrbit hD hf hreg hTW
    have hpos := limitMMap_pos_of_orbitExitS_lt hD hf hreg hv (hex ▸ hs_bar)
    have hΦ_pos : 0 < phiFunc D (limitMMap D f lam γ v s_bar) :=
      phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hpos
    have hΦ_lt := limitMMap_v_phi_lt_gIntegral hD hf hreg hv (Ioo_subset_Ico_self hs_bar) hpos
    have hrhs_neg : (v / γ) ^ 2 * gIntegral f lam γ s_bar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hG_neg.le
    linarith
  · have hg_anti : StrictAntiOn (gFunc f lam) (Ioc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (hf_base.continuousOn_gFunc lam)
        fun s hs ↦ ?_
      rw [interior_Ioc] at hs
      rw [(hf_base.hasDerivAt_gFunc lam hs).deriv]
      have hf_pos : 0 < f s := hf_base.pos s (Ioo_subset_Ioc_self hs)
      have hf_lt1 : f s < f 1 := hf_base.strictMonoOn ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2
      have hf1_le : f 1 ≤ 1 := (hf_base.mem_Icc 1 ⟨zero_le_one, le_rfl⟩).2
      have hf_lt_lam : f s < lam := hf_lt1.trans_le (hf1_le.trans hlam)
      have h1_lt : 1 < lam / f s := (one_lt_div hf_pos).mpr hf_lt_lam
      linarith
    have hg_gt_one : ∀ s ∈ Ioo (0 : ℝ) 1, 1 < gFunc f lam s := fun s hs ↦
      gFunc_one f lam ▸ hg_anti (Ioo_subset_Ioc_self hs) ⟨zero_lt_one, le_rfl⟩ hs.2
    refine ⟨hg_gt_one, fun sInf hsInf v hv M S hTW ↦ ?_⟩
    obtain ⟨_, hMS_mem, _, hψ_c1, _, h_neg, _, hM_bot, hS_bot, _⟩ :=
      Eq.mp (isReducedTW_def D f lam γ v sInf M S) hTW
    let q : ℝ → ℝ := fun ξ ↦ kirchhoff D (M ξ)
    have hq_bot : Tendsto q atBot (𝓝 0) := by
      have hΨ0 := (hD.continuousOn_kirchhoff 0 ⟨le_rfl, zero_lt_one⟩).tendsto
      rw [kirchhoff_zero] at hΨ0
      exact hΨ0.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hM_bot, Eventually.of_forall fun ξ ↦ (hMS_mem ξ).1⟩)
    have hF_bot : Tendsto (fun ξ ↦ cumulRecip f (S ξ)) atBot (𝓝 (cumulRecip f sInf)) := by
      have hFc : ContinuousAt (cumulRecip f) sInf :=
        ((hf_base.hasDerivWithinAt_cumulRecip (Ioo_subset_Ioc_self hsInf)).hasDerivAt
          (mem_of_superset (Ioo_mem_nhds hsInf.1 hsInf.2)
            Ioo_subset_Ioc_self)).continuousAt
      exact hFc.tendsto.comp hS_bot
    let L : ℝ := (v / γ) * (1 - gFunc f lam sInf)
    have hL_neg : L < 0 := mul_neg_of_pos_of_neg (div_pos hv hγ)
      (sub_neg.mpr (hg_gt_one sInf hsInf))
    have hq'_bot : Tendsto (deriv q) atBot (𝓝 L) := by
      have h_lim0 : Tendsto (fun ξ ↦ (v / γ) * (1 - S ξ - lam * cumulRecip f (S ξ) - γ * M ξ))
          atBot (𝓝 ((v / γ) * (1 - sInf - lam * cumulRecip f sInf - γ * 0))) :=
        tendsto_const_nhds.mul (((tendsto_const_nhds.sub hS_bot).sub
          (hF_bot.const_mul lam)).sub (hM_bot.const_mul γ))
      have hL_eq : (v / γ) * (1 - sInf - lam * cumulRecip f sInf - γ * 0) = L := by
        dsimp [L]; rw [gFunc_apply]; ring
      have h_lim : Tendsto (fun ξ ↦ (v / γ) * (1 - S ξ - lam * cumulRecip f (S ξ) - γ * M ξ))
          atBot (𝓝 L) := hL_eq ▸ h_lim0
      refine h_lim.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
      obtain ⟨hM_oo, _, hM_der⟩ := h_neg ξ hξ
      have hq_der : HasDerivAt q (D (M ξ) * deriv M ξ) ξ :=
        ((hD.hasDerivAt_kirchhoff hM_oo).comp ξ hM_der).congr_deriv (by rw [hM_der.deriv])
      rw [hq_der.deriv, hM_der.deriv]
      field_simp [hv.ne', hγ.ne', (hD.pos _ hM_oo).ne']
    have hrad_pos : 0 < |L| / 4 := div_pos (abs_pos.mpr hL_neg.ne) (by norm_num)
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      ((hq_bot.eventually (Metric.ball_mem_nhds 0 hrad_pos)).and
        (hq'_bot.eventually (Iio_mem_nhds (by linarith : L < L / 2))))
    obtain ⟨c, hc_oo, hc_slope⟩ := exists_hasDerivAt_eq_slope q (deriv q)
      (by linarith : R - 1 < R) hψ_c1.continuous.continuousOn
      fun t _ ↦ (hψ_c1.differentiable_one t).hasDerivAt
    have hqR_lt : |q R| < |L| / 4 := by simpa [Real.dist_eq] using (hR R le_rfl).1
    have hqR1_lt : |q (R - 1)| < |L| / 4 := by
      simpa [Real.dist_eq] using (hR (R - 1) (by linarith)).1
    have hderiv_lt : deriv q c < L / 2 := (hR c hc_oo.2.le).2
    rw [hc_slope, show R - (R - 1) = (1 : ℝ) by ring, div_one] at hderiv_lt
    have habs_R : q R - q (R - 1) > -(|L| / 2) := by
      linarith [abs_lt.mp hqR_lt, abs_lt.mp hqR1_lt]
    rw [abs_of_neg hL_neg] at habs_R
    linarith

/-- Non-vacuity witness for travelling-wave existence: explicit biofilm diffusion
`D(m) = m^2 / (1 - m)^2` (`a = b = 2`) and Monod source `f(s) = s / (1/64 + s)` with
`λ = 3/8`, `γ = 1/2`, verifying all standing, regime, and positivity hypotheses jointly and
concluding existence and uniqueness of a genuine travelling-wave speed and profile. -/
theorem theo_main_monod_witness :
    let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
    let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
    DiffusionAssump D 2 2 ∧
      SourceAssump f (1 / 64) (3 / 8) ∧
      ParameterRegime f (3 / 8) (1 / 2) ∧
      (∀ s ∈ Ioo (sMinusInf f (3 / 8)) 1, 0 < gIntegral f (3 / 8) (1 / 2) s) ∧
      (∃! v : ℝ, 0 < v ∧ ∃ M S : ℝ → ℝ,
        IsReducedTW D f (3 / 8) (1 / 2) v (sMinusInf f (3 / 8)) M S) := by
  let D : ℝ → ℝ := fun m ↦ m ^ 2 / (1 - m) ^ 2
  let f : ℝ → ℝ := fun s ↦ s / (1 / 64 + s)
  have hD : DiffusionAssump D 2 2 := by
    rw [diffusionAssump_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm; have : 0 < 1 - m := sub_pos.mpr hm.2; dsimp [D]; positivity
    · intro m₁ hm₁ m₂ hm₂ hle; dsimp [D]
      have h1 : 0 < 1 - m₁ := sub_pos.mpr hm₁.2; have h2 : 0 < 1 - m₂ := sub_pos.mpr hm₂.2
      have hfrac : m₁ / (1 - m₁) ≤ m₂ / (1 - m₂) := by rw [div_le_div_iff₀ h1 h2]; nlinarith [hm₁.1]
      have hsq := sq_le_sq' (by have : 0 ≤ m₁ / (1 - m₁) := div_nonneg hm₁.1 h1.le; linarith) hfrac
      simpa [div_pow] using hsq
    · exact ((contDiff_id.pow 2).contDiffOn).div
        (((contDiff_const.sub contDiff_id).pow 2).contDiffOn)
        fun m hm ↦ pow_ne_zero 2 (sub_ne_zero.mpr hm.2.ne')
    · refine ⟨1, by norm_num, ?_⟩
      have hc : ContinuousAt (fun m : ℝ ↦ (1 : ℝ) / (1 - m) ^ 2) 0 :=
        continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
      have h_lim : Tendsto (fun m : ℝ ↦ (1 : ℝ) / (1 - m) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        simpa using hc.continuousWithinAt.tendsto
      refine h_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with m hm
      dsimp [D]; rw [Real.rpow_two, div_div, mul_comm ((1 - m) ^ 2), ← div_div,
        div_self (pow_ne_zero 2 hm.ne')]
    · refine ⟨1, by norm_num, ?_⟩
      have hc : ContinuousAt (fun m : ℝ ↦ m ^ 2) 1 := continuousAt_id.pow 2
      have h_lim : Tendsto (fun m : ℝ ↦ m ^ 2) (𝓝[<] 1) (𝓝 1) := by
        simpa using hc.continuousWithinAt.tendsto
      refine h_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with m hm
      rw [Real.rpow_two]; dsimp [D]
      rw [mul_comm ((1 - m) ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hm)))]
  have hlam1 : (3 / 8 : ℝ) < f 1 := by dsimp [f]; norm_num
  have hf : SourceAssump f (1 / 64) (3 / 8) :=
    monod_sourceAssump (by norm_num) (by norm_num) (by norm_num) hlam1
  have hreg : ParameterRegime f (3 / 8) (1 / 2) := by
    refine parameterRegime_monod (by norm_num) (by norm_num) (by norm_num) hlam1
      (by norm_num) (by norm_num) ?_
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
    have hlog_bd : -Real.log (1 / 64 * (3 / 8)) < 9 := by
      have h_inv : (1 / 64 * (3 / 8) : ℝ)⁻¹ = 512 / 3 := by norm_num
      rw [← Real.log_inv, h_inv]
      have h1 : Real.log (512 / 3 : ℝ) < Real.log (2 ^ 9) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; linarith
    nlinarith
  have hs_lo := sLowerStar_mem_Ioo hf hreg
  have hs_up := sUpperStar_mem_Ioo hf hreg
  let s_star := sLowerStar f (3 / 8) (1 / 2)
  have hs_star_oo : s_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨hf.sMinusInf_mem_Ioo.1.trans hs_lo.1, hs_lo.2.trans hf.sM_mem_Ioo.2⟩
  have hG_star_pos : 0 < gIntegral f (3 / 8) (1 / 2) s_star := by
    rw [hf.base.gIntegral_eq_alt (3 / 8) (1 / 2) (Ioo_subset_Ioc_self hs_star_oo)]
    have hell := ell_sLowerStar hf hreg
    rw [ell_apply] at hell
    have hF_eq : cumulRecip f s_star = (1 / 2 - s_star) / (3 / 8) := by
      have h1 : (1 - s_star - (3 / 8) * cumulRecip f s_star) = 1 / 2 := by linarith [hell]
      linarith
    have hint_eq : ∫ ρ in s_star..1, ρ / f ρ =
        (1 / 64) * (1 - s_star) + (1 - s_star ^ 2) / 2 := by
      have hcon : ∫ ρ in s_star..1, ρ / f ρ = ∫ ρ in s_star..1, ((1 / 64 : ℝ) + ρ) := by
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        have hρ_pos : 0 < ρ := hs_star_oo.1.trans_le (uIcc_of_le hs_star_oo.2.le ▸ hρ).1
        dsimp only [f]; field_simp [hρ_pos.ne']
      have hF : ∀ ρ ∈ uIcc s_star 1,
          HasDerivAt (fun x : ℝ ↦ (1 / 64 : ℝ) * x + x ^ 2 / 2) ((1 / 64 : ℝ) + ρ) ρ := by
        intro ρ _
        have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 64 : ℝ) * x) (1 / 64 : ℝ) ρ := by
          simpa using (hasDerivAt_id ρ).const_mul (1 / 64 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ρ ρ :=
          ((hasDerivAt_pow 2 ρ).div_const 2).congr_deriv (by ring)
        exact h1.add h2
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by continuity) _ _)]
      ring
    rw [hint_eq, hF_eq]
    have h_alg : (1 / 64 : ℝ) * (1 - s_star) + (1 - s_star ^ 2) / 2 +
        (3 / 8 : ℝ) / 2 * ((1 / 2 - s_star) / (3 / 8)) ^ 2 -
        (1 - (1 / 2 : ℝ)) * ((1 / 2 - s_star) / (3 / 8)) =
        (1 / 64 : ℝ) * (1 - s_star) + 1 / 6 + (5 / 6 : ℝ) * s_star ^ 2 := by ring
    rw [h_alg]
    nlinarith [hs_star_oo.1, hs_star_oo.2, sq_nonneg s_star]
  have hG_pos : ∀ s ∈ Ioo (sMinusInf f (3 / 8)) 1, 0 < gIntegral f (3 / 8) (1 / 2) s := by
    intro s hs
    rcases le_or_gt s s_star with hle | hgt
    · exact hG_star_pos.trans_le ((gIntegral_strictAnti_left hf hreg).antitoneOn
        ⟨hs.1.le, hle⟩ ⟨hs_lo.1.le, le_rfl⟩ hle)
    · rcases lt_or_ge s (sUpperStar f (3 / 8) (1 / 2)) with hlt_u | hge_u
      · have hmono : MonotoneOn (gIntegral f (3 / 8) (1 / 2))
            (Icc s_star (sUpperStar f (3 / 8) (1 / 2))) := by
          have hsub_oc : Icc s_star (sUpperStar f (3 / 8) (1 / 2)) ⊆ Ioc 0 1 := fun ρ hρ ↦
            ⟨hs_star_oo.1.trans_le hρ.1, hρ.2.trans hs_up.2.le⟩
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            ((hf.base.continuousOn_gIntegral (3 / 8) (1 / 2)).mono hsub_oc)
            (fun ρ hρ ↦ ((hf.base.hasDerivWithinAt_gIntegral (3 / 8) (γ := 1 / 2) (by norm_num)
              (hsub_oc (interior_subset hρ))).hasDerivAt
                (mem_of_superset (Ioo_mem_nhds (hsub_oc (interior_subset hρ)).1
                  ((interior_subset hρ).2.trans_lt hs_up.2))
                  Ioo_subset_Ioc_self)).differentiableAt.differentiableWithinAt)
            fun ρ hρ ↦ ?_
          rw [interior_Icc] at hρ
          have hρ_oo := hsub_oc (Ioo_subset_Icc_self hρ)
          have hd := (hf.base.hasDerivWithinAt_gIntegral (3 / 8) (γ := 1 / 2)
            (by norm_num) hρ_oo).hasDerivAt
            (mem_of_superset (Ioo_mem_nhds hρ_oo.1 (hρ.2.trans hs_up.2)) Ioo_subset_Ioc_self)
          rw [hd.deriv]
          have hell_gt := one_lt_ell_on_Ioo hf hreg ρ hρ
          exact div_nonneg (by linarith) (hf.base.pos ρ hρ_oo).le
        exact hG_star_pos.trans_le (hmono ⟨le_rfl, (hs_lo.2.trans hs_up.1).le⟩
          ⟨hgt.le, hlt_u.le⟩ hgt.le)
      · exact gIntegral_pos_on_Ico_sUpperStar hf hreg s ⟨hge_u, hs.2⟩
  exact ⟨hD, hf, hreg, hG_pos, theo_main hD hf hreg hG_pos⟩

end RemarksAndNonExistence

end Papers.arxiv_2202_07748
