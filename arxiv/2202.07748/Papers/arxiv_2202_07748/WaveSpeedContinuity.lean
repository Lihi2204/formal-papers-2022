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

public import Papers.arxiv_2202_07748.WaveSpeedOrder

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity of $\mathfrak{M}_v$ in Wave Speed $v$ and Theorem 3.5

Right- and left-continuity of $v \mapsto \mathfrak{M}_v(s)$ on $(0, \infty)$ from Section 3.4 of
Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`), together with the combined
statement of Theorem 3.5.

## Main declarations

* `Papers.arxiv_2202_07748.limitMMap_v_tendsto_nhdsGT`
* `Papers.arxiv_2202_07748.limitMMap_v_tendsto_nhdsLT`
* `Papers.arxiv_2202_07748.limitMMap_v_continuousOn`
* `Papers.arxiv_2202_07748.theo_order`

## Source correspondence

- `ms.tex`:
  - Section 3.4 (, `ms.tex:926-932, 1000-1009`).

## Formalization Notes

See `README.md#formalization-notes` for  `(i)`: `M_v(s)` is `0` for
sufficiently small `v > 0` (`WaveSpeedAndMain.lean`), so `M_v(s)` is globally non-decreasing on
`(0, ∞)` and strictly increasing wherever `0 < M_{v₂}(s)`. Continuity holds globally on `(0, ∞)`.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section ContinuityHelpers

private lemma tendsto_nhdsGT_of_monotone {F : ℝ → ℝ} {v₀ C : ℝ}
    (hmono : ∀ v₁ v₂, v₀ < v₁ → v₁ ≤ v₂ → v₂ < v₀ + 1 → F v₁ ≤ F v₂)
    (hlb : ∀ v ∈ Ioo v₀ (v₀ + 1), C ≤ F v) :
    let L := sInf (F '' Ioo v₀ (v₀ + 1))
    C ≤ L ∧ (∀ v ∈ Ioo v₀ (v₀ + 1), L ≤ F v) ∧ Tendsto F (𝓝[>] v₀) (𝓝 L) := by
  intro L
  let S := F '' Ioo v₀ (v₀ + 1)
  have hS_ne : S.Nonempty := ⟨F (v₀ + 1 / 2), v₀ + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨C, by rintro _ ⟨v, hv, rfl⟩; exact hlb v hv⟩
  have hC_le : C ≤ L := le_csInf hS_ne fun _ ⟨v, hv, hfv⟩ ↦ hfv ▸ hlb v hv
  have hL_le : ∀ v ∈ Ioo v₀ (v₀ + 1), L ≤ F v := fun v hv ↦ csInf_le hS_bdd ⟨v, hv, rfl⟩
  refine ⟨hC_le, hL_le, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hv₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right L hε)
  refine ⟨v₁ - v₀, sub_pos.mpr hv₁.1, fun v hv hdist ↦ ?_⟩
  have hv_lt : v < v₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv)] at hdist; linarith
  have hv_oo : v ∈ Ioo v₀ (v₀ + 1) := ⟨hv, hv_lt.trans hv₁.2⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le v hv_oo))]
  linarith [hmono v v₁ hv hv_lt.le hv₁.2]

private lemma tendsto_nhdsLT_of_monotone {F : ℝ → ℝ} {v₀ C : ℝ} (hv₀ : 0 < v₀)
    (hmono : ∀ v₁ v₂, v₀ / 2 < v₁ → v₁ ≤ v₂ → v₂ < v₀ → F v₁ ≤ F v₂)
    (hub : ∀ v ∈ Ioo (v₀ / 2) v₀, F v ≤ C) :
    let L := sSup (F '' Ioo (v₀ / 2) v₀)
    L ≤ C ∧ (∀ v ∈ Ioo (v₀ / 2) v₀, F v ≤ L) ∧ Tendsto F (𝓝[<] v₀) (𝓝 L) := by
  intro L
  let S := F '' Ioo (v₀ / 2) v₀
  have hS_ne : S.Nonempty := ⟨F (3 * v₀ / 4), 3 * v₀ / 4, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨C, by rintro _ ⟨v, hv, rfl⟩; exact hub v hv⟩
  have hL_le : L ≤ C := csSup_le hS_ne fun _ ⟨v, hv, hfv⟩ ↦ hfv ▸ hub v hv
  have h_le_L : ∀ v ∈ Ioo (v₀ / 2) v₀, F v ≤ L := fun v hv ↦ le_csSup hS_bdd ⟨v, hv, rfl⟩
  refine ⟨hL_le, h_le_L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hv₁_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (sub_lt_self L hε)
  refine ⟨v₀ - v₁, sub_pos.mpr hv₁.2, fun v hv hdist ↦ ?_⟩
  have hv_gt : v₁ < v := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hv)] at hdist; linarith
  have hv_oo : v ∈ Ioo (v₀ / 2) v₀ := ⟨hv₁.1.trans hv_gt, hv⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h_le_L v hv_oo))]
  linarith [hmono v₁ v hv₁.1 hv_gt.le hv]

private lemma ell_bound_Icc {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) {ρ : ℝ} (hρ : ρ ∈ Icc (sMinusInf f lam) 1) :
    0 ≤ ell f lam γ ρ ∧ ell f lam γ ρ ≤ ell f lam γ (sM f lam) := by
  have hlo : 0 ≤ ell f lam γ ρ := by
    rcases eq_or_lt_of_le hρ.1 with rfl | hgt
    · rw [hf.ell_sMinusInf]
    · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
      · rw [ell_one]
      · exact (hf.ell_pos_on_Ioo hγ ρ ⟨hgt, hlt⟩).le
  have hhi : ell f lam γ ρ ≤ ell f lam γ (sM f lam) := by
    have hsm := hf.sM_mem_Ioo
    have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ.1, hρ.2⟩
    rcases le_or_gt ρ (sM f lam) with hle | hgt
    · exact (hf.strictMonoOn_ell_left hγ).monotoneOn ⟨hρ_oc.1, hle⟩ ⟨hsm.1, le_rfl⟩ hle
    · exact (hf.strictAntiOn_ell_right hγ).antitoneOn ⟨le_rfl, hsm.2.le⟩ ⟨hgt.le, hρ_oc.2⟩ hgt.le
  exact ⟨hlo, hhi⟩

private lemma sub_ode_of_seq_limit {D f : ℝ → ℝ} {a b κ lam γ v₀ s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hs₀ : s₀ ∈ Ico (sMinusInf f lam) 1) {v_seq : ℕ → ℝ}
    (hv_pos : ∀ n, 0 < v_seq n) (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) {M_lim : ℝ → ℝ}
    (hM_mem : ∀ r ∈ Icc s₀ 1, M_lim r ∈ Ico (0 : ℝ) 1) (hM_one : M_lim 1 = 0)
    (hM_lim : ∀ r ∈ Icc s₀ 1,
      Tendsto (fun n ↦ limitMMap D f lam γ (v_seq n) r) atTop (𝓝 (M_lim r)))
    (hM_ev_pos : ∀ r ∈ Ico s₀ 1, ∀ᶠ n in atTop, 0 < limitMMap D f lam γ (v_seq n) r) :
    ContinuousOn M_lim (Icc s₀ 1) ∧
      ∀ r ∈ Ioo s₀ 1, HasDerivAt (fun t ↦ phiFunc D (M_lim t))
        ((v₀ ^ 2 / (γ * f r)) * (ell f lam γ r - M_lim r)) r := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let g : ℝ → ℝ := fun ρ ↦ (M_lim ρ - ell f lam γ ρ) / f ρ
  let g_n : ℕ → ℝ → ℝ := fun n ρ ↦ (limitMMap D f lam γ (v_seq n) ρ - ell f lam γ ρ) / f ρ
  have hsub_si : Icc s₀ 1 ⊆ Icc (sMinusInf f lam) 1 := Icc_subset_Icc_left hs₀.1
  have hsub_oc : Icc s₀ 1 ⊆ Ioc 0 1 :=
    fun _ hρ ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans hρ.1), hρ.2⟩
  have hg_n_cont : ∀ n, ContinuousOn (g_n n) (Icc s₀ 1) := fun n ↦
    (((limitMMap_continuousOn hD hf hreg (hv_pos n)).mono hsub_si).sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  let B₀ : ℝ := (1 + max 1 (ell f lam γ (sM f lam))) / f s₀
  have hs₀_oc : s₀ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs₀.1, hs₀.2.le⟩
  have hgn_bd : ∀ (r : ℝ) (hr : r ∈ Ico s₀ 1) (n : ℕ) (ρ : ℝ),
      ρ ∈ Icc r 1 → ‖g_n n ρ‖ ≤ (1 + max 1 (ell f lam γ (sM f lam))) / f r := by
    intro r hr n ρ hρ
    have hr_oc : r ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans hr.1), hr.2.le⟩
    have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hs₀.1.trans (hr.1.trans hρ.1), hρ.2⟩
    have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_si.1, hρ_si.2⟩
    have hell := ell_bound_Icc hf hγ hρ_si
    have hf_ge : f r ≤ f ρ := hf.base.monotoneOn ⟨hr_oc.1.le, hr_oc.2⟩ ⟨hρ_oc.1.le, hρ_oc.2⟩ hρ.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hf.base.pos ρ hρ_oc)]
    refine div_le_div₀ (by positivity) ?_ (hf.base.pos r hr_oc) hf_ge
    rw [abs_le]
    exact ⟨by linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ)
          (v := v_seq n) (s := ρ)).1, le_max_right (1 : ℝ) (ell f lam γ (sM f lam))],
      by linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ)
          (v := v_seq n) (s := ρ)).2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
        le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]⟩
  have hInt_eq : ∀ r ∈ Icc s₀ 1,
      phiFunc D (M_lim r) = (v₀ ^ 2 / γ) * ∫ ρ in r..1, g ρ := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · simp [hM_one]
    · have hr_co : r ∈ Ico s₀ 1 := ⟨hr.1, hr_lt⟩
      have hsub_r1 : Icc r 1 ⊆ Icc s₀ 1 := Icc_subset_Icc_left hr.1
      have h_eq_ev : ∀ᶠ n in atTop, phiFunc D (limitMMap D f lam γ (v_seq n) r) =
          ((v_seq n) ^ 2 / γ) * ∫ ρ in r..1, g_n n ρ := by
        filter_upwards [hM_ev_pos r hr_co] with n hn_pos
        exact limitMMap_integral_eq hD hf hreg (hv_pos n) ⟨hs₀.1.trans hr.1, hr.2⟩ hn_pos
      have hLHS : Tendsto (fun n ↦ phiFunc D (limitMMap D f lam γ (v_seq n) r)) atTop
          (𝓝 (phiFunc D (M_lim r))) :=
        (hD.continuousOn_phiFunc _ (hM_mem r hr)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hM_lim r hr)
            (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
      have h_int_lim : Tendsto (fun n ↦ ∫ ρ in r..1, g_n n ρ) atTop (𝓝 (∫ ρ in r..1, g ρ)) := by
        let B := (1 + max 1 (ell f lam γ (sM f lam))) / f r
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (l := atTop) (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n ↦
            ((hg_n_cont n).mono (uIcc_of_le hr.2 ▸ hsub_r1)).mono uIoc_subset_uIcc
              |>.aestronglyMeasurable measurableSet_uIoc
        · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun ρ hρ ↦
            hgn_bd r hr_co n ρ (uIcc_of_le hr.2 ▸ uIoc_subset_uIcc hρ)
        · filter_upwards with ρ hρ
          have hρ_cc : ρ ∈ Icc s₀ 1 := hsub_r1 (uIcc_of_le hr.2 ▸ uIoc_subset_uIcc hρ)
          exact ((hM_lim ρ hρ_cc).sub tendsto_const_nhds).div_const (f ρ)
      have hRHS : Tendsto (fun n ↦ ((v_seq n) ^ 2 / γ) * ∫ ρ in r..1, g_n n ρ) atTop
          (𝓝 ((v₀ ^ 2 / γ) * ∫ ρ in r..1, g ρ)) :=
        (((hv_lim.pow 2).div_const γ)).mul h_int_lim
      exact tendsto_nhds_unique hLHS (hRHS.congr' (h_eq_ev.mono fun _ h ↦ h.symm))
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι s₀ 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ)) (f := g_n)
      (fun n ↦ ((hg_n_cont n).mono (uIcc_of_le hs₀.2.le ▸ Subset.rfl)).mono uIoc_subset_uIcc
        |>.aestronglyMeasurable measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun ρ hρ ↦ ?_)
    have hρ_cc : ρ ∈ Icc s₀ 1 := uIcc_of_le hs₀.2.le ▸ uIoc_subset_uIcc hρ
    exact ((hM_lim ρ hρ_cc).sub tendsto_const_nhds).div_const (f ρ)
  have hg_int : IntervalIntegrable g volume s₀ 1 := by
    refine (intervalIntegrable_const (c := B₀) :
      IntervalIntegrable (fun _ ↦ B₀) volume s₀ 1).mono_fun hg_meas
      (ae_restrict_of_forall_mem measurableSet_uIoc fun ρ hρ ↦ ?_)
    have hρ_cc : ρ ∈ Icc s₀ 1 := uIcc_of_le hs₀.2.le ▸ uIoc_subset_uIcc hρ
    have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 := hsub_si hρ_cc
    have hρ_oc : ρ ∈ Ioc 0 1 := hsub_oc hρ_cc
    have hell := ell_bound_Icc hf hγ hρ_si
    have hf_ge : f s₀ ≤ f ρ :=
      hf.base.monotoneOn ⟨hs₀_oc.1.le, hs₀_oc.2⟩ ⟨hρ_oc.1.le, hρ_oc.2⟩ hρ_cc.1
    have hB₀_nn : 0 ≤ B₀ := div_nonneg (by positivity) (hf.base.pos s₀ hs₀_oc).le
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB₀_nn]
    dsimp only [g, B₀]
    rw [abs_div, abs_of_pos (hf.base.pos ρ hρ_oc)]
    refine div_le_div₀ (by positivity) ?_ (hf.base.pos s₀ hs₀_oc) hf_ge
    rw [abs_le]
    exact ⟨by linarith [(hM_mem ρ hρ_cc).1, le_max_right (1 : ℝ) (ell f lam γ (sM f lam))],
      by linarith [(hM_mem ρ hρ_cc).2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
        le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]⟩
  have hJ_eq : ∀ r ∈ Icc s₀ 1, (v₀ ^ 2 / γ) * ∫ ρ in r..1, g ρ =
      (v₀ ^ 2 / γ) * ((∫ ρ in s₀..1, g ρ) - ∫ ρ in s₀..r, g ρ) := fun r hr ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := s₀) (b := r) (c := 1)
      (hg_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hs₀.2.le]
                           exact Icc_subset_Icc_right hr.2))
      (hg_int.mono_set (by rw [uIcc_of_le hr.2, uIcc_of_le hs₀.2.le]
                           exact Icc_subset_Icc_left hr.1))
    rw [eq_sub_of_add_eq' hadj]
  have hprim_cont : ContinuousOn (fun r ↦ ∫ ρ in s₀..r, g ρ) (Icc s₀ 1) :=
    uIcc_of_le hs₀.2.le ▸ intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hJ_cont : ContinuousOn (fun r ↦ (v₀ ^ 2 / γ) * ∫ ρ in r..1, g ρ) (Icc s₀ 1) :=
    (continuousOn_const.mul (continuousOn_const.sub hprim_cont)).congr fun r hr ↦ hJ_eq r hr
  have hJ_nn : ∀ r ∈ Icc s₀ 1, 0 ≤ (v₀ ^ 2 / γ) * ∫ ρ in r..1, g ρ := fun r hr ↦ by
    rw [← hInt_eq r hr, ← phiFunc_zero D]
    exact hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ (hM_mem r hr)
      (hM_mem r hr).1
  have hM_cont : ContinuousOn M_lim (Icc s₀ 1) :=
    (hD.continuousOn_phiInv.comp hJ_cont hJ_nn).congr fun r hr ↦ by
      dsimp only [Function.comp_apply]
      rw [← hInt_eq r hr, hD.phiInv_phiFunc (hM_mem r hr)]
  refine ⟨hM_cont, fun r hr ↦ ?_⟩
  have hg_cont : ContinuousOn g (Icc s₀ 1) :=
    (hM_cont.sub ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  have hInt_r1 : IntervalIntegrable g volume r 1 :=
    (hg_cont.mono (uIcc_of_le hr.2.le ▸ fun _ hρ ↦ ⟨hr.1.le.trans hρ.1, hρ.2⟩)).intervalIntegrable
  have h_left := intervalIntegral.integral_hasDerivAt_left hInt_r1
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have h_der : HasDerivAt (fun t ↦ (v₀ ^ 2 / γ) * ∫ ρ in t..1, g ρ)
      ((v₀ ^ 2 / (γ * f r)) * (ell f lam γ r - M_lim r)) r := by
    refine (h_left.const_mul (v₀ ^ 2 / γ)).congr_deriv ?_
    dsimp [g]; ring
  exact h_der.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun t ht ↦
      hInt_eq t (Ioo_subset_Icc_self ht))

private lemma limitMMap_phi_sub_le_const_mul {D f : ℝ → ℝ} {a b κ lam γ v v₀ s x y : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hvv₀ : v ≤ v₀) (hs : s ∈ Ico (sMinusInf f lam) 1)
    (hxy : x ≤ y) (hsx : s ≤ x) (hy : y < 1)
    (hpos : ∀ ρ ∈ Ioo x y, 0 < limitMMap D f lam γ v ρ) :
    phiFunc D (limitMMap D f lam γ v y) - phiFunc D (limitMMap D f lam γ v x) ≤
      ((v₀ ^ 2 / (γ * f s)) * (1 + max 1 (ell f lam γ (sM f lam)))) * (y - x) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let K : ℝ := (v₀ ^ 2 / (γ * f s)) * (1 + max 1 (ell f lam γ (sM f lam)))
  have hsub_xy : Icc x y ⊆ Icc (sMinusInf f lam) 1 :=
    fun ρ hρ ↦ ⟨hs.1.trans (hsx.trans hρ.1), hρ.2.trans hy.le⟩
  have hsub_oc : Icc x y ⊆ Ioc 0 1 :=
    fun ρ hρ ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub_xy hρ).1, (hsub_xy hρ).2⟩
  let g : ℝ → ℝ := fun ρ ↦ (v ^ 2 / (γ * f ρ)) * (ell f lam γ ρ - limitMMap D f lam γ v ρ)
  have hg_cont : ContinuousOn g (Icc x y) :=
    (continuousOn_const.div (continuousOn_const.mul (hf.base.continuousOn.mono
      (hsub_oc.trans Ioc_subset_Icc_self))) fun ρ hρ ↦
        (mul_pos hγ (hf.base.pos ρ (hsub_oc hρ))).ne').mul
      (((hf.base.continuousOn_ell lam γ).mono hsub_oc).sub
        ((limitMMap_continuousOn hD hf hreg hv).mono hsub_xy))
  have hΦ_cont : ContinuousOn (fun ρ ↦ phiFunc D (limitMMap D f lam γ v ρ)) (Icc x y) :=
    hD.continuousOn_phiFunc.comp ((limitMMap_continuousOn hD hf hreg hv).mono hsub_xy)
      fun _ _ ↦ limitMMap_mem_Ico
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hΦ_cont
    (fun ρ hρ ↦ limitMMap_phi_hasDerivAt hD hf hreg hv
      ⟨hs.1.trans_lt (hsx.trans_lt hρ.1), hρ.2.trans hy⟩ (hpos ρ hρ))
    ((uIcc_of_le hxy).symm ▸ hg_cont).intervalIntegrable
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2.le⟩
  have h_le_K := intervalIntegral.integral_mono_on hxy
    ((uIcc_of_le hxy).symm ▸ hg_cont).intervalIntegrable
    (intervalIntegrable_const (c := K) (μ := volume))
    fun ρ hρ ↦ by
      have hρ_si := hsub_xy hρ
      have hρ_oc := hsub_oc hρ
      have hell := ell_bound_Icc hf hγ hρ_si
      have hf_ge : f s ≤ f ρ :=
        hf.base.monotoneOn ⟨hs_oc.1.le, hs_oc.2⟩ ⟨hρ_oc.1.le, hρ_oc.2⟩ (hsx.trans hρ.1)
      have h_coef : v ^ 2 / (γ * f ρ) ≤ v₀ ^ 2 / (γ * f s) :=
        div_le_div₀ (sq_nonneg v₀) (sq_le_sq' (by linarith) hvv₀)
          (mul_pos hγ (hf.base.pos s hs_oc)) (mul_le_mul_of_nonneg_left hf_ge hγ.le)
      have h_fac_le : ell f lam γ ρ - limitMMap D f lam γ v ρ ≤
          1 + max 1 (ell f lam γ (sM f lam)) := by
        linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
          (s := ρ)).1, le_max_right (1 : ℝ) (ell f lam γ (sM f lam)),
          le_max_left (1 : ℝ) (ell f lam γ (sM f lam))]
      calc g ρ ≤ |g ρ| := le_abs_self _
        _ = (v ^ 2 / (γ * f ρ)) * |ell f lam γ ρ - limitMMap D f lam γ v ρ| := by
            dsimp [g]
            rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg v)
              (mul_pos hγ (hf.base.pos ρ hρ_oc)).le)]
        _ ≤ (v₀ ^ 2 / (γ * f s)) * (1 + max 1 (ell f lam γ (sM f lam))) := by
            refine mul_le_mul h_coef (abs_le.mpr ⟨?_, h_fac_le⟩) (abs_nonneg _)
              (div_nonneg (sq_nonneg v₀) (mul_pos hγ (hf.base.pos s hs_oc)).le)
            linarith [(limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
              (s := ρ)).2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
              le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - x) K] at h_le_K
  linarith

end ContinuityHelpers

/-! ## 1. Right- and Left-Continuity in $v$ and Theorem 3.5 -/

section WaveSpeedContinuity

/-- Right-continuity of $v \mapsto \mathfrak{M}_v(s)$ at every $v_0 > 0$. -/
theorem limitMMap_v_tendsto_nhdsGT {D f : ℝ → ℝ} {a b κ lam γ v₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₀ : 0 < v₀) {s : ℝ} (hs : s ∈ Icc (sMinusInf f lam) 1) :
    Tendsto (fun v ↦ limitMMap D f lam γ v s) (𝓝[>] v₀) (𝓝 (limitMMap D f lam γ v₀ s)) := by
  let M_hi : ℝ → ℝ := fun r ↦ sInf ((fun v ↦ limitMMap D f lam γ v r) '' Ioo v₀ (v₀ + 1))
  have hlim_hi : ∀ r ∈ Icc (sMinusInf f lam) 1,
      limitMMap D f lam γ v₀ r ≤ M_hi r ∧ M_hi r ∈ Ico (0 : ℝ) 1 ∧
        Tendsto (fun v ↦ limitMMap D f lam γ v r) (𝓝[>] v₀) (𝓝 (M_hi r)) := fun r hr ↦ by
    have ht := tendsto_nhdsGT_of_monotone (F := fun v ↦ limitMMap D f lam γ v r) (v₀ := v₀)
      (C := limitMMap D f lam γ v₀ r)
      (fun v₁ v₂ h₁ h₁₂ _ ↦ limitMMap_v_mono hD hf hreg (hv₀.trans h₁) h₁₂ hr)
      fun v hv ↦ limitMMap_v_mono hD hf hreg hv₀ hv.1.le hr
    have hlt1 : M_hi r < 1 :=
      (ht.2.1 (v₀ + 1 / 2) ⟨by linarith, by linarith⟩).trans_lt limitMMap_mem_Ico.2
    exact ⟨ht.1, ⟨limitMMap_mem_Ico.1.trans ht.1, hlt1⟩, ht.2.2⟩
  suffices h_eq : M_hi s = limitMMap D f lam γ v₀ s from h_eq ▸ (hlim_hi s hs).2.2
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
  · refine le_antisymm ?_ (hlim_hi 1 hs).1
    have h_v : v₀ + 1 / 2 ∈ Ioo v₀ (v₀ + 1) := ⟨by linarith, by linarith⟩
    have hb1 : BddBelow ((fun v ↦ limitMMap D f lam γ v 1) '' Ioo v₀ (v₀ + 1)) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact limitMMap_mem_Ico.1⟩
    have hle := csInf_le hb1 ⟨v₀ + 1 / 2, h_v, rfl⟩
    dsimp only at hle
    rwa [limitMMap_one hD hf hreg (by linarith), ← limitMMap_one hD hf hreg hv₀] at hle
  by_contra hne
  have hM_gt0 : 0 < M_hi s :=
    limitMMap_mem_Ico.1.trans_lt (lt_of_le_of_ne (hlim_hi s hs).1 (Ne.symm hne))
  let v_seq : ℕ → ℝ := fun n ↦ v₀ + ((n : ℝ) + 2)⁻¹
  have hv_pos : ∀ n, 0 < v_seq n := fun n ↦ by dsimp [v_seq]; positivity
  have hv_oo : ∀ n, v_seq n ∈ Ioo v₀ (v₀ + 1) := fun n ↦ ⟨by
    dsimp [v_seq]; exact lt_add_of_pos_right v₀ (by positivity), by
    dsimp [v_seq]
    have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith⟩
  have hv_lim_gt : Tendsto v_seq atTop (𝓝[>] v₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      dsimp only [v_seq]
      simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := v₀)).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)),
      Eventually.of_forall fun n ↦ (hv_oo n).1⟩
  have hM_ev_pos : ∀ r ∈ Ico s 1, ∀ᶠ n in atTop, 0 < limitMMap D f lam γ (v_seq n) r :=
    fun r hr ↦ Eventually.of_forall fun n ↦ by
      have hpos_s : 0 < limitMMap D f lam γ (v_seq n) s := by
        have hb_s : BddBelow ((fun v ↦ limitMMap D f lam γ v s) '' Ioo v₀ (v₀ + 1)) :=
          ⟨0, by rintro _ ⟨v, _, rfl⟩; exact limitMMap_mem_Ico.1⟩
        have hle := csInf_le hb_s ⟨v_seq n, hv_oo n, rfl⟩
        exact hM_gt0.trans_le hle
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · exact hpos_s
      · exact limitMMap_pos_upward hD hf hreg (hv_pos n) hs.1 hr.1 hr.2 hpos_s
  have hM_one : M_hi 1 = 0 := by
    have h_ev := (hlim_hi 1 ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩).2.2.comp hv_lim_gt
    exact tendsto_nhds_unique h_ev (tendsto_const_nhds.congr fun n ↦
      (limitMMap_one hD hf hreg (hv_pos n)).symm)
  obtain ⟨hcont, hode⟩ := sub_ode_of_seq_limit hD hf hreg ⟨hs.1, hs_lt1⟩ hv_pos
    (hv_lim_gt.mono_right nhdsWithin_le_nhds)
    (fun r hr ↦ (hlim_hi r ⟨hs.1.trans hr.1, hr.2⟩).2.1) hM_one
    (fun r hr ↦ (hlim_hi r ⟨hs.1.trans hr.1, hr.2⟩).2.2.comp hv_lim_gt) hM_ev_pos
  have hle_v0 := sub_ode_le_limitMMap hD hf hreg hv₀ ⟨hs.1, hs_lt1⟩ hcont
    (fun r hr ↦ (hlim_hi r ⟨hs.1.trans hr.1, hr.2⟩).2.1) hM_one hode s ⟨le_rfl, hs_lt1.le⟩
  exact hne (le_antisymm hle_v0 (hlim_hi s hs).1)

/-- Left-continuity of $v \mapsto \mathfrak{M}_v(s)$ at every $v_0 > 0$. -/
theorem limitMMap_v_tendsto_nhdsLT {D f : ℝ → ℝ} {a b κ lam γ v₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv₀ : 0 < v₀) {s : ℝ} (hs : s ∈ Icc (sMinusInf f lam) 1) :
    Tendsto (fun v ↦ limitMMap D f lam γ v s) (𝓝[<] v₀) (𝓝 (limitMMap D f lam γ v₀ s)) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
  · rw [limitMMap_one hD hf hreg hv₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv₀] with v hv
    exact (limitMMap_one hD hf hreg hv.1).symm
  rcases eq_or_lt_of_le (limitMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v₀)
      (s := s)).1 with h0 | hm_pos_s
  · rw [← h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv₀] with v hv
    exact (le_antisymm ((limitMMap_v_mono hD hf hreg hv.1 hv.2.le hs).trans_eq h0.symm)
      limitMMap_mem_Ico.1).symm
  let M_lo : ℝ → ℝ := fun r ↦ sSup ((fun v ↦ limitMMap D f lam γ v r) '' Ioo (v₀ / 2) v₀)
  have hlim_lo : ∀ r ∈ Icc (sMinusInf f lam) 1,
      M_lo r ≤ limitMMap D f lam γ v₀ r ∧ M_lo r ∈ Ico (0 : ℝ) 1 ∧
        Tendsto (fun v ↦ limitMMap D f lam γ v r) (𝓝[<] v₀) (𝓝 (M_lo r)) := fun r hr ↦ by
    have ht := tendsto_nhdsLT_of_monotone (F := fun v ↦ limitMMap D f lam γ v r) hv₀
      (fun v₁ v₂ h₁ h₁₂ _ ↦ limitMMap_v_mono hD hf hreg (by linarith) h₁₂ hr)
      fun v hv ↦ limitMMap_v_mono hD hf hreg (by linarith [hv.1]) hv.2.le hr
    have hnn : 0 ≤ M_lo r :=
      limitMMap_mem_Ico.1.trans (ht.2.1 (3 * v₀ / 4) ⟨by linarith, by linarith⟩)
    exact ⟨ht.1, ⟨hnn, ht.1.trans_lt limitMMap_mem_Ico.2⟩, ht.2.2⟩
  suffices h_eq : M_lo s = limitMMap D f lam γ v₀ s from h_eq ▸ (hlim_lo s hs).2.2
  let v_seq : ℕ → ℝ := fun n ↦ v₀ * (1 - ((n : ℝ) + 3)⁻¹)
  have hv_oo : ∀ n : ℕ, v_seq n ∈ Ioo (v₀ / 2) v₀ := fun n ↦ by
    have h1 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ((n : ℝ) + 3)⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
    have h3 : 0 < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
    exact ⟨by dsimp [v_seq]; nlinarith, by dsimp [v_seq]; nlinarith⟩
  have hv_pos : ∀ n : ℕ, 0 < v_seq n := fun n ↦ (by linarith : 0 < v₀ / 2).trans (hv_oo n).1
  have hv_lim_lt : Tendsto v_seq atTop (𝓝[<] v₀) := tendsto_nhdsWithin_iff.mpr ⟨by
    dsimp only [v_seq]
    simpa only [Function.comp_def, sub_zero, mul_one] using (tendsto_const_nhds (x := v₀)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (3 : ℝ)
          tendsto_natCast_atTop_atTop))),
    Eventually.of_forall fun n ↦ (hv_oo n).2⟩
  have hM_one : M_lo 1 = 0 := by
    have h_ev := (hlim_lo 1 ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩).2.2.comp hv_lim_lt
    exact tendsto_nhds_unique h_ev (tendsto_const_nhds.congr fun n ↦
      (limitMMap_one hD hf hreg (hv_pos n)).symm)
  let v_star := v₀ / 2
  have hv_star_pos : 0 < v_star := by positivity
  obtain ⟨s_lo, hs_lo_oo, hlb_star⟩ := limitMMap_lower_bound hD hf hreg hv_star_pos
  let s_hi := max s s_lo
  have hs_hi_oo : s_hi ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨lt_max_of_lt_right hs_lo_oo.1, max_lt hs_lt1 hs_lo_oo.2⟩
  have hstar_pos : ∀ ρ ∈ Ioo s_hi 1, 0 < limitMMap D f lam γ v_star ρ := fun ρ hρ ↦ by
    have hρ_01 : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_hi_oo.1.trans hρ.1), hρ.2⟩
    exact (lowerMMap_mem_Ioo hD hf.base hγ hv_star_pos hρ_01).1.trans_le
      (hlb_star ρ ⟨(le_max_right s s_lo).trans hρ.1.le, hρ.2⟩).2
  have hM_hi_pos : ∀ ρ ∈ Ioo s_hi 1, limitMMap D f lam γ v_star ρ ≤ M_lo ρ := fun ρ hρ ↦ by
    have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hs_hi_oo.1.le.trans hρ.1.le, hρ.2.le⟩
    have h1 := limitMMap_v_mono hD hf hreg hv_star_pos (hv_oo 0).1.le hρ_si
    exact h1.trans (le_csSup ⟨1, by rintro _ ⟨v, _, rfl⟩; exact limitMMap_mem_Ico.2.le⟩
      ⟨v_seq 0, hv_oo 0, rfl⟩)
  let Z_pos : Set ℝ := {r ∈ Icc s 1 | ∀ ρ ∈ Ioo r 1, 0 < M_lo ρ}
  have hs_hi_Z : s_hi ∈ Z_pos := ⟨⟨le_max_left s s_lo, hs_hi_oo.2.le⟩,
    fun ρ hρ ↦ (hstar_pos ρ hρ).trans_le (hM_hi_pos ρ hρ)⟩
  let s_a := sInf Z_pos
  have hZ_bdd : BddBelow Z_pos := ⟨s, fun _ h ↦ h.1.1⟩
  have hs_a_ge : s ≤ s_a := le_csInf ⟨s_hi, hs_hi_Z⟩ fun _ h ↦ h.1.1
  have hs_a_le : s_a ≤ s_hi := csInf_le hZ_bdd hs_hi_Z
  have hs_a_co : s_a ∈ Ico s 1 := ⟨hs_a_ge, hs_a_le.trans_lt hs_hi_oo.2⟩
  have hM_a_pos : ∀ ρ ∈ Ioo s_a 1, 0 < M_lo ρ := fun ρ hρ ↦ by
    obtain ⟨u, hu_Z, hu_lt⟩ := (csInf_lt_iff hZ_bdd ⟨s_hi, hs_hi_Z⟩).mp hρ.1
    exact hu_Z.2 ρ ⟨hu_lt, hρ.2⟩
  have hM_eq_above : ∀ r ∈ Ioo s_a 1, M_lo r = limitMMap D f lam γ v₀ r := by
    intro r hr
    have hr_co : r ∈ Ico (sMinusInf f lam) 1 := ⟨hs.1.trans (hs_a_ge.trans hr.1.le), hr.2⟩
    have hr_si : r ∈ Icc (sMinusInf f lam) 1 := ⟨hr_co.1, hr.2.le⟩
    have hM_ev : ∀ ρ ∈ Ico r 1, ∀ᶠ n in atTop, 0 < limitMMap D f lam γ (v_seq n) ρ := by
      intro ρ hρ
      have hM_r_lim : Tendsto (fun n ↦ limitMMap D f lam γ (v_seq n) r) atTop (𝓝 (M_lo r)) :=
        (hlim_lo r hr_si).2.2.comp hv_lim_lt
      filter_upwards [hM_r_lim.eventually (Ioi_mem_nhds (hM_a_pos r hr))] with n hn_pos
      rcases eq_or_lt_of_le hρ.1 with rfl | hgt
      · exact hn_pos
      · exact limitMMap_pos_upward hD hf hreg (hv_pos n) hr_co.1 hρ.1 hρ.2 hn_pos
    obtain ⟨hcont_r, hode_r⟩ := sub_ode_of_seq_limit hD hf hreg hr_co hv_pos
      (hv_lim_lt.mono_right nhdsWithin_le_nhds)
      (fun ρ hρ ↦ (hlim_lo ρ ⟨hr_co.1.trans hρ.1, hρ.2⟩).2.1) hM_one
      (fun ρ hρ ↦ (hlim_lo ρ ⟨hr_co.1.trans hρ.1, hρ.2⟩).2.2.comp hv_lim_lt) hM_ev
    have hint_r : IntegrableOn (fun ρ ↦ (f ρ * M_lo ρ)⁻¹) (Ioo r 1) := by
      have hint_star_hi : IntegrableOn (fun ρ ↦ (f ρ * limitMMap D f lam γ v_star ρ)⁻¹)
          (Ioo s_hi 1) := limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv_star_pos hs_hi_oo
        ((lowerMMap_mem_Ioo hD hf.base hγ hv_star_pos
          ⟨hf.sMinusInf_mem_Ioo.1.trans hs_hi_oo.1, hs_hi_oo.2⟩).1.trans_le
          (hlb_star s_hi ⟨le_max_right s s_lo, hs_hi_oo.2⟩).2)
      let φ : ℝ → ℝ := fun ρ ↦ (f ρ * M_lo ρ)⁻¹
      have hφ_cont_on : ∀ t ∈ Ico r 1, ContinuousOn φ (Icc r t) := fun t ht ↦
        ContinuousOn.inv₀ ((hf.base.continuousOn.mono fun ρ (hρ : ρ ∈ Icc r t) ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans_le (hr_co.1.trans hρ.1)).le, hρ.2.trans_lt ht.2 |>.le⟩).mul
          (hcont_r.mono (Icc_subset_Icc_right ht.2.le))) fun ρ hρ ↦ by
            have hρ_oo : ρ ∈ Ioo s_a 1 := ⟨hr.1.trans_le hρ.1, hρ.2.trans_lt ht.2⟩
            exact (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans_le
              (hr_co.1.trans hρ.1), (hρ.2.trans_lt ht.2).le⟩) (hM_a_pos ρ hρ_oo)).ne'
      have hφ_cont_Ioo : ContinuousOn φ (Ioo r 1) := ContinuousOn.inv₀
        ((hf.base.continuousOn.mono fun ρ (hρ : ρ ∈ Ioo r 1) ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hr_co.1.trans_lt hρ.1)).le, hρ.2.le⟩).mul
          (hcont_r.mono Ioo_subset_Icc_self)) fun ρ (hρ : ρ ∈ Ioo r 1) ↦
            (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hr_co.1.trans_lt hρ.1),
              hρ.2.le⟩) (hM_a_pos ρ ⟨hr.1.trans hρ.1, hρ.2⟩)).ne'
      have hint_hi : IntegrableOn φ (Ioo (max r s_hi) 1) := by
        have hsub_hi : Ioo (max r s_hi) 1 ⊆ Ioo s_hi 1 := Ioo_subset_Ioo_left (le_max_right _ _)
        refine (hint_star_hi.mono_set hsub_hi).mono'
          ((hφ_cont_Ioo.mono (Ioo_subset_Ioo_left (le_max_left _ _))).aestronglyMeasurable
            measurableSet_Ioo)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_)
        have hρ_hi : ρ ∈ Ioo s_hi 1 := hsub_hi hρ
        have hρ_01 : ρ ∈ Ioo (0 : ℝ) 1 :=
          ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_hi_oo.1.trans hρ_hi.1), hρ_hi.2⟩
        have hf_pos := hf.base.pos ρ (Ioo_subset_Ioc_self hρ_01)
        have hm_pos := hstar_pos ρ hρ_hi
        have hm_le : limitMMap D f lam γ v_star ρ ≤ M_lo ρ := hM_hi_pos ρ hρ_hi
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hf_pos.le
          (hm_pos.trans_le hm_le).le))]
        exact inv_anti₀ (mul_pos hf_pos hm_pos) (mul_le_mul_of_nonneg_left hm_le hf_pos.le)
      rcases le_or_gt r s_hi with h_r_hi | h_hi_r
      · have hint_oc_hi : IntegrableOn φ (Ioc (max r s_hi) 1) :=
          hint_hi.congr_set_ae Ioo_ae_eq_Ioc.symm
        rw [max_eq_right h_r_hi] at hint_oc_hi
        have hint_left : IntegrableOn φ (Ioc r s_hi) :=
          ((hφ_cont_on s_hi ⟨h_r_hi, hs_hi_oo.2⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        exact ((Ioc_union_Ioc_eq_Ioc h_r_hi hs_hi_oo.2.le).symm ▸
          hint_left.union hint_oc_hi).mono_set Ioo_subset_Ioc_self
      · simpa only [max_eq_left h_hi_r.le] using hint_hi
    have heq_r := limitMMap_eq_of_sub_ode_integrable hD hf hreg hv₀ hr_co hcont_r
      (fun ρ hρ ↦ (hlim_lo ρ ⟨hr_co.1.trans hρ.1, hρ.2⟩).2.1)
      (fun ρ hρ ↦ hM_a_pos ρ ⟨hr.1.trans hρ.1, hρ.2⟩) hM_one hode_r hint_r
    exact heq_r ⟨le_rfl, hr.2.le⟩
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2⟩
  let K : ℝ := (v₀ ^ 2 / (γ * f s)) * (1 + max 1 (ell f lam γ (sM f lam)))
  have hK_pos : 0 < K := mul_pos (div_pos (sq_pos_of_pos hv₀) (mul_pos hγ (hf.base.pos s hs_oc)))
    (lt_add_of_pos_of_le zero_lt_one (zero_le_one.trans (le_max_left (1 : ℝ) _)))
  have hs_a_si : s_a ∈ Ico (sMinusInf f lam) 1 := ⟨hs.1.trans hs_a_ge, hs_a_co.2⟩
  have hm_a_v0_pos : 0 < limitMMap D f lam γ v₀ s_a := by
    rcases eq_or_lt_of_le hs_a_ge with h_eq | hgt
    · rw [← h_eq]; exact hm_pos_s
    · exact limitMMap_pos_upward hD hf hreg hv₀ hs.1 hgt.le hs_a_co.2 hm_pos_s
  let φ_a := phiFunc D (limitMMap D f lam γ v₀ s_a)
  have hφ_a_pos : 0 < φ_a := phiFunc_zero D ▸
    hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hm_a_v0_pos
  have hΦ_cont_v0 : ContinuousOn (fun ρ ↦ phiFunc D (limitMMap D f lam γ v₀ ρ))
      (Icc (sMinusInf f lam) 1) :=
    hD.continuousOn_phiFunc.comp (limitMMap_continuousOn hD hf hreg hv₀)
      fun _ _ ↦ limitMMap_mem_Ico
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hΦ_cont_v0 s_a ⟨hs_a_si.1, hs_a_si.2.le⟩).tendsto
      (Ioi_mem_nhds (by linarith : 3 * φ_a / 4 < φ_a)))
  have h_pos_from_lower : ∀ (x r₀ : ℝ) (hsx : s ≤ x) (hx_lt : x < r₀) (hr₀_a : s_a < r₀)
      (hr₀_1 : r₀ < 1) (hK_bd : K * (r₀ - x) ≤ φ_a / 4)
      (hr₀_thr : 3 * φ_a / 4 < phiFunc D (limitMMap D f lam γ v₀ r₀)),
      ∀ ρ ∈ Ico x r₀, φ_a / 2 ≤ phiFunc D (M_lo ρ) := by
    intro x r₀ hsx hx_lt hr₀_a hr₀_1 hK_bd hr₀_thr ρ hρ
    have hr₀_eq : M_lo r₀ = limitMMap D f lam γ v₀ r₀ := hM_eq_above r₀ ⟨hr₀_a, hr₀_1⟩
    have hlim_r₀ : Tendsto (fun n ↦ phiFunc D (limitMMap D f lam γ (v_seq n) r₀)) atTop
        (𝓝 (phiFunc D (limitMMap D f lam γ v₀ r₀))) :=
      (hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hr₀_eq ▸ (hlim_lo r₀ ⟨hs.1.trans (hs_a_ge.trans hr₀_a.le), hr₀_1.le⟩).2.2.comp
            hv_lim_lt)
          (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
    have h_ev_ρ : ∀ᶠ n in atTop, φ_a / 2 ≤ phiFunc D (limitMMap D f lam γ (v_seq n) ρ) := by
      filter_upwards [hlim_r₀.eventually (Ioi_mem_nhds hr₀_thr)] with n hn_r₀
      have hpos_ρ : 0 < limitMMap D f lam γ (v_seq n) ρ := by
        by_contra hnot; push Not at hnot
        have hm_ρ0 : limitMMap D f lam γ (v_seq n) ρ = 0 :=
          le_antisymm hnot limitMMap_mem_Ico.1
        let Z_hit : Set ℝ := {t ∈ Icc ρ r₀ | limitMMap D f lam γ (v_seq n) t = 0}
        have hsub_ρ : Icc ρ r₀ ⊆ Icc (sMinusInf f lam) 1 :=
          fun t ht ↦ ⟨hs.1.trans (hsx.trans (hρ.1.trans ht.1)), ht.2.trans hr₀_1.le⟩
        have hZ_cl : IsClosed Z_hit := by
          convert ((limitMMap_continuousOn hD hf hreg (hv_pos n)).mono
            hsub_ρ).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0))
            using 1
          ext t; simp [Z_hit]
        let t_hit := sSup Z_hit
        have ht_hit_Z : t_hit ∈ Z_hit :=
          hZ_cl.csSup_mem ⟨ρ, ⟨le_rfl, hρ.2.le⟩, hm_ρ0⟩ ⟨r₀, fun _ h ↦ h.1.2⟩
        have ht_hit_lt : t_hit < r₀ := lt_of_le_of_ne ht_hit_Z.1.2 fun h ↦ by
          have hr₀_0 : limitMMap D f lam γ (v_seq n) r₀ = 0 := h ▸ ht_hit_Z.2
          rw [hr₀_0, phiFunc_zero] at hn_r₀; linarith
        have hpos_hit : ∀ t ∈ Ioo t_hit r₀, 0 < limitMMap D f lam γ (v_seq n) t := fun t ht ↦ by
          have hne : limitMMap D f lam γ (v_seq n) t ≠ 0 := fun h0 ↦
            (le_csSup ⟨r₀, fun _ (q : _ ∈ Z_hit) ↦ q.1.2⟩
              ⟨⟨ht_hit_Z.1.1.trans ht.1.le, ht.2.le⟩, h0⟩).not_gt ht.1
          exact lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
        have h_lip := limitMMap_phi_sub_le_const_mul hD hf hreg (hv_pos n) (hv_oo n).2.le
          ⟨hs.1, hs_lt1⟩ ht_hit_lt.le (hsx.trans (hρ.1.trans ht_hit_Z.1.1)) hr₀_1 hpos_hit
        rw [ht_hit_Z.2, phiFunc_zero, sub_zero] at h_lip
        have h_step_le : r₀ - t_hit ≤ r₀ - x := by linarith [hρ.1, ht_hit_Z.1.1]
        have h_mul := mul_le_mul_of_nonneg_left h_step_le hK_pos.le
        linarith
      have hpos_on : ∀ t ∈ Ioo ρ r₀, 0 < limitMMap D f lam γ (v_seq n) t := fun t ht ↦
        limitMMap_pos_upward hD hf hreg (hv_pos n) (hs.1.trans (hsx.trans hρ.1)) ht.1.le
          (ht.2.trans hr₀_1) hpos_ρ
      have h_lip := limitMMap_phi_sub_le_const_mul hD hf hreg (hv_pos n) (hv_oo n).2.le
        ⟨hs.1, hs_lt1⟩ hρ.2.le (hsx.trans hρ.1) hr₀_1 hpos_on
      have h_step_le : r₀ - ρ ≤ r₀ - x := by linarith [hρ.1]
      have h_mul := mul_le_mul_of_nonneg_left h_step_le hK_pos.le
      linarith
    have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 :=
      ⟨hs.1.trans (hsx.trans hρ.1), hρ.2.le.trans hr₀_1.le⟩
    have hlim_ρ : Tendsto (fun n ↦ phiFunc D (limitMMap D f lam γ (v_seq n) ρ)) atTop
        (𝓝 (phiFunc D (M_lo ρ))) :=
      (hD.continuousOn_phiFunc _ (hlim_lo ρ hρ_si).2.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hlim_lo ρ hρ_si).2.2.comp hv_lim_lt) (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
    exact ge_of_tendsto hlim_ρ h_ev_ρ
  have hs_a_eq : s_a = s := by
    refine le_antisymm ?_ hs_a_ge
    by_contra hgt; push Not at hgt
    let d := min ((1 - s_a) / 2) (min (δ₁ / 2) (φ_a / (8 * K)))
    have hd_pos : 0 < d :=
      lt_min (half_pos (sub_pos.mpr hs_a_co.2)) (lt_min (half_pos hδ₁_pos) (by positivity))
    let r₀ := s_a + d
    have hr₀_a : s_a < r₀ := lt_add_of_pos_right s_a hd_pos
    have hr₀_1 : r₀ < 1 := by
      have : d ≤ (1 - s_a) / 2 := min_le_left _ _
      dsimp [r₀]; linarith [hs_a_co.2]
    have hr₀_thr : 3 * φ_a / 4 < phiFunc D (limitMMap D f lam γ v₀ r₀) := by
      refine hball₁ ⟨Metric.mem_ball.mpr ?_, ⟨hs_a_si.1.trans hr₀_a.le, hr₀_1.le⟩⟩
      rw [Real.dist_eq, show r₀ - s_a = d by dsimp [r₀]; ring, abs_of_pos hd_pos]
      exact (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
    let x := max s (s_a - φ_a / (8 * K))
    have hx_lt_sa : x < s_a := max_lt hgt (sub_lt_self s_a (by positivity))
    have hK_bd : K * (r₀ - x) ≤ φ_a / 4 := by
      have hr₀_le : r₀ - s_a ≤ φ_a / (8 * K) :=
        (min_le_right _ _ |>.trans (min_le_right _ _)).trans_eq' (by dsimp [r₀]; ring)
      have hs_x_le : s_a - x ≤ φ_a / (8 * K) := by
        have := le_max_right s (s_a - φ_a / (8 * K))
        dsimp [x]; linarith
      calc K * (r₀ - x) = K * ((r₀ - s_a) + (s_a - x)) := by ring
        _ ≤ K * (φ_a / (8 * K) + φ_a / (8 * K)) := mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
        _ = φ_a / 4 := by field_simp [hK_pos.ne']; ring
    have hx_Z : x ∈ Z_pos := ⟨⟨le_max_left _ _, (hx_lt_sa.trans hs_a_co.2).le⟩, fun ρ hρ ↦ by
      rcases lt_or_ge ρ r₀ with h_lt | h_ge
      · have hφ_ge := h_pos_from_lower x r₀ (le_max_left _ _) (hx_lt_sa.trans hr₀_a) hr₀_a hr₀_1
          hK_bd hr₀_thr ρ ⟨hρ.1.le, h_lt⟩
        have hρ_si : ρ ∈ Icc (sMinusInf f lam) 1 :=
          ⟨hs.1.trans ((le_max_left _ _).trans hρ.1.le), hρ.2.le⟩
        have hlt : phiFunc D 0 < phiFunc D (M_lo ρ) := by rw [phiFunc_zero]; linarith
        exact (hD.strictMonoOn_phiFunc.lt_iff_lt ⟨le_rfl, zero_lt_one⟩
          (hlim_lo ρ hρ_si).2.1).mp hlt
      · rcases eq_or_lt_of_le h_ge with rfl | h_gt
        · rw [hM_eq_above r₀ ⟨hr₀_a, hr₀_1⟩]
          exact limitMMap_pos_upward hD hf hreg hv₀ hs.1 (hs_a_ge.trans hr₀_a.le) hr₀_1
            hm_pos_s
        · exact hM_a_pos ρ ⟨hr₀_a.trans h_gt, hρ.2⟩⟩
    exact (csInf_le hZ_bdd hx_Z).not_gt hx_lt_sa
  have hΦ_le : phiFunc D (limitMMap D f lam γ v₀ s) ≤ phiFunc D (M_lo s) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hΦ_cont_v0 s ⟨hs.1, hs.2⟩).tendsto
        (Ioi_mem_nhds (by linarith : phiFunc D (limitMMap D f lam γ v₀ s) - ε / 2 <
          phiFunc D (limitMMap D f lam γ v₀ s))))
    let d := min ((1 - s) / 2) (min (min (δ₁ / 2) (δ₂ / 2)) (min (φ_a / (4 * K)) (ε / (2 * K))))
    have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr hs_lt1))
      (lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
        (lt_min (by positivity) (by positivity)))
    let r₀ := s + d
    have hr₀_s : s < r₀ := lt_add_of_pos_right s hd_pos
    have hr₀_1 : r₀ < 1 := by
      have : d ≤ (1 - s) / 2 := min_le_left _ _
      dsimp [r₀]; linarith [hs_lt1]
    have hr₀_thr₁ : 3 * φ_a / 4 < phiFunc D (limitMMap D f lam γ v₀ r₀) := by
      refine hball₁ ⟨Metric.mem_ball.mpr ?_, ⟨hs.1.trans hr₀_s.le, hr₀_1.le⟩⟩
      rw [Real.dist_eq, hs_a_eq, show r₀ - s = d by dsimp [r₀]; ring, abs_of_pos hd_pos]
      exact ((min_le_right _ _ |>.trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt
        (half_lt_self hδ₁_pos)
    have hr₀_thr₂ : phiFunc D (limitMMap D f lam γ v₀ s) - ε / 2 <
        phiFunc D (limitMMap D f lam γ v₀ r₀) := by
      refine hball₂ ⟨Metric.mem_ball.mpr ?_, ⟨hs.1.trans hr₀_s.le, hr₀_1.le⟩⟩
      rw [Real.dist_eq, show r₀ - s = d by dsimp [r₀]; ring, abs_of_pos hd_pos]
      exact ((min_le_right _ _ |>.trans (min_le_left _ _)).trans (min_le_right _ _)).trans_lt
        (half_lt_self hδ₂_pos)
    have hK_bd₁ : K * (r₀ - s) ≤ φ_a / 4 := by
      have hd_le : r₀ - s ≤ φ_a / (4 * K) :=
        ((min_le_right _ _ |>.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_eq'
          (by dsimp [r₀]; ring)
      calc K * (r₀ - s) ≤ K * (φ_a / (4 * K)) := mul_le_mul_of_nonneg_left hd_le hK_pos.le
        _ = φ_a / 4 := by field_simp [hK_pos.ne']
    have hK_bd₂ : K * (r₀ - s) ≤ ε / 2 := by
      have hd_le : r₀ - s ≤ ε / (2 * K) :=
        ((min_le_right _ _ |>.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_eq'
          (by dsimp [r₀]; ring)
      calc K * (r₀ - s) ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hd_le hK_pos.le
        _ = ε / 2 := by field_simp [hK_pos.ne']
    have hr₀_a : s_a < r₀ := hs_a_eq ▸ hr₀_s
    have hr₀_eq : M_lo r₀ = limitMMap D f lam γ v₀ r₀ := hM_eq_above r₀ ⟨hr₀_a, hr₀_1⟩
    have h_s_ge : φ_a / 2 ≤ phiFunc D (M_lo s) :=
      h_pos_from_lower s r₀ le_rfl hr₀_s hr₀_a hr₀_1 hK_bd₁ hr₀_thr₁ s ⟨le_rfl, hr₀_s⟩
    have hlim_r₀ : Tendsto (fun n ↦ phiFunc D (limitMMap D f lam γ (v_seq n) r₀)) atTop
        (𝓝 (phiFunc D (limitMMap D f lam γ v₀ r₀))) :=
      (hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hr₀_eq ▸ (hlim_lo r₀ ⟨hs.1.trans hr₀_s.le, hr₀_1.le⟩).2.2.comp hv_lim_lt)
          (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
    have hlim_s : Tendsto (fun n ↦ phiFunc D (limitMMap D f lam γ (v_seq n) s)) atTop
        (𝓝 (phiFunc D (M_lo s))) :=
      (hD.continuousOn_phiFunc _ (hlim_lo s hs).2.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hlim_lo s hs).2.2.comp hv_lim_lt) (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
    have h_ev_diff : ∀ᶠ n in atTop,
        phiFunc D (limitMMap D f lam γ (v_seq n) r₀) -
          phiFunc D (limitMMap D f lam γ (v_seq n) s) ≤ ε / 2 := by
      filter_upwards [hlim_s.eventually
        (Ioi_mem_nhds (by linarith [h_s_ge] : φ_a / 4 < phiFunc D (M_lo s)))] with n hn_s
      have hpos_sn : 0 < limitMMap D f lam γ (v_seq n) s := by
        have hlt : phiFunc D 0 < phiFunc D (limitMMap D f lam γ (v_seq n) s) := by
          rw [phiFunc_zero]; linarith
        exact (hD.strictMonoOn_phiFunc.lt_iff_lt ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico).mp hlt
      have hpos_on : ∀ t ∈ Ioo s r₀, 0 < limitMMap D f lam γ (v_seq n) t := fun t ht ↦
        limitMMap_pos_upward hD hf hreg (hv_pos n) hs.1 ht.1.le (ht.2.trans hr₀_1) hpos_sn
      exact (limitMMap_phi_sub_le_const_mul hD hf hreg (hv_pos n) (hv_oo n).2.le
        ⟨hs.1, hs_lt1⟩ hr₀_s.le le_rfl hr₀_1 hpos_on).trans hK_bd₂
    have h_lim_diff := le_of_tendsto (hlim_r₀.sub hlim_s) h_ev_diff
    linarith
  exact le_antisymm (hlim_lo s hs).1
    ((hD.strictMonoOn_phiFunc.le_iff_le limitMMap_mem_Ico (hlim_lo s hs).2.1).mp hΦ_le)

/-- Continuity of $v \mapsto \mathfrak{M}_v(s)$ on $(0, \infty)$ for every
$s \in [s_{-\infty}, 1]$. -/
theorem limitMMap_v_continuousOn {D f : ℝ → ℝ} {a b κ lam γ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hs : s ∈ Icc (sMinusInf f lam) 1) :
    ContinuousOn (fun v ↦ limitMMap D f lam γ v s) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hv₀ ↦ continuousAt_iff_continuous_left'_right'.mpr
    ⟨limitMMap_v_tendsto_nhdsLT hD hf hreg hv₀ hs, limitMMap_v_tendsto_nhdsGT hD hf hreg hv₀ hs⟩

/-- Continuity, ordering, and asymptotic limits of `v ↦ limitMMap v s` for
$s \in [s_{-\infty}, 1)$: continuous on $(0, \infty)$, non-decreasing globally and strictly
increasing wherever `0 < limitMMap v₂ s`, tending to `0` as `v ↘ 0`, and tending to `1` as
`v → ∞` whenever `𝒢 > 0` on `(s_{-∞}, 1)`. -/
theorem theo_order {D f : ℝ → ℝ} {a b κ lam γ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    (∀ s ∈ Ico (sMinusInf f lam) 1,
      ContinuousOn (fun v ↦ limitMMap D f lam γ v s) (Ioi 0)) ∧
    (∀ s ∈ Icc (sMinusInf f lam) 1,
      MonotoneOn (fun v ↦ limitMMap D f lam γ v s) (Ioi 0)) ∧
    (∀ v₁ v₂ s : ℝ, 0 < v₁ → v₁ < v₂ → s ∈ Icc (sMinusInf f lam) 1 →
      0 < limitMMap D f lam γ v₂ s → limitMMap D f lam γ v₁ s < limitMMap D f lam γ v₂ s) ∧
    (∀ s ∈ Icc (sMinusInf f lam) 1,
      Tendsto (fun v ↦ limitMMap D f lam γ v s) (𝓝[>] 0) (𝓝 0)) ∧
    ((∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s) →
      ∀ s ∈ Ico (sMinusInf f lam) 1,
        Tendsto (fun v ↦ limitMMap D f lam γ v s) atTop (𝓝 1)) :=
  ⟨fun _ hs ↦ limitMMap_v_continuousOn hD hf hreg ⟨hs.1, hs.2.le⟩,
   fun _ hs _ hv₁ _ _ hv₁₂ ↦ limitMMap_v_mono hD hf hreg hv₁ hv₁₂ hs,
   fun _ _ _ hv₁ hv₁₂ hs hpos ↦ limitMMap_v_strictMono_of_pos hD hf hreg hv₁ hv₁₂ hs hpos,
   fun _ hs ↦ limitMMap_v_tendsto_zero hD hf hreg hs,
   fun hG_pos ↦ limitMMap_v_tendsto_one hD hf hreg hG_pos⟩

end WaveSpeedContinuity

end Papers.arxiv_2202_07748
