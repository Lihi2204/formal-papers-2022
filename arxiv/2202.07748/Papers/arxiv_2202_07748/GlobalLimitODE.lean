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

public import Papers.arxiv_2202_07748.OrbitIdentification

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Orbit Identification, Continuity, and ODE `(3.10)` for `limitMMap`

Global identification of `limitMMap` with a genuine interior phase-plane trajectory
`orbitMMap D f lam γ v (m₁, s₁)` converging forward in time to `(0, 1)`, global continuity on
`[s_{-∞}, 1]`, integral identity, and ODE `(3.10a)`--`(3.10b)` at all positivity points
(`ms.tex:768-773`) in Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.limitMMap_eq_orbitMMap`
* `Papers.arxiv_2202_07748.limitMMap_continuousOn`
* `Papers.arxiv_2202_07748.limitMMap_integral_eq`
* `Papers.arxiv_2202_07748.limitMMap_phi_hasDerivAt`
* `Papers.arxiv_2202_07748.limitMMap_hasDerivAt`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, proof `ms.tex:764-773`): extension of $\mathfrak{M}$ from
    $(\underline{s}, 1)$ to $[s_{-\infty}, 1]$ by identifying it with the unique interior orbit
    through $(\mathfrak{M}(s_1), s_1)$, global continuity, and `(3.10a)`--`(3.10b)` wherever
    $\mathfrak{M} > 0$.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section GlobalLimitODE

private lemma limitMMap_eq_zero_at_sMinusInf_of_tendsto {D f : ℝ → ℝ} {a b κ lam γ v s₁ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₁ : s₁ ∈ Ioo (sMinusInf f lam) 1)
    (hlim : Tendsto (limitMMap D f lam γ v) (𝓝[>] (sMinusInf f lam)) (𝓝 0)) :
    limitMMap D f lam γ v (sMinusInf f lam) = 0 := by
  by_contra hne
  have hpos_si : 0 < limitMMap D f lam γ v (sMinusInf f lam) :=
    lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let B : ℝ := (1 + max 1 (ell f lam γ (sM f lam))) / f (sMinusInf f lam)
  have hB_nn : 0 ≤ B := div_nonneg (by positivity)
    (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1, hf.sMinusInf_mem_Ioo_one.2.le⟩).le
  have hΦ_bound : ∀ r ∈ Ioo (sMinusInf f lam) s₁,
      phiFunc D (limitMMap D f lam γ v (sMinusInf f lam)) ≤
        phiFunc D (limitMMap D f lam γ v r) + (v ^ 2 / γ) * B * (r - sMinusInf f lam) := by
    intro r hr
    have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) 1,
        phiFunc D (epsMMap D f lam γ v ε (sMinusInf f lam)) ≤
          phiFunc D (epsMMap D f lam γ v ε r) + (v ^ 2 / γ) * B * (r - sMinusInf f lam) := by
      intro ε hε
      have hpos_ε : 0 < epsMMap D f lam γ v ε (sMinusInf f lam) :=
        hpos_si.trans_le (limitMMap_le_epsMMap hε)
      have hI₁ := epsMMap_integral_eq hD hf hreg hv hε ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩
        fun ρ hρ ↦ (epsMMap_pos_of_le hD hf hreg hv hε hpos_ε ⟨hρ.1.le, hρ.2.le⟩).1
      have hI₂ := epsMMap_integral_eq hD hf hreg hv hε ⟨hr.1.le, (hr.2.trans hs₁.2).le⟩
        fun ρ hρ ↦ (epsMMap_pos_of_le hD hf hreg hv hε hpos_ε
          ⟨(hr.1.trans hρ.1).le, hρ.2.le⟩).1
      let gε : ℝ → ℝ := fun ρ ↦ (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ
      have hsub_oc : Icc (sMinusInf f lam) 1 ⊆ Ioc 0 1 := fun ρ hρ ↦
        ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ.1, hρ.2⟩
      have hg_cont : ContinuousOn gε (Icc (sMinusInf f lam) 1) :=
        ((epsMMap_continuousOn hD hf hreg hv hε).sub ((hf.base.continuousOn_ell lam γ).mono
          hsub_oc)).div (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
            fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
      have hi1 : IntervalIntegrable gε volume (sMinusInf f lam) r :=
        (hg_cont.mono (by
          rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right (hr.2.trans hs₁.2).le))
          |>.intervalIntegrable
      have hi2 : IntervalIntegrable gε volume r 1 :=
        (hg_cont.mono (by
          rw [uIcc_of_le (hr.2.trans hs₁.2).le]; exact Icc_subset_Icc_left hr.1.le))
          |>.intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsub_eq : phiFunc D (epsMMap D f lam γ v ε (sMinusInf f lam)) -
          phiFunc D (epsMMap D f lam γ v ε r) = (v ^ 2 / γ) * ∫ ρ in sMinusInf f lam..r, gε ρ := by
        rw [hI₁, hI₂, ← hadj]; dsimp only [gε]; ring
      have hle_int : ∫ ρ in sMinusInf f lam..r, gε ρ ≤ B * (r - sMinusInf f lam) := by
        calc ∫ ρ in sMinusInf f lam..r, gε ρ
            ≤ ∫ _ in sMinusInf f lam..r, B := intervalIntegral.integral_mono_on hr.1.le hi1
              continuousOn_const.intervalIntegrable fun ρ hρ ↦ by
                have hρ_cc : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hρ.1, hρ.2.trans (hr.2.trans hs₁.2).le⟩
                have hρ_oc : ρ ∈ Ioc 0 1 := hsub_oc hρ_cc
                have hf_ge : f (sMinusInf f lam) ≤ f ρ := hf.base.monotoneOn
                  ⟨hf.sMinusInf_mem_Ioo.1.le, hf.sMinusInf_mem_Ioo_one.2.le⟩
                  ⟨hρ_oc.1.le, hρ_oc.2⟩ hρ.1
                have hell_nn : 0 ≤ ell f lam γ ρ := by
                  rcases eq_or_lt_of_le hρ_cc.1 with rfl | hgt
                  · rw [hf.ell_sMinusInf]
                  · exact (hf.ell_pos_on_Ioo hγ _ ⟨hgt, (hρ.2.trans_lt (hr.2.trans hs₁.2))⟩).le
                refine div_le_div₀ (by positivity) ?_
                  (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1, hf.sMinusInf_mem_Ioo_one.2.le⟩) hf_ge
                linarith [epsMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
                  (ε := ε) (s := ρ).2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
                  le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]
          _ = B * (r - sMinusInf f lam) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hΦ_diff : phiFunc D (epsMMap D f lam γ v ε (sMinusInf f lam)) -
          phiFunc D (epsMMap D f lam γ v ε r) ≤ (v ^ 2 / γ) * (B * (r - sMinusInf f lam)) := by
        rw [hsub_eq]; exact mul_le_mul_of_nonneg_left hle_int (div_nonneg (sq_nonneg v) hγ.le)
      linarith
    have hL : Tendsto (fun ε ↦ phiFunc D (epsMMap D f lam γ v ε (sMinusInf f lam))) (𝓝[>] 0)
        (𝓝 (phiFunc D (limitMMap D f lam γ v (sMinusInf f lam)))) :=
      (hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_epsMMap_limitMMap hD hf hreg hv ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩)
          (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))
    have hR : Tendsto (fun ε ↦ phiFunc D (epsMMap D f lam γ v ε r) +
        (v ^ 2 / γ) * B * (r - sMinusInf f lam)) (𝓝[>] 0)
        (𝓝 (phiFunc D (limitMMap D f lam γ v r) + (v ^ 2 / γ) * B * (r - sMinusInf f lam))) :=
      ((hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_epsMMap_limitMMap hD hf hreg hv ⟨hr.1.le, (hr.2.trans hs₁.2).le⟩)
          (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL hR
      (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hε_bound)
  have hRHS : Tendsto (fun r ↦ phiFunc D (limitMMap D f lam γ v r) +
      (v ^ 2 / γ) * B * (r - sMinusInf f lam)) (𝓝[>] (sMinusInf f lam)) (𝓝 0) := by
    have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
    rw [phiFunc_zero] at hΦ0
    have h1 := hΦ0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico))
    have h2 : Tendsto (fun r ↦ (v ^ 2 / γ) * B * (r - sMinusInf f lam))
        (𝓝[>] (sMinusInf f lam)) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ ↦ (v ^ 2 / γ) * B * (r - sMinusInf f lam))
          (𝓝[>] (sMinusInf f lam)) (𝓝 ((v ^ 2 / γ) * B * (sMinusInf f lam - sMinusInf f lam))) :=
        tendsto_const_nhds.mul ((continuousWithinAt_id.tendsto).sub_const (sMinusInf f lam))
      rwa [sub_self, mul_zero] at h
    simpa only [Function.comp_apply, add_zero] using h1.add h2
  have hle0 : phiFunc D (limitMMap D f lam γ v (sMinusInf f lam)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hRHS (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi (sMinusInf f lam)) (Iio_mem_nhds hs₁.1)) hΦ_bound)
  have hΦ_pos : 0 < phiFunc D (limitMMap D f lam γ v (sMinusInf f lam)) :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico hpos_si
  linarith

/-- Identification of `limitMMap` with a genuine interior phase-plane orbit `(m₁, s₁)` whose
forward trajectory stays in `phaseRect`, converges to `(0, 1)`, and matches `limitMMap`
pointwise on all of `[s_{-∞}, 1]`. -/
theorem limitMMap_eq_orbitMMap {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    ∃ s₁ ∈ Ioo (sMinusInf f lam) 1, ∃ m₁ ∈ Ioo 0 1,
      m₁ = limitMMap D f lam γ v s₁ ∧
      (Ici 0 ⊆ phaseOrbitDom D f lam γ v (m₁, s₁)) ∧
      Tendsto (phaseOrbit D f lam γ v (m₁, s₁)) atTop (𝓝 (0, 1)) ∧
      StrictMonoOn (fun τ ↦ (phaseOrbit D f lam γ v (m₁, s₁) τ).2)
        (phaseOrbitDom D f lam γ v (m₁, s₁)) ∧
      (∀ s ∈ Icc (sMinusInf f lam) 1,
        limitMMap D f lam γ v s = orbitMMap D f lam γ v (m₁, s₁) s) := by
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  let s₁ := (s_lo + 1) / 2
  have hs₁_gt : s_lo < s₁ := by dsimp [s₁]; linarith [hs_lo.2]
  have hs₁_oo : s₁ ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨hs_lo.1.trans hs₁_gt, by dsimp [s₁]; linarith [hs_lo.2]⟩
  have hm₁_pos : 0 < limitMMap D f lam γ v s₁ := by
    have h := hlb s₁ ⟨hs₁_gt.le, hs₁_oo.2⟩
    exact (lowerMMap_mem_Ioo hD hf.base (parameterRegime_iff.mp hreg).2.2.1 hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans hs₁_oo.1, hs₁_oo.2⟩).1.trans_le h.2
  have hm₁_oo : limitMMap D f lam γ v s₁ ∈ Ioo 0 1 := ⟨hm₁_pos, limitMMap_mem_Ico.2⟩
  have hpos_right : ∀ r ∈ Ioo s₁ 1, 0 < limitMMap D f lam γ v r := fun r hr ↦
    limitMMap_pos_upward hD hf hreg hv hs₁_oo.1.le hr.1.le hr.2 hm₁_pos
  obtain ⟨hIci, hlim_fw, _, heq_right⟩ :=
    limitMMap_eq_orbitMMap_forward hD hf hreg hv hs₁_oo hm₁_oo hpos_right
  let p₁ := (limitMMap D f lam γ v s₁, s₁)
  let J := phaseOrbitDom D f lam γ v p₁
  let orb := phaseOrbit D f lam γ v p₁
  have hp₁_m : p₁.1 ∈ Ioo 0 1 := hm₁_oo
  have hp₁_s : p₁.2 ∈ Ioo (sMinusInf f lam) 1 := hs₁_oo
  have hp₁ : p₁ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hm₁_oo.1.le, hm₁_oo.2⟩, ⟨hs₁_oo.1.le, hs₁_oo.2.le⟩⟩
  have hfw := interior_orbit_forward hD hf hreg hv hp₁_m hp₁_s
  have hbw := interior_orbit_backward hD hf hreg hv hp₁_m hp₁_s
  have hstrict := interior_orbit_snd_strictMonoOn hD hf hreg hv hp₁_m hp₁_s
  refine ⟨s₁, hs₁_oo, limitMMap D f lam γ v s₁, hm₁_oo, rfl, hIci, hlim_fw, hstrict,
    fun s hs ↦ ?_⟩
  rcases le_or_gt s₁ s with hs_ge | hs_lt
  · exact heq_right s ⟨hs_ge, hs.2⟩
  · rcases hbw.2 with ⟨τ₀, hτ₀_neg, hJ_eq, hτ₀_oo, hbd⟩ | ⟨hIic, hlim_bw, h_oo⟩
    · have hS_cont : ContinuousOn (fun τ ↦ (orb τ).2) (Icc τ₀ 0) := fun τ hτ ↦
        continuous_snd.continuousAt.comp_continuousWithinAt
          ((phaseOrbit_hasDerivWithinAt hD hf ((inter_subset_left : J ∩ Iic 0 ⊆ J)
            (hJ_eq ▸ hτ))).continuousWithinAt.mono
            fun _ hu ↦ (inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ hu))
      have h_iv : ∀ r ∈ Ioc (orb τ₀).2 s₁, ∃ τ ∈ Ioc τ₀ 0, (orb τ).2 = r := fun r hr ↦ by
        obtain ⟨τ, hτ, hSr⟩ := intermediate_value_Icc hτ₀_neg.le hS_cont
          (by dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁]; exact ⟨hr.1.le, hr.2⟩)
        exact ⟨τ, ⟨lt_of_le_of_ne hτ.1 fun h0 ↦ hr.1.ne'
          (hSr.symm.trans (congrArg (fun t ↦ (orb t).2) h0.symm)), hτ.2⟩, hSr⟩
      have heq_above : ∀ r ∈ Ioo (orb τ₀).2 s₁,
          limitMMap D f lam γ v r = orbitMMap D f lam γ v p₁ r := fun r hr ↦ by
        refine limitMMap_eq_orbitMMap_on_pos_Icc hD hf hreg hv hs₁_oo hm₁_oo
          ⟨?_, hr.2⟩ (fun u hu ↦ ?_) r ⟨le_rfl, hr.2.le⟩
        · rcases hbd with ⟨_, hs₀⟩ | ⟨hs₀, _⟩
          · exact hs₀.1.le.trans hr.1.le
          · exact hs₀ ▸ hr.1.le
        · obtain ⟨τ, hτ_ioc, hSu⟩ := h_iv u ⟨hr.1.trans_le hu.1, hu.2⟩
          refine ⟨τ, (inter_subset_left : J ∩ Iic 0 ⊆ J)
            (hJ_eq ▸ Ioc_subset_Icc_self hτ_ioc), hSu, ?_⟩
          rcases eq_or_lt_of_le hτ_ioc.2 with rfl | hτ_lt0
          · change (phaseOrbit D f lam γ v p₁ 0).1 ∈ Ioo 0 1
            rw [congrArg Prod.fst (phaseOrbit_zero hD hf hp₁)]; exact hm₁_oo
          · exact (hτ₀_oo τ hτ_ioc).1
      rcases hbd with ⟨hm0, hs₀_oo⟩ | ⟨hs₀_eq, hm₀_co⟩
      · have hM₁_pos_Ioo : ∀ r ∈ Ioo (orb τ₀).2 1, 0 < limitMMap D f lam γ v r := fun r hr ↦ by
          rcases lt_or_ge r s₁ with hr_lt | hr_ge
          · rw [heq_above r ⟨hr.1, hr_lt⟩]
            obtain ⟨τ, hτ_ioc, hSr⟩ := h_iv r ⟨hr.1, hr_lt.le⟩
            rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
              ((inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ Ioc_subset_Icc_self hτ_ioc)) hSr]
            exact (hτ₀_oo τ hτ_ioc).1.1
          · rcases eq_or_lt_of_le hr_ge with rfl | hgt
            · exact hm₁_pos
            · exact hpos_right r ⟨hgt, hr.2⟩
        have hM₁_cont := limitMMap_continuousOn_of_pos_on_Ioo hD hf hreg hv
          ⟨hs₀_oo.1.le, hs₀_oo.2.le.trans hs₁_oo.2.le⟩ hM₁_pos_Ioo
        have hM₂_cont : ContinuousOn (orbitMMap D f lam γ v p₁) (Icc (orb τ₀).2 s₁) :=
          interior_orbitMMap_continuousOn_of_Icc hD hf hreg hv hp₁_m hp₁_s fun r hr ↦ by
            obtain ⟨τ, hτ, hSr⟩ := intermediate_value_Icc hτ₀_neg.le hS_cont
              (by dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁]; exact hr)
            exact ⟨τ, (inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ hτ), hSr⟩
        have hM₂_s₀ : orbitMMap D f lam γ v p₁ (orb τ₀).2 = 0 := by
          rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
            ((inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ ⟨le_rfl, hτ₀_neg.le⟩)) rfl, hm0]
        have hM₁_s₀ : limitMMap D f lam γ v (orb τ₀).2 = 0 := by
          have hle1 : 𝓝[>] (orb τ₀).2 ≤ 𝓝[Icc (orb τ₀).2 1] (orb τ₀).2 :=
            nhdsWithin_le_iff.mpr (Filter.mem_of_superset
              (inter_mem_nhdsWithin (Ioi (orb τ₀).2) (Iio_mem_nhds hs₀_oo.2))
              fun r hr ↦ ⟨hr.1.le, (hr.2.trans hs₁_oo.2).le⟩)
          have hle2 : 𝓝[>] (orb τ₀).2 ≤ 𝓝[Icc (orb τ₀).2 s₁] (orb τ₀).2 :=
            nhdsWithin_le_iff.mpr (Filter.mem_of_superset
              (inter_mem_nhdsWithin (Ioi (orb τ₀).2) (Iio_mem_nhds hs₀_oo.2))
              fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
          have h_ev : limitMMap D f lam γ v =ᶠ[𝓝[>] (orb τ₀).2] orbitMMap D f lam γ v p₁ :=
            Filter.eventually_of_mem
              (inter_mem_nhdsWithin (Ioi (orb τ₀).2) (Iio_mem_nhds hs₀_oo.2))
              fun r hr ↦ heq_above r hr
          exact tendsto_nhds_unique
            (((hM₁_cont (orb τ₀).2 ⟨le_rfl, (hs₀_oo.2.trans hs₁_oo.2).le⟩).tendsto.mono_left
              hle1).congr' h_ev)
            (hM₂_s₀ ▸ (hM₂_cont (orb τ₀).2 ⟨le_rfl, hs₀_oo.2.le⟩).tendsto.mono_left hle2)
        rcases lt_trichotomy s (orb τ₀).2 with hs_below | hs_at | hs_above
        · have hM₁_zero : limitMMap D f lam γ v s = 0 := by
            by_contra hne
            have hpos := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
            linarith [limitMMap_pos_upward hD hf hreg hv hs.1 hs_below.le
              (hs₀_oo.2.trans hs₁_oo.2) hpos, hM₁_s₀]
          have hM₂_zero : orbitMMap D f lam γ v p₁ s = 0 := by
            refine interior_orbitMMap_eq_zero_of_not_mem ?_
            rintro ⟨τ, hτ_dom, hSs⟩
            rcases le_or_gt τ 0 with hτ_le | hτ_gt
            · have hτ_cc : τ ∈ Icc τ₀ 0 := hJ_eq ▸ ⟨hτ_dom, hτ_le⟩
              have hle_s := hbw.1
                ⟨(inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ ⟨le_rfl, hτ₀_neg.le⟩),
                  hτ₀_neg.le⟩ ⟨hτ_dom, hτ_le⟩
              rcases eq_or_lt_of_le hτ_cc.1 with rfl | hgt
              · linarith
              · exact hs_below.not_ge (hSs ▸ (hle_s hgt).le)
            · have hge_s := hfw.1 ⟨zero_mem_phaseOrbitDom hp₁, le_rfl⟩ ⟨hτ_dom, hτ_gt.le⟩ hτ_gt
              dsimp only at hge_s
              rw [show (phaseOrbit D f lam γ v p₁ 0).2 = s₁ from
                congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)] at hge_s
              have hs₀_lt_s₁ : (orb τ₀).2 < s₁ := hs₀_oo.2
              linarith [hs₀_lt_s₁, hSs, hs_below]
          rw [hM₁_zero, hM₂_zero]
        · rw [hs_at, hM₁_s₀, hM₂_s₀]
        · exact heq_above s ⟨hs_above, hs_lt⟩
      · rcases eq_or_lt_of_le hm₀_co.1 with hm₀_zero | hm₀_pos
        · have hM₂_cont : ContinuousOn (orbitMMap D f lam γ v p₁) (Icc (sMinusInf f lam) s₁) :=
            interior_orbitMMap_continuousOn_of_Icc hD hf hreg hv hp₁_m hp₁_s fun r hr ↦ by
              obtain ⟨τ, hτ, hSr⟩ := intermediate_value_Icc hτ₀_neg.le hS_cont
                (by dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁, hs₀_eq]; exact hr)
              exact ⟨τ, (inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ hτ), hSr⟩
          have hM₂_si : orbitMMap D f lam γ v p₁ (sMinusInf f lam) = 0 := by
            rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
              ((inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ ⟨le_rfl, hτ₀_neg.le⟩)) hs₀_eq, hm₀_zero]
          rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
          · rw [hM₂_si]
            refine limitMMap_eq_zero_at_sMinusInf_of_tendsto hD hf hreg hv hs₁_oo ?_
            have hle :
                𝓝[>] (sMinusInf f lam) ≤ 𝓝[Icc (sMinusInf f lam) s₁] (sMinusInf f lam) :=
              nhdsWithin_le_iff.mpr (Filter.mem_of_superset
                (inter_mem_nhdsWithin (Ioi (sMinusInf f lam)) (Iio_mem_nhds hs₁_oo.1))
                fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
            have h_ev :
                orbitMMap D f lam γ v p₁ =ᶠ[𝓝[>] (sMinusInf f lam)] limitMMap D f lam γ v :=
              Filter.eventually_of_mem
                (inter_mem_nhdsWithin (Ioi (sMinusInf f lam)) (Iio_mem_nhds hs₁_oo.1))
                fun r hr ↦ (heq_above r (by rw [hs₀_eq]; exact hr)).symm
            exact (hM₂_si ▸ (hM₂_cont (sMinusInf f lam)
              ⟨le_rfl, hs₁_oo.1.le⟩).tendsto.mono_left hle).congr' h_ev
          · exact heq_above s (by rw [hs₀_eq]; exact ⟨hs_gt, hs_lt⟩)
        · exact limitMMap_eq_orbitMMap_on_pos_Icc hD hf hreg hv hs₁_oo hm₁_oo
            ⟨le_rfl, hs₁_oo.1⟩ (fun u hu ↦ by
              obtain ⟨τ, hτ, hSu⟩ := intermediate_value_Icc hτ₀_neg.le hS_cont
                (by dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁, hs₀_eq]; exact hu)
              refine ⟨τ, (inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ hτ), hSu, ?_⟩
              rcases eq_or_lt_of_le hτ.1 with rfl | hgt
              · exact ⟨hm₀_pos, hm₀_co.2⟩
              · rcases eq_or_lt_of_le hτ.2 with rfl | hlt
                · change (phaseOrbit D f lam γ v p₁ 0).1 ∈ Ioo 0 1
                  rw [congrArg Prod.fst (phaseOrbit_zero hD hf hp₁)]; exact hm₁_oo
                · exact (hτ₀_oo τ ⟨hgt, hlt.le⟩).1) s ⟨hs.1, hs_lt.le⟩
    · have h_iv : ∀ r ∈ Ioc (sMinusInf f lam) s₁, ∃ τ ≤ (0 : ℝ), (orb τ).2 = r := fun r hr ↦ by
        obtain ⟨R, hR⟩ := eventually_atBot.mp
          ((continuous_snd.continuousAt.tendsto.comp hlim_bw).eventually (Iio_mem_nhds hr.1))
        let τ₁ := min R (-1)
        have hτ₁_le : τ₁ ≤ 0 := (min_le_right R (-1)).trans (by norm_num)
        have hS_cont : ContinuousOn (fun τ ↦ (orb τ).2) (Icc τ₁ 0) := fun τ hτ ↦
          continuous_snd.continuousAt.comp_continuousWithinAt
            ((phaseOrbit_hasDerivWithinAt hD hf (hIic hτ.2)).continuousWithinAt.mono
              fun _ hw ↦ hIic hw.2)
        obtain ⟨τ, hτ, hSr⟩ := intermediate_value_Icc hτ₁_le hS_cont
          ⟨(hR τ₁ (min_le_left _ _)).le,
            by dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁]; exact hr.2⟩
        exact ⟨τ, hτ.2, hSr⟩
      have heq_Ioo : ∀ r ∈ Ioo (sMinusInf f lam) s₁,
          limitMMap D f lam γ v r = orbitMMap D f lam γ v p₁ r := fun r hr ↦
        limitMMap_eq_orbitMMap_on_pos_Icc hD hf hreg hv hs₁_oo hm₁_oo ⟨hr.1.le, hr.2⟩
          (fun u hu ↦ let ⟨τ, hτ_le, hSu⟩ := h_iv u ⟨hr.1.trans_le hu.1, hu.2⟩
            ⟨τ, hIic hτ_le, hSu, (h_oo τ hτ_le).1⟩) r ⟨le_rfl, hr.2.le⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · have hM₂_si : orbitMMap D f lam γ v p₁ (sMinusInf f lam) = 0 := by
          refine interior_orbitMMap_eq_zero_of_not_mem ?_
          rintro ⟨τ, hτ_dom, hS_si⟩
          rcases le_or_gt τ 0 with hτ_le | hτ_gt
          · exact (h_oo τ hτ_le).2.1.ne' hS_si
          · have hge := hfw.1 ⟨zero_mem_phaseOrbitDom hp₁, le_rfl⟩ ⟨hτ_dom, hτ_gt.le⟩ hτ_gt
            have h0_s₁ : (phaseOrbit D f lam γ v p₁ 0).2 = s₁ :=
              congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)
            dsimp only at hge
            rw [h0_s₁] at hge
            exact (hs₁_oo.1.trans hge).ne' hS_si
        rw [hM₂_si]
        refine limitMMap_eq_zero_at_sMinusInf_of_tendsto hD hf hreg hv hs₁_oo ?_
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro δ hδ
        obtain ⟨R, hR⟩ := eventually_atBot.mp
          ((continuous_fst.continuousAt.tendsto.comp hlim_bw).eventually
            (Metric.ball_mem_nhds (0 : ℝ) hδ))
        let τR := min R (-1); have hτR_lt : τR < 0 := (min_le_right R (-1)).trans_lt (by norm_num)
        have hSR_lt : (orb τR).2 < s₁ := by
          have h0_s₁ : (orb 0).2 = s₁ := congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)
          rw [← h0_s₁]
          exact hbw.1 ⟨hIic hτR_lt.le, hτR_lt.le⟩ ⟨zero_mem_phaseOrbitDom hp₁, le_rfl⟩ hτR_lt
        have hSR_oo : (orb τR).2 ∈ Ioo (sMinusInf f lam) s₁ :=
          ⟨(h_oo τR hτR_lt.le).2.1, hSR_lt⟩
        refine ⟨(orb τR).2 - sMinusInf f lam, sub_pos.mpr hSR_oo.1, fun r hr hdist ↦ ?_⟩
        have hr_lt : r < (orb τR).2 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)] at hdist; linarith
        have hr_oo : r ∈ Ioo (sMinusInf f lam) s₁ := ⟨hr, hr_lt.trans hSR_oo.2⟩
        obtain ⟨τr, hτr_le, hSr⟩ := h_iv r ⟨hr, hr_lt.le.trans hSR_oo.2.le⟩
        have hτr_lt : τr < τR := (hstrict.lt_iff_lt (hIic hτr_le) (hIic hτR_lt.le)).mp
          (by rw [hSr]; exact hr_lt)
        rw [heq_Ioo r hr_oo,
          interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s (hIic hτr_le) hSr,
          Real.dist_eq]
        simpa [Real.dist_eq] using hR τr (hτr_lt.le.trans (min_le_left _ _))
      · exact heq_Ioo s ⟨hs_gt, hs_lt⟩

/-- Global continuity of `limitMMap` on `[s_{-∞}, 1]`. -/
theorem limitMMap_continuousOn {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : ContinuousOn (limitMMap D f lam γ v) (Icc (sMinusInf f lam) 1) := by
  let Z : Set ℝ := {s ∈ Icc (sMinusInf f lam) 1 | 0 < limitMMap D f lam γ v s}
  have hZ_bdd : BddBelow Z := ⟨sMinusInf f lam, fun _ h ↦ h.1.1⟩
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  have hs_lo_mem : s_lo ∈ Z := ⟨⟨hs_lo.1.le, hs_lo.2.le⟩,
    (lowerMMap_mem_Ioo hD hf.base (parameterRegime_iff.mp hreg).2.2.1 hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans hs_lo.1, hs_lo.2⟩).1.trans_le (hlb s_lo ⟨le_rfl, hs_lo.2⟩).2⟩
  let s₀ := sInf Z
  have hs₀_ge : sMinusInf f lam ≤ s₀ := le_csInf ⟨s_lo, hs_lo_mem⟩ fun _ h ↦ h.1.1
  have hs₀_le : s₀ ≤ s_lo := csInf_le hZ_bdd hs_lo_mem
  have hs₀_mem : s₀ ∈ Icc (sMinusInf f lam) 1 := ⟨hs₀_ge, hs₀_le.trans hs_lo.2.le⟩
  have hpos_right : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r := fun r hr ↦ by
    obtain ⟨u, hu_Z, hu_lt⟩ := (csInf_lt_iff hZ_bdd ⟨s_lo, hs_lo_mem⟩).mp hr.1
    exact limitMMap_pos_upward hD hf hreg hv hu_Z.1.1 hu_lt.le hr.2 hu_Z.2
  have hc_right : ContinuousOn (limitMMap D f lam γ v) (Icc s₀ 1) :=
    limitMMap_continuousOn_of_pos_on_Ioo hD hf hreg hv hs₀_mem hpos_right
  rcases eq_or_lt_of_le hs₀_ge with h_eq | hs₀_gt
  · rwa [← h_eq] at hc_right
  · have hzero_left : EqOn (limitMMap D f lam γ v) 0 (Icc (sMinusInf f lam) s₀) := fun s hs ↦ by
      by_contra hne
      have hpos := lt_of_le_of_ne limitMMap_mem_Ico.1 (Ne.symm hne)
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exfalso
        obtain ⟨s₁, hs₁_oo, m₁, hm₁_oo, hm₁_eq, _, _, _, heq⟩ :=
          limitMMap_eq_orbitMMap hD hf hreg hv
        let p₁ := (m₁, s₁)
        let orb := phaseOrbit D f lam γ v p₁
        have hp₁_m : p₁.1 ∈ Ioo 0 1 := hm₁_oo
        have hp₁_s : p₁.2 ∈ Ioo (sMinusInf f lam) 1 := hs₁_oo
        have hp₁ : p₁ ∈ phaseRect (sMinusInf f lam) :=
          mem_phaseRect_iff.mpr ⟨⟨hm₁_oo.1.le, hm₁_oo.2⟩, ⟨hs₁_oo.1.le, hs₁_oo.2.le⟩⟩
        have hM₂_pos : 0 < orbitMMap D f lam γ v p₁ s₀ := by
          rw [← heq s₀ hs₀_mem]; exact hpos
        by_cases hex : ∃ τ ∈ phaseOrbitDom D f lam γ v p₁, (orb τ).2 = s₀
        · obtain ⟨τ₀, hτ₀_dom, hSτ₀⟩ := hex
          have hmτ₀_pos : 0 < (orb τ₀).1 := by
            rwa [← interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ₀_dom hSτ₀]
          have hτ₀_le0 : τ₀ ≤ 0 := by
            by_contra hτ₀_pos; push Not at hτ₀_pos
            have hs₁_lt : s₁ < s₀ := by
              have h0_dom : (0 : ℝ) ∈ phaseOrbitDom D f lam γ v p₁ := zero_mem_phaseOrbitDom hp₁
              have hstrict := interior_orbit_snd_strictMonoOn hD hf hreg hv hp₁_m hp₁_s
              have := hstrict h0_dom hτ₀_dom hτ₀_pos
              have h0_s₁ : (phaseOrbit D f lam γ v p₁ 0).2 = s₁ :=
                congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)
              dsimp only [orb] at hSτ₀
              dsimp only at this
              rw [h0_s₁, hSτ₀] at this
              exact this
            have hm₁_Z : s₁ ∈ Z := ⟨⟨hs₁_oo.1.le, hs₁_oo.2.le⟩, hm₁_eq ▸ hm₁_oo.1⟩
            exact (csInf_le hZ_bdd hm₁_Z).not_gt hs₁_lt
          have hbw := interior_orbit_backward hD hf hreg hv hp₁_m hp₁_s
          rcases hbw.2 with ⟨τ_b, hτ_b_neg, hJ_eq, hτ_b_oo, hbd⟩ | ⟨hIic, _, h_oo⟩
          · have hτ₀_cc : τ₀ ∈ Icc τ_b 0 := hJ_eq ▸ ⟨hτ₀_dom, hτ₀_le0⟩
            have hτ_b_lt : τ_b < τ₀ := lt_of_le_of_ne hτ₀_cc.1 fun h ↦ by
              rcases hbd with ⟨hm0, _⟩ | ⟨hs_si, _⟩
              · exact hmτ₀_pos.ne' (h ▸ hm0)
              · exact hs₀_gt.ne' (hSτ₀.symm.trans (h ▸ hs_si))
            let τ' := (τ_b + τ₀) / 2
            have hτ'_ioc : τ' ∈ Ioc τ_b 0 :=
              ⟨by dsimp only [τ']; linarith [hτ_b_lt], by dsimp only [τ']; linarith [hτ₀_le0]⟩
            have hτ'_dom : τ' ∈ phaseOrbitDom D f lam γ v p₁ :=
              (inter_subset_left : phaseOrbitDom D f lam γ v p₁ ∩ Iic 0 ⊆ _)
                (hJ_eq ▸ Ioc_subset_Icc_self hτ'_ioc)
            have hS'_lt : (orb τ').2 < s₀ := hSτ₀ ▸ hbw.1 ⟨hτ'_dom, hτ'_ioc.2⟩
              ⟨hτ₀_dom, hτ₀_le0⟩ (by dsimp only [τ']; linarith [hτ_b_lt])
            have hS'_mem : (orb τ').2 ∈ Icc (sMinusInf f lam) 1 :=
              ⟨(hτ_b_oo τ' hτ'_ioc).2.1.le, (hτ_b_oo τ' hτ'_ioc).2.2.le⟩
            have hM'_pos : 0 < limitMMap D f lam γ v (orb τ').2 := by
              rw [heq _ hS'_mem, interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
                hτ'_dom rfl]
              exact (hτ_b_oo τ' hτ'_ioc).1.1
            exact (csInf_le hZ_bdd ⟨hS'_mem, hM'_pos⟩).not_gt hS'_lt
          · let τ' := τ₀ - 1
            have hτ'_le : τ' ≤ 0 := by dsimp only [τ']; linarith
            have hτ'_dom : τ' ∈ phaseOrbitDom D f lam γ v p₁ := hIic hτ'_le
            have hS'_lt : (orb τ').2 < s₀ := hSτ₀ ▸
              hbw.1 ⟨hτ'_dom, hτ'_le⟩ ⟨hτ₀_dom, hτ₀_le0⟩ (by dsimp only [τ']; linarith)
            have hS'_mem : (orb τ').2 ∈ Icc (sMinusInf f lam) 1 :=
              ⟨(h_oo τ' hτ'_le).2.1.le, (h_oo τ' hτ'_le).2.2.le⟩
            have hM'_pos : 0 < limitMMap D f lam γ v (orb τ').2 := by
              rw [heq _ hS'_mem, interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
                hτ'_dom rfl]
              exact (h_oo τ' hτ'_le).1.1
            exact (csInf_le hZ_bdd ⟨hS'_mem, hM'_pos⟩).not_gt hS'_lt
        · rw [interior_orbitMMap_eq_zero_of_not_mem hex] at hM₂_pos
          exact lt_irrefl 0 hM₂_pos
      · have hs_Z : s ∈ Z := ⟨⟨hs.1, hlt.le.trans hs₀_mem.2⟩, hpos⟩
        exact (csInf_le hZ_bdd hs_Z).not_gt hlt
    have hc_left : ContinuousOn (limitMMap D f lam γ v) (Icc (sMinusInf f lam) s₀) :=
      continuousOn_const.congr hzero_left
    rw [show Icc (sMinusInf f lam) 1 = Icc (sMinusInf f lam) s₀ ∪ Icc s₀ 1 from
      (Icc_union_Icc_eq_Icc hs₀_ge hs₀_mem.2).symm]
    exact hc_left.union_of_isClosed hc_right isClosed_Icc isClosed_Icc

/-- Integral form of `(3.10b)` on `[s, 1]` for every $s \in [s_{-\infty}, 1]$ where
$\mathfrak{M}(s) > 0$. -/
theorem limitMMap_integral_eq {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Icc (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    phiFunc D (limitMMap D f lam γ v s) =
      (v ^ 2 / γ) * ∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ :=
  limitMMap_integral_eq_of_pos hD hf hreg hv hs fun _ hr ↦
    limitMMap_pos_upward hD hf hreg hv hs.1 hr.1.le hr.2 hpos

/-- ODE `(3.10b)` for $\Phi(\mathfrak{M})$ at every $s \in (s_{-\infty}, 1)$ where
$\mathfrak{M}(s) > 0$. -/
theorem limitMMap_phi_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    HasDerivAt (fun r ↦ phiFunc D (limitMMap D f lam γ v r))
      ((v ^ 2 / (γ * f s)) * (ell f lam γ s - limitMMap D f lam γ v s)) s := by
  have hcont := (limitMMap_continuousOn hD hf hreg hv).continuousAt (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hpos))
  let s₀ := max (sMinusInf f lam) (s - δ / 2)
  have hs₀_mem : s₀ ∈ Icc (sMinusInf f lam) 1 :=
    ⟨le_max_left _ _, (max_lt hs.1 (by linarith)).le.trans hs.2.le⟩
  have hs_mem : s ∈ Ioo s₀ 1 := ⟨max_lt hs.1 (by linarith), hs.2⟩
  have hpos_Ioo : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r := fun r hr ↦ by
    rcases lt_or_ge r s with hr_lt | hr_ge
    · refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt)]
      linarith [hr.1, le_max_right (sMinusInf f lam) (s - δ / 2)]
    · exact limitMMap_pos_upward hD hf hreg hv hs.1.le hr_ge hr.2 hpos
  exact limitMMap_phi_hasDerivAt_of_pos hD hf hreg hv hs₀_mem hpos_Ioo hs_mem

/-- ODE `(3.10a)` for $\mathfrak{M}$ at every $s \in (s_{-\infty}, 1)$ where
$\mathfrak{M}(s) > 0$. -/
theorem limitMMap_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Ioo (sMinusInf f lam) 1) (hpos : 0 < limitMMap D f lam γ v s) :
    HasDerivAt (limitMMap D f lam γ v)
      ((v ^ 2 / γ) * (ell f lam γ s - limitMMap D f lam γ v s) /
        (f s * limitMMap D f lam γ v s * D (limitMMap D f lam γ v s))) s := by
  have hcont := (limitMMap_continuousOn hD hf hreg hv).continuousAt (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hpos))
  let s₀ := max (sMinusInf f lam) (s - δ / 2)
  have hs₀_mem : s₀ ∈ Icc (sMinusInf f lam) 1 :=
    ⟨le_max_left _ _, (max_lt hs.1 (by linarith)).le.trans hs.2.le⟩
  have hs_mem : s ∈ Ioo s₀ 1 := ⟨max_lt hs.1 (by linarith), hs.2⟩
  have hpos_Ioo : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r := fun r hr ↦ by
    rcases lt_or_ge r s with hr_lt | hr_ge
    · refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt)]
      linarith [hr.1, le_max_right (sMinusInf f lam) (s - δ / 2)]
    · exact limitMMap_pos_upward hD hf hreg hv hs.1.le hr_ge hr.2 hpos
  exact limitMMap_hasDerivAt_of_pos hD hf hreg hv hs₀_mem hpos_Ioo hs_mem

end GlobalLimitODE

end Papers.arxiv_2202_07748
