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

public import Papers.arxiv_2202_07748.InteriorOrbit
public import Papers.arxiv_2202_07748.LimitMMap

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orbit Identification Helpers for `limitMMap`

Interior phase-plane `orbitMMap` helpers, upward propagation of positivity for `limitMMap`,
forward-time agreement between `limitMMap` and the interior orbit through
`(limitMMap s₁, s₁)`, and backward Gronwall comparison on positivity intervals (`ms.tex:768-773`)
in Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.interior_orbit_snd_strictMonoOn`
* `Papers.arxiv_2202_07748.interior_orbitMMap_eq_of_mem_dom`
* `Papers.arxiv_2202_07748.interior_orbitMMap_eq_zero_of_not_mem`
* `Papers.arxiv_2202_07748.interior_orbitMMap_continuousOn_of_Icc`
* `Papers.arxiv_2202_07748.limitMMap_pos_upward`
* `Papers.arxiv_2202_07748.limitMMap_eq_orbitMMap_forward`
* `Papers.arxiv_2202_07748.limitMMap_eq_orbitMMap_on_pos_Icc`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, proof `ms.tex:764-773`): upward propagation of positivity
    for $\mathfrak{M}$ and identification with the unique interior phase-plane orbit through
    $(\mathfrak{M}(s_1), s_1)$ forward to `(0, 1)` and backward wherever it stays positive.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Interior Orbit Map Helpers and Upward Positivity of `limitMMap` -/

section HelpersAndUpwardPos

/-- Global strict monotonicity of the `S`-component along an interior phase-plane orbit. -/
lemma interior_orbit_snd_strictMonoOn {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀_m : p₀.1 ∈ Ioo 0 1)
    (hp₀_s : p₀.2 ∈ Ioo (sMinusInf f lam) 1) :
    StrictMonoOn (fun τ ↦ (phaseOrbit D f lam γ v p₀ τ).2) (phaseOrbitDom D f lam γ v p₀) := by
  have hp₀ : p₀ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hp₀_m.1.le, hp₀_m.2⟩, ⟨hp₀_s.1.le, hp₀_s.2.le⟩⟩
  have h0 : (0 : ℝ) ∈ phaseOrbitDom D f lam γ v p₀ := zero_mem_phaseOrbitDom hp₀
  have hfw := (interior_orbit_forward hD hf hreg hv hp₀_m hp₀_s).1
  have hbw := (interior_orbit_backward hD hf hreg hv hp₀_m hp₀_s).1
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rcases le_or_gt τ₂ 0 with hτ₂_le | hτ₂_gt
  · exact hbw ⟨hτ₁, hlt.le.trans hτ₂_le⟩ ⟨hτ₂, hτ₂_le⟩ hlt
  · rcases le_or_gt 0 τ₁ with hτ₁_ge | hτ₁_lt
    · exact hfw ⟨hτ₁, hτ₁_ge⟩ ⟨hτ₂, hτ₂_gt.le⟩ hlt
    · exact (hbw ⟨hτ₁, hτ₁_lt.le⟩ ⟨h0, le_rfl⟩ hτ₁_lt).trans
        (hfw ⟨h0, le_rfl⟩ ⟨hτ₂, hτ₂_gt.le⟩ hτ₂_gt)

/-- Evaluation of `orbitMMap` along an interior orbit at any point `τ` in `phaseOrbitDom`. -/
lemma interior_orbitMMap_eq_of_mem_dom {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀_m : p₀.1 ∈ Ioo 0 1)
    (hp₀_s : p₀.2 ∈ Ioo (sMinusInf f lam) 1) {τ : ℝ}
    (hτ : τ ∈ phaseOrbitDom D f lam γ v p₀) {s : ℝ}
    (hs : (phaseOrbit D f lam γ v p₀ τ).2 = s) :
    orbitMMap D f lam γ v p₀ s = (phaseOrbit D f lam γ v p₀ τ).1 := by
  classical
  have hstrict := interior_orbit_snd_strictMonoOn hD hf hreg hv hp₀_m hp₀_s
  have hex : ∃ t ∈ phaseOrbitDom D f lam γ v p₀,
      phaseOrbit D f lam γ v p₀ t ∈ phaseRect (sMinusInf f lam) ∧
      (phaseOrbit D f lam γ v p₀ t).2 = s :=
    ⟨τ, hτ, phaseOrbit_mem_phaseRect hτ, hs⟩
  rw [orbitMMap_apply, mMap_def]; dsimp only
  simp only [hex, ↓reduceDIte]
  have hc := Classical.choose_spec hex
  rw [hstrict.injOn hc.1 hτ (hc.2.2.trans hs.symm)]

/-- `orbitMMap` vanishes at `s` whenever `s` is not attained as an `S`-coordinate of the orbit. -/
lemma interior_orbitMMap_eq_zero_of_not_mem {D f : ℝ → ℝ} {lam γ v : ℝ}
    {p₀ : ℝ × ℝ} {s : ℝ}
    (hnot : ¬ ∃ τ ∈ phaseOrbitDom D f lam γ v p₀, (phaseOrbit D f lam γ v p₀ τ).2 = s) :
    orbitMMap D f lam γ v p₀ s = 0 := by
  classical
  rw [orbitMMap_apply, mMap_def]; dsimp only
  split_ifs with hex
  · exfalso; obtain ⟨τ, hτ, _, hs⟩ := hex; exact hnot ⟨τ, hτ, hs⟩
  · rfl

/-- Continuity of `orbitMMap` on a closed `s`-interval covered by an interior orbit. -/
lemma interior_orbitMMap_continuousOn_of_Icc {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀_m : p₀.1 ∈ Ioo 0 1)
    (hp₀_s : p₀.2 ∈ Ioo (sMinusInf f lam) 1) {s₁ s₂ : ℝ}
    (hcov : ∀ s ∈ Icc s₁ s₂, ∃ τ ∈ phaseOrbitDom D f lam γ v p₀,
      (phaseOrbit D f lam γ v p₀ τ).2 = s) :
    ContinuousOn (orbitMMap D f lam γ v p₀) (Icc s₁ s₂) := by
  classical
  let J := phaseOrbitDom D f lam γ v p₀
  let orb := phaseOrbit D f lam γ v p₀
  let S : ℝ → ℝ := fun τ ↦ (orb τ).2
  have hS_strict := interior_orbit_snd_strictMonoOn hD hf hreg hv hp₀_m hp₀_s
  have h_orb_cont : ContinuousOn orb J := fun τ hτ ↦
    (phaseOrbit_hasDerivWithinAt hD hf hτ).continuousWithinAt
  let τInv : ℝ → ℝ := fun s ↦ if h : ∃ τ ∈ J, S τ = s then Classical.choose h else 0
  have hτInv_mem : ∀ s ∈ Icc s₁ s₂, τInv s ∈ J ∧ S (τInv s) = s := fun s hs ↦ by
    have hex : ∃ τ ∈ J, S τ = s := hcov s hs
    simpa only [τInv, hex, ↓reduceDIte] using Classical.choose_spec hex
  have hτInv_cont : ContinuousOn τInv (Icc s₁ s₂) := ODE.strictMono_inv_continuousOn
    hS_strict (fun s hs ↦ (hτInv_mem s hs).1) (fun s hs ↦ (hτInv_mem s hs).2)
    convex_phaseOrbitDom
  refine (continuous_fst.continuousOn.comp (h_orb_cont.comp hτInv_cont
    fun s hs ↦ (hτInv_mem s hs).1) (mapsTo_image _ _)).congr fun s hs ↦ ?_
  dsimp only [Function.comp_apply, orb]
  exact interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₀_m hp₀_s
    (hτInv_mem s hs).1 (hτInv_mem s hs).2

/-- Upward propagation of positivity for `limitMMap`: if `s₁ ∈ [s_{-∞}, 1)` and
`0 < limitMMap D f lam γ v s₁`, then `0 < limitMMap D f lam γ v s₀` for all `s₀ ∈ [s₁, 1)`. -/
theorem limitMMap_pos_upward {D f : ℝ → ℝ} {a b κ lam γ v s₁ s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₁ : sMinusInf f lam ≤ s₁) (hs₁₀ : s₁ ≤ s₀) (hs₀ : s₀ < 1)
    (hpos : 0 < limitMMap D f lam γ v s₁) :
    0 < limitMMap D f lam γ v s₀ := by
  rcases eq_or_lt_of_le hs₁₀ with rfl | hs_lt; · exact hpos
  by_contra hle; push Not at hle
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hm0 : limitMMap D f lam γ v s₀ = 0 := le_antisymm hle limitMMap_mem_Ico.1
  have hs₀_oo : s₀ ∈ Ioo (sMinusInf f lam) 1 := ⟨hs₁.trans_lt hs_lt, hs₀⟩
  have hs₀_oc : s₀ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans hs₀_oo.1, hs₀.le⟩
  have hell_pos : 0 < ell f lam γ s₀ := hf.ell_pos_on_Ioo hγ s₀ hs₀_oo
  have hell_cont : ContinuousAt (ell f lam γ) s₀ :=
    (hf.base.continuousOn_ell lam γ).continuousAt
      (mem_of_superset (Ioo_mem_nhds hs₀_oc.1 hs₀) Ioo_subset_Ioc_self)
  obtain ⟨δ₁, _, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hell_cont.tendsto (Ioi_mem_nhds (half_lt_self hell_pos)))
  let s' := max ((s₁ + s₀) / 2) (s₀ - δ₁ / 2)
  have hs₁_lt_s' : s₁ < s' := lt_max_of_lt_left (by linarith)
  have hs'_lt : s' < s₀ := max_lt (by linarith) (by linarith)
  have hell_lb : ∀ r ∈ Icc s' s₀, ell f lam γ s₀ / 2 ≤ ell f lam γ r := fun r hr ↦ by
    refine (hδ₁_ball (Metric.mem_ball.mpr ?_)).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    linarith [hr.1, le_max_right ((s₁ + s₀) / 2) (s₀ - δ₁ / 2)]
  let c := min (ell f lam γ s₀ / 4) (1 / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let K := (v ^ 2 / (γ * f 1)) * (ell f lam γ s₀ / 4) * (s₀ - s')
  have hK_pos : 0 < K := mul_pos (mul_pos (div_pos (sq_pos_of_pos hv)
    (mul_pos hγ (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩))) (by positivity)) (sub_pos.mpr hs'_lt)
  have hlim_M : Tendsto (fun ε ↦ epsMMap D f lam γ v ε s₀) (𝓝[>] 0) (𝓝 0) :=
    hm0 ▸ tendsto_epsMMap_limitMMap hD hf hreg hv ⟨hs₀_oo.1.le, hs₀.le⟩
  have hlim_Φ : Tendsto (fun ε ↦ phiFunc D (epsMMap D f lam γ v ε s₀)) (𝓝[>] 0) (𝓝 0) := by
    have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
    rw [phiFunc_zero] at hΦ0
    exact hΦ0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_M
      (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))
  obtain ⟨ε, ⟨hε_lt_c, hΦ_lt_K⟩, hε⟩ := ((hlim_M.eventually (Iio_mem_nhds hc_pos)).and
    (hlim_Φ.eventually (Iio_mem_nhds hK_pos)) |>.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hMε_pos : ∀ r ∈ Icc s' s₀, 0 < epsMMap D f lam γ v ε r := fun r hr ↦
    (epsMMap_pos_of_le hD hf hreg hv hε (hpos.trans_le (limitMMap_le_epsMMap hε))
      ⟨(hs₁_lt_s'.trans_le hr.1).le, (hr.2.trans_lt hs₀).le⟩).1
  have hMε_le_c : ∀ r ∈ Icc s' s₀, epsMMap D f lam γ v ε r ≤ c := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₁, hr₁, hr₁_gt⟩ := hnot
    let Z : Set ℝ := {r ∈ Icc r₁ s₀ | c ≤ epsMMap D f lam γ v ε r}
    have hc_Mε : ContinuousOn (epsMMap D f lam γ v ε) (Icc r₁ s₀) :=
      (epsMMap_continuousOn hD hf hreg hv hε).mono
        fun r hr ↦ ⟨hs₁.trans (hs₁_lt_s'.le.trans (hr₁.1.trans hr.1)), hr.2.trans hs₀.le⟩
    let r₂ := sSup Z
    have hr₂ : r₂ ∈ Z := (hc_Mε.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici).csSup_mem ⟨r₁, ⟨le_rfl, hr₁.2⟩, hr₁_gt.le⟩ ⟨s₀, fun _ hr ↦ hr.1.2⟩
    have hr₂_lt : r₂ < s₀ := lt_of_le_of_ne hr₂.1.2 fun h ↦ by linarith [h ▸ hr₂.2]
    have hlt_right : ∀ r ∈ Ioo r₂ s₀, epsMMap D f lam γ v ε r < c := fun r hr ↦ by
      by_contra hge; push Not at hge
      exact (le_csSup (⟨s₀, fun _ hq ↦ hq.1.2⟩ : BddAbove Z)
        ⟨⟨hr₂.1.1.trans hr.1.le, hr.2.le⟩, hge⟩).not_gt hr.1
    have hr₂_eq : epsMMap D f lam γ v ε r₂ = c := by
      refine le_antisymm ?_ hr₂.2
      have hle : 𝓝[>] r₂ ≤ 𝓝[Icc r₁ s₀] r₂ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ioi r₂) (Iio_mem_nhds hr₂_lt))
        fun r hr ↦ ⟨hr₂.1.1.trans hr.1.le, hr.2.le⟩)
      exact le_of_tendsto ((hc_Mε r₂ hr₂.1).tendsto.mono_left hle)
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi r₂) (Iio_mem_nhds hr₂_lt))
          fun r hr ↦ (hlt_right r hr).le)
    have hr₂_oo : r₂ ∈ Ioo (sMinusInf f lam) 1 :=
      ⟨hs₁.trans_lt (hs₁_lt_s'.trans_le (hr₁.1.trans hr₂.1.1)), hr₂_lt.trans hs₀⟩
    have hder := epsMMap_hasDerivAt hD hf hreg hv hε hr₂_oo
      (hMε_pos r₂ ⟨hr₁.1.trans hr₂.1.1, hr₂.1.2⟩)
    rw [hr₂_eq] at hder
    have hder_pos : 0 < (v ^ 2 / γ) * (ell f lam γ r₂ - c) / (f r₂ * c * D c) := by
      have hc_lt1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hr₂_oc : r₂ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans hr₂_oo.1, hr₂_oo.2.le⟩
      have hell_r₂ : ell f lam γ s₀ / 2 ≤ ell f lam γ r₂ :=
        hell_lb r₂ ⟨hr₁.1.trans hr₂.1.1, hr₂.1.2⟩
      have hc_le_q : c ≤ ell f lam γ s₀ / 4 := min_le_left _ _
      exact div_pos (mul_pos (div_pos (sq_pos_of_pos hv) hγ) (by linarith))
        (mul_pos (mul_pos (hf.base.pos r₂ hr₂_oc) hc_pos) (hD.pos c ⟨hc_pos, hc_lt1⟩))
    obtain ⟨u, ⟨hu_sl, hu_lt⟩, hu_gt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsWithin_mono r₂ fun _ (hu : _ ∈ Ioi r₂) ↦ ne_of_gt hu)).eventually
        (Ioi_mem_nhds hder_pos) |>.and (Ioo_mem_nhdsGT hr₂_lt) |>.and self_mem_nhdsWithin).exists
    rw [slope_def_field, hr₂_eq, lt_div_iff₀ (sub_pos.mpr hu_gt)] at hu_sl
    have hc_lt_u : c < epsMMap D f lam γ v ε u := by linarith [sub_pos.mpr hu_gt]
    exact hc_lt_u.not_ge (hlt_right u ⟨hu_gt, hu_lt.2⟩).le
  have hsub_oo : Icc s' s₀ ⊆ Ioo (sMinusInf f lam) 1 := fun r hr ↦
    ⟨hs₁.trans_lt (hs₁_lt_s'.trans_le hr.1), hr.2.trans_lt hs₀⟩
  have hsub_cc : Icc s' s₀ ⊆ Icc (sMinusInf f lam) 1 :=
    hsub_oo.trans Ioo_subset_Icc_self
  have hΦ_cont : ContinuousOn (fun r ↦ phiFunc D (epsMMap D f lam γ v ε r)) (Icc s' s₀) :=
    hD.continuousOn_phiFunc.comp ((epsMMap_continuousOn hD hf hreg hv hε).mono hsub_cc)
      fun _ _ ↦ epsMMap_mem_Ico
  let g : ℝ → ℝ := fun r ↦ (v ^ 2 / (γ * f r)) * (ell f lam γ r - epsMMap D f lam γ v ε r)
  have hg_cont : ContinuousOn g (Icc s' s₀) := by
    have hsub_oc : Icc s' s₀ ⊆ Ioc 0 1 := fun r hr ↦
      ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_oo hr).1, (hsub_oo hr).2.le⟩
    exact (continuousOn_const.div (continuousOn_const.mul
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self)))
        fun r hr ↦ (mul_pos hγ (hf.base.pos r (hsub_oc hr))).ne').mul
      (((hf.base.continuousOn_ell lam γ).mono hsub_oc).sub
        ((epsMMap_continuousOn hD hf hreg hv hε).mono hsub_cc))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs'_lt.le hΦ_cont
    (fun r hr ↦ epsMMap_phi_hasDerivAt hD hf hreg hv hε (hsub_oo (Ioo_subset_Icc_self hr))
      (hMε_pos r (Ioo_subset_Icc_self hr)))
    ((uIcc_of_le hs'_lt.le).symm ▸ hg_cont).intervalIntegrable
  have hK_le : K ≤ ∫ r in s'..s₀, g r := by
    have hconst : K = ∫ _ in s'..s₀, (v ^ 2 / (γ * f 1)) * (ell f lam γ s₀ / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [K]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hs'_lt.le continuousOn_const.intervalIntegrable
      ((uIcc_of_le hs'_lt.le).symm ▸ hg_cont).intervalIntegrable fun r hr ↦ ?_
    have hr_oc : r ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_oo hr).1, (hsub_oo hr).2.le⟩
    have hf_le : f r ≤ f 1 := hf.base.monotoneOn ⟨hr_oc.1.le, hr_oc.2⟩ ⟨zero_le_one, le_rfl⟩ hr_oc.2
    have hinv_le : (v ^ 2 / (γ * f 1)) ≤ v ^ 2 / (γ * f r) :=
      div_le_div_of_nonneg_left (sq_nonneg v) (mul_pos hγ (hf.base.pos r hr_oc))
        (mul_le_mul_of_nonneg_left hf_le hγ.le)
    have hdiff_le : ell f lam γ s₀ / 4 ≤ ell f lam γ r - epsMMap D f lam γ v ε r := by
      linarith [hell_lb r hr, hMε_le_c r hr, min_le_left (ell f lam γ s₀ / 4) (1 / 2)]
    exact mul_le_mul hinv_le hdiff_le (by positivity) (div_nonneg (sq_nonneg v)
      (mul_pos hγ (hf.base.pos r hr_oc)).le)
  have hΦ_s'_nn : 0 ≤ phiFunc D (epsMMap D f lam γ v ε s') :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ epsMMap_mem_Ico
      epsMMap_mem_Ico.1
  linarith

end HelpersAndUpwardPos

/-! ## 2. Forward and Backward Orbit Identification for `limitMMap` -/

section OrbitIdentification

/-- Forward-time identification of `limitMMap` with the interior orbit starting at
`(limitMMap s₁, s₁)` whenever `limitMMap` is positive on `[s₁, 1)`. -/
lemma limitMMap_eq_orbitMMap_forward {D f : ℝ → ℝ} {a b κ lam γ v s₁ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₁ : s₁ ∈ Ioo (sMinusInf f lam) 1)
    (hm₁_oo : limitMMap D f lam γ v s₁ ∈ Ioo 0 1)
    (hpos : ∀ r ∈ Ioo s₁ 1, 0 < limitMMap D f lam γ v r) :
    let p₁ := (limitMMap D f lam γ v s₁, s₁)
    let J := phaseOrbitDom D f lam γ v p₁
    let orb := phaseOrbit D f lam γ v p₁
    Ici 0 ⊆ J ∧ Tendsto orb atTop (𝓝 (0, 1)) ∧
      (∀ τ ≥ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 ∧ (orb τ).2 ∈ Ico s₁ 1) ∧
      (∀ s ∈ Icc s₁ 1, limitMMap D f lam γ v s = orbitMMap D f lam γ v p₁ s) := by
  intro p₁ J orb
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₁_m : p₁.1 ∈ Ioo 0 1 := hm₁_oo
  have hp₁_s : p₁.2 ∈ Ioo (sMinusInf f lam) 1 := hs₁
  have hp₁ : p₁ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hm₁_oo.1.le, hm₁_oo.2⟩, ⟨hs₁.1.le, hs₁.2.le⟩⟩
  have hfw := interior_orbit_forward hD hf hreg hv hp₁_m hp₁_s
  have hbw := interior_orbit_backward hD hf hreg hv hp₁_m hp₁_s
  have h0_lt_τ : ∃ τ_l ∈ J, τ_l < 0 := by
    rcases hbw.2 with ⟨τ₀, hτ₀_neg, hJ_eq, _, _⟩ | ⟨hIic, _, _⟩
    · exact ⟨τ₀, (inter_subset_left : J ∩ Iic 0 ⊆ J) (hJ_eq ▸ ⟨le_rfl, hτ₀_neg.le⟩), hτ₀_neg⟩
    · exact ⟨-1, hIic (by norm_num), by norm_num⟩
  have heq_on_Icc : ∀ {s₂ : ℝ}, s₂ ∈ Ioo s₁ 1 →
      ∀ s ∈ Icc s₁ s₂, limitMMap D f lam γ v s = orbitMMap D f lam γ v p₁ s := by
    intro s₂ hs₂ s hs
    have hM₁_cont : ContinuousOn (limitMMap D f lam γ v) (Icc s₁ s₂) :=
      (limitMMap_continuousOn_of_pos_on_Ioo hD hf hreg hv ⟨hs₁.1.le, hs₁.2.le⟩ hpos).mono
        (Icc_subset_Icc_right hs₂.2.le)
    have hcov : ∀ r ∈ Icc s₁ s₂, ∃ τ ∈ J, (orb τ).2 = r := fun r hr ↦ by
      obtain ⟨τ, hτ_mem, hSr, _, _⟩ := hfw.2.1 r ⟨hr.1, hr.2.trans_lt hs₂.2⟩
      exact ⟨τ, hτ_mem.1, hSr⟩
    have hM₂_cont : ContinuousOn (orbitMMap D f lam γ v p₁) (Icc s₁ s₂) :=
      interior_orbitMMap_continuousOn_of_Icc hD hf hreg hv hp₁_m hp₁_s hcov
    let y₁ : ℝ → ℝ := fun r ↦ phiFunc D (limitMMap D f lam γ v r)
    let y₂ : ℝ → ℝ := fun r ↦ phiFunc D (orbitMMap D f lam γ v p₁ r)
    let W : ℝ → ℝ := fun r ↦ (y₁ r - y₂ r) ^ 2
    have hM₂_Ico : ∀ r ∈ Icc s₁ s₂, orbitMMap D f lam γ v p₁ r ∈ Ico 0 1 := fun r hr ↦ by
      obtain ⟨τ, hτ_mem, hSr, hm_oo, _⟩ := hfw.2.1 r ⟨hr.1, hr.2.trans_lt hs₂.2⟩
      rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ_mem.1 hSr]
      exact Ioo_subset_Ico_self hm_oo
    have hy₁_cont : ContinuousOn y₁ (Icc s₁ s₂) :=
      hD.continuousOn_phiFunc.comp hM₁_cont fun _ _ ↦ limitMMap_mem_Ico
    have hy₂_cont : ContinuousOn y₂ (Icc s₁ s₂) :=
      hD.continuousOn_phiFunc.comp hM₂_cont hM₂_Ico
    have hW_cont : ContinuousOn W (Icc s₁ s₂) := ((hy₁_cont.sub hy₂_cont).pow 2)
    have hM₂_der : ∀ r ∈ Ioo s₁ s₂, HasDerivAt (orbitMMap D f lam γ v p₁)
        ((v ^ 2 / γ) * (ell f lam γ r - orbitMMap D f lam γ v p₁ r) /
          (f r * orbitMMap D f lam γ v p₁ r * D (orbitMMap D f lam γ v p₁ r))) r := fun r hr ↦ by
      obtain ⟨τ, hτ_mem, hSr, hm_oo, _⟩ := hfw.2.1 r ⟨hr.1.le, hr.2.trans hs₂.2⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.2 fun h0 ↦
        hr.1.ne (by rw [← hSr, ← h0, phaseOrbit_zero hD hf hp₁])
      have hτ_int : τ ∈ interior J := by
        obtain ⟨τ_r, hτ_r, hSr_r, _, _⟩ := hfw.2.1 s₂ ⟨hs₂.1.le, hs₂.2⟩
        have hτ_lt_r : τ < τ_r := (hfw.1.lt_iff_lt hτ_mem hτ_r).mp (by rw [hSr, hSr_r]; exact hr.2)
        obtain ⟨τ_l, hτ_l, hτ_l_neg⟩ := h0_lt_τ
        exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset
          (Ioo_mem_nhds (hτ_l_neg.trans hτ_pos) hτ_lt_r) fun t ht ↦ by
            have hsub := convex_phaseOrbitDom.segment_subset hτ_l hτ_r.1
            rw [segment_eq_Icc (hτ_l_neg.le.trans hτ_r.2)] at hsub
            exact hsub (Ioo_subset_Icc_self ht)
      have hder := orbitMMap_hasDerivAt hD hf hreg hv hτ_int hSr hm_oo.1
        (interior_orbit_snd_strictMonoOn hD hf hreg hv hp₁_m hp₁_s).injOn
      rwa [← interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ_mem.1 hSr] at hder
    have hW_der : ∀ r ∈ Ioo s₁ s₂,
        HasDerivAt W (-2 * (v ^ 2 / (γ * f r)) * (y₁ r - y₂ r) *
          (limitMMap D f lam γ v r - orbitMMap D f lam γ v p₁ r)) r := fun r hr ↦ by
      have hd1 := limitMMap_phi_hasDerivAt_of_pos hD hf hreg hv ⟨hs₁.1.le, hs₁.2.le⟩ hpos
        ⟨hr.1, hr.2.trans hs₂.2⟩
      obtain ⟨τ, hτ_mem, hSr, hm_oo, _⟩ := hfw.2.1 r ⟨hr.1.le, hr.2.trans hs₂.2⟩
      have hM₂_oo : orbitMMap D f lam γ v p₁ r ∈ Ioo 0 1 := by
        rwa [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ_mem.1 hSr]
      have hd2 : HasDerivAt (fun t ↦ phiFunc D (orbitMMap D f lam γ v p₁ t))
          ((v ^ 2 / (γ * f r)) * (ell f lam γ r - orbitMMap D f lam γ v p₁ r)) r := by
        refine ((hD.hasDerivAt_phiFunc hM₂_oo).comp r (hM₂_der r hr)).congr_deriv ?_
        have hD_ne : D (orbitMMap D f lam γ v p₁ r) ≠ 0 := (hD.pos _ hM₂_oo).ne'
        have hf_ne : f r ≠ 0 := (hf.base.pos r
          ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₁.1.trans hr.1), (hr.2.trans hs₂.2).le⟩).ne'
        field_simp [hγ.ne', hf_ne, hM₂_oo.1.ne', hD_ne]
        exact mul_div_cancel_left₀ _ hM₂_oo.1.ne'
      exact ((hd1.sub hd2).pow 2).congr_deriv (by
        dsimp only [Pi.sub_apply, y₁, y₂, Function.comp_apply]; ring)
    have hW_anti : AntitoneOn W (Icc s₁ s₂) := antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂)
      hW_cont (fun r hr ↦ (hW_der r (by rwa [interior_Icc] at hr)).differentiableAt
        |>.differentiableWithinAt) fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hW_der r hr).deriv]
      have hfr_pos : 0 < f r :=
        hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hs₁.1.trans hr.1), (hr.2.trans hs₂.2).le⟩
      have hmono_phi := hD.strictMonoOn_phiFunc.monotoneOn
      have hprod_nn : 0 ≤ (y₁ r - y₂ r) *
          (limitMMap D f lam γ v r - orbitMMap D f lam γ v p₁ r) := by
        rcases le_total (limitMMap D f lam γ v r) (orbitMMap D f lam γ v p₁ r) with hle | hge
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hmono_phi limitMMap_mem_Ico (hM₂_Ico r (Ioo_subset_Icc_self hr)) hle))
            (sub_nonpos.mpr hle)
        · exact mul_nonneg
            (sub_nonneg.mpr (hmono_phi (hM₂_Ico r (Ioo_subset_Icc_self hr)) limitMMap_mem_Ico hge))
            (sub_nonneg.mpr hge)
      have hc_nn : 0 ≤ 2 * (v ^ 2 / (γ * f r)) := by positivity
      calc -2 * (v ^ 2 / (γ * f r)) * (y₁ r - y₂ r) *
            (limitMMap D f lam γ v r - orbitMMap D f lam γ v p₁ r)
          = -(2 * (v ^ 2 / (γ * f r)) * ((y₁ r - y₂ r) *
              (limitMMap D f lam γ v r - orbitMMap D f lam γ v p₁ r))) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hc_nn hprod_nn)
    have hWs₁ : W s₁ = 0 := by
      have hM₂s₁ : orbitMMap D f lam γ v p₁ s₁ = limitMMap D f lam γ v s₁ := by
        rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
          (zero_mem_phaseOrbitDom hp₁) (congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)),
          phaseOrbit_zero hD hf hp₁]
      dsimp only [W, y₁, y₂]
      rw [hM₂s₁, sub_self, zero_pow two_ne_zero]
    have hWs_le : W s ≤ 0 := hWs₁ ▸ hW_anti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    have hys : y₁ s = y₂ s := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hWs_le (sq_nonneg _)))
    exact hD.strictMonoOn_phiFunc.injOn limitMMap_mem_Ico (hM₂_Ico s hs) hys
  have heq_Ico : ∀ s ∈ Ico s₁ 1, limitMMap D f lam γ v s = orbitMMap D f lam γ v p₁ s := fun s hs ↦
    heq_on_Icc (s₂ := (s + 1) / 2) ⟨hs.1.trans_lt (by linarith [hs.2]), by linarith [hs.2]⟩
      s ⟨hs.1, by linarith [hs.2]⟩
  rcases hfw.2.2 with ⟨τ₁, hτ₁_pos, hJ_eq, hSτ₁, hmτ₁⟩ | ⟨hIci, hlim, hbounds⟩
  · exfalso
    let t_n : ℕ → ℝ := fun n ↦ τ₁ - τ₁ / ((n : ℝ) + 2)
    have ht_mem (n : ℕ) : t_n n ∈ Ioo 0 τ₁ := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
      refine ⟨sub_pos.mpr (div_lt_self hτ₁_pos (by linarith)),
        sub_lt_self τ₁ (div_pos hτ₁_pos (by linarith))⟩
    have ht_lim : Tendsto t_n atTop (𝓝 τ₁) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := τ₁)).sub
        ((tendsto_const_nhds (x := τ₁)).div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hJ_sub : Icc 0 τ₁ ⊆ J := fun t ht ↦ (inter_subset_left : J ∩ Ici 0 ⊆ J) (hJ_eq ▸ ht)
    have horb_cont : ContinuousOn orb (Icc 0 τ₁) := fun t ht ↦
      (phaseOrbit_hasDerivWithinAt hD hf (hJ_sub ht)).continuousWithinAt.mono hJ_sub
    have hS_lim : Tendsto (fun n ↦ (orb (t_n n)).2) atTop (𝓝[≤] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hSτ₁ ▸ (continuous_snd.continuousAt.comp_continuousWithinAt
        (horb_cont τ₁ ⟨hτ₁_pos.le, le_rfl⟩)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (ht_mem n))),
        Eventually.of_forall fun n ↦ (mem_phaseRect_iff.mp
          (phaseOrbit_mem_phaseRect (hJ_sub (Ioo_subset_Icc_self (ht_mem n))))).2.2⟩
    have hM_lim1 : Tendsto (fun n ↦ limitMMap D f lam γ v (orb (t_n n)).2) atTop (𝓝 0) :=
      (limitMMap_tendsto_one hD hf hreg hv).comp hS_lim
    have hM_eq_n (n : ℕ) : limitMMap D f lam γ v (orb (t_n n)).2 = (orb (t_n n)).1 := by
      have ht_J : t_n n ∈ J ∩ Ici 0 := hJ_eq ▸ Ioo_subset_Icc_self (ht_mem n)
      have hs_ico : (orb (t_n n)).2 ∈ Ico s₁ 1 := by
        have h0_J : (0 : ℝ) ∈ J ∩ Ici 0 := hJ_eq ▸ ⟨le_rfl, hτ₁_pos.le⟩
        have hτ₁_J : τ₁ ∈ J ∩ Ici 0 := hJ_eq ▸ ⟨hτ₁_pos.le, le_rfl⟩
        exact ⟨by simpa [orb, phaseOrbit_zero hD hf hp₁] using
            hfw.1.monotoneOn h0_J ht_J (ht_mem n).1.le,
          hSτ₁ ▸ hfw.1 ht_J hτ₁_J (ht_mem n).2⟩
      rw [heq_Ico _ hs_ico]
      exact interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s ht_J.1 rfl
    have hM_lim2 : Tendsto (fun n ↦ limitMMap D f lam γ v (orb (t_n n)).2) atTop
        (𝓝 (orb τ₁).1) :=
      ((continuous_fst.continuousAt.comp_continuousWithinAt
        (horb_cont τ₁ ⟨hτ₁_pos.le, le_rfl⟩)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (ht_mem n)))).congr
        fun n ↦ (hM_eq_n n).symm
    exact hmτ₁.1.ne' (tendsto_nhds_unique hM_lim2 hM_lim1)
  · refine ⟨hIci, hlim, hbounds, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [limitMMap_one hD hf hreg hv, interior_orbitMMap_eq_zero_of_not_mem]
      rintro ⟨τ, hτ, hS1⟩
      rcases le_or_gt τ 0 with hτ_le | hτ_gt
      · have h_lt : (orb τ).2 < 1 := by
          rcases eq_or_lt_of_le hτ_le with rfl | hτ_lt
          · dsimp only [orb]; rw [phaseOrbit_zero hD hf hp₁]; exact hs₁.2
          · exact ((hbw.1 ⟨hτ, hτ_le⟩ ⟨zero_mem_phaseOrbitDom hp₁, le_rfl⟩ hτ_lt).trans (by
              change (phaseOrbit D f lam γ v p₁ 0).2 < 1
              rw [phaseOrbit_zero hD hf hp₁]; exact hs₁.2))
        exact h_lt.ne hS1
      · exact (hbounds τ hτ_gt.le).2.2.ne hS1
    · exact heq_Ico s ⟨hs.1, hlt⟩

/-- Backward-time agreement between `limitMMap` and the interior orbit through
`(limitMMap s₁, s₁)` on any interval `[s, s₁]` covered by the interior orbit with `M > 0`. -/
lemma limitMMap_eq_orbitMMap_on_pos_Icc {D f : ℝ → ℝ} {a b κ lam γ v s₁ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₁ : s₁ ∈ Ioo (sMinusInf f lam) 1)
    (hm₁_oo : limitMMap D f lam γ v s₁ ∈ Ioo 0 1)
    (hs_mem : s ∈ Ico (sMinusInf f lam) s₁)
    (hcov : ∀ r ∈ Icc s s₁, ∃ τ ∈ phaseOrbitDom D f lam γ v (limitMMap D f lam γ v s₁, s₁),
      (phaseOrbit D f lam γ v (limitMMap D f lam γ v s₁, s₁) τ).2 = r ∧
      (phaseOrbit D f lam γ v (limitMMap D f lam γ v s₁, s₁) τ).1 ∈ Ioo 0 1) :
    ∀ r ∈ Icc s s₁,
      limitMMap D f lam γ v r = orbitMMap D f lam γ v (limitMMap D f lam γ v s₁, s₁) r := by
  let p₁ := (limitMMap D f lam γ v s₁, s₁)
  let J := phaseOrbitDom D f lam γ v p₁
  let orb := phaseOrbit D f lam γ v p₁
  let M₂ := orbitMMap D f lam γ v p₁
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₁_m : p₁.1 ∈ Ioo 0 1 := hm₁_oo
  have hp₁_s : p₁.2 ∈ Ioo (sMinusInf f lam) 1 := hs₁
  have hp₁ : p₁ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hm₁_oo.1.le, hm₁_oo.2⟩, ⟨hs₁.1.le, hs₁.2.le⟩⟩
  have hstrict := interior_orbit_snd_strictMonoOn hD hf hreg hv hp₁_m hp₁_s
  have hM₂_oo : ∀ r ∈ Icc s s₁, M₂ r ∈ Ioo 0 1 := fun r hr ↦ by
    obtain ⟨τ, hτ, hSr, hm_oo⟩ := hcov r hr
    dsimp only [M₂]
    rwa [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ hSr]
  have hM₂_cont : ContinuousOn M₂ (Icc s s₁) :=
    interior_orbitMMap_continuousOn_of_Icc hD hf hreg hv hp₁_m hp₁_s
      fun r hr ↦ let ⟨τ, hτ, hSr, _⟩ := hcov r hr; ⟨τ, hτ, hSr⟩
  obtain ⟨r_min, hr_min, hm_isMin⟩ := isCompact_Icc.exists_isMinOn
    ⟨s, left_mem_Icc.mpr hs_mem.2.le⟩ hM₂_cont
  let m_min := M₂ r_min
  have hm_min_oo : m_min ∈ Ioo 0 1 := hM₂_oo r_min hr_min
  have hM₂_lt_eps : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc s s₁, M₂ r < epsMMap D f lam γ v ε r := by
    intro ε hε
    have hm₁_lt_ε : M₂ s₁ < epsMMap D f lam γ v ε s₁ := by
      have hM₂_s₁ : M₂ s₁ = limitMMap D f lam γ v s₁ := by
        dsimp only [M₂]
        rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
          (zero_mem_phaseOrbitDom hp₁) (congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)),
          phaseOrbit_zero hD hf hp₁]
      rw [hM₂_s₁]
      have hhalf : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hε.1, (half_lt_self hε.1).trans hε.2⟩
      have hpos_ε : 0 < epsMMap D f lam γ v ε s₁ :=
        hm₁_oo.1.trans_le (limitMMap_le_epsMMap hε)
      exact (limitMMap_le_epsMMap hhalf).trans_lt (epsMMap_strictMono_eps hD hf hreg hv hhalf hε
        (half_lt_self hε.1) ⟨hs₁.1.le, hs₁.2.le⟩ hpos_ε)
    by_contra hnot; push Not at hnot
    obtain ⟨r₀, hr₀, hr₀_ge⟩ := hnot
    let Z : Set ℝ := {r ∈ Icc r₀ s₁ | epsMMap D f lam γ v ε r ≤ M₂ r}
    have hZ_bdd : BddAbove Z := ⟨s₁, fun _ h ↦ h.1.2⟩
    have hsub_r₀ : Icc r₀ s₁ ⊆ Icc (sMinusInf f lam) 1 := fun r hr ↦
      ⟨hs_mem.1.trans (hr₀.1.trans hr.1), hr.2.trans hs₁.2.le⟩
    have hc_diff : ContinuousOn (fun r ↦ epsMMap D f lam γ v ε r - M₂ r) (Icc r₀ s₁) :=
      ((epsMMap_continuousOn hD hf hreg hv hε).mono hsub_r₀).sub
        (hM₂_cont.mono (Icc_subset_Icc_left hr₀.1))
    let r₁ := sSup Z
    have hr₁ : r₁ ∈ Z := by
      have hZ_cl : IsClosed Z := by
        convert hc_diff.preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_Iic (a := (0 : ℝ))) using 1
        ext r; simp [Z]
      exact hZ_cl.csSup_mem ⟨r₀, ⟨le_rfl, hr₀.2⟩, hr₀_ge⟩ hZ_bdd
    have hr₁_lt : r₁ < s₁ := lt_of_le_of_ne hr₁.1.2 fun h ↦ by linarith [h ▸ hr₁.2]
    have hm_eq : epsMMap D f lam γ v ε r₁ = M₂ r₁ := by
      refine le_antisymm hr₁.2 ?_
      have hgt : ∀ r ∈ Ioc r₁ s₁, M₂ r < epsMMap D f lam γ v ε r := fun r hr ↦ by
        by_contra hle; push Not at hle
        exact (le_csSup hZ_bdd ⟨⟨hr₁.1.1.trans hr.1.le, hr.2⟩, hle⟩).not_gt hr.1
      have hle : 𝓝[>] r₁ ≤ 𝓝[Icc r₀ s₁] r₁ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ioi r₁) (Iio_mem_nhds hr₁_lt))
        fun r hr ↦ ⟨hr₁.1.1.trans hr.1.le, hr.2.le⟩)
      exact le_of_tendsto_of_tendsto
        ((hM₂_cont.mono (Icc_subset_Icc_left hr₀.1) r₁ hr₁.1).tendsto.mono_left hle)
        ((((epsMMap_continuousOn hD hf hreg hv hε).mono hsub_r₀) r₁ hr₁.1).tendsto.mono_left hle)
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi r₁) (Iio_mem_nhds hr₁_lt))
          fun r hr ↦ (hgt r ⟨hr.1, hr.2.le⟩).le)
    have hr₁_ss₁ : r₁ ∈ Icc s s₁ := ⟨hr₀.1.trans hr₁.1.1, hr₁.1.2⟩
    obtain ⟨τ₁, hτ₁_dom, hS₁, hm₁_τ⟩ := hcov r₁ hr₁_ss₁
    have hm_M₂ : M₂ r₁ = (orb τ₁).1 :=
      interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ₁_dom hS₁
    have hpos_ε_r₁ : 0 < epsMMap D f lam γ v ε r₁ :=
      hm_eq.symm ▸ (hM₂_oo r₁ hr₁_ss₁).1
    obtain ⟨_, τ₂, hτ₂_dom, hS₂, hm₂_τ, _⟩ := epsMMap_pos_of_le hD hf hreg hv hε hpos_ε_r₁
      ⟨le_rfl, hr₁_lt.le.trans hs₁.2.le⟩
    have hτ₁_neg : τ₁ < 0 := (hstrict.lt_iff_lt hτ₁_dom (zero_mem_phaseOrbitDom hp₁)).mp
      (by rw [hS₁, phaseOrbit_zero hD hf hp₁]; exact hr₁_lt)
    have hpε : (ε, (1 : ℝ)) ∈ phaseRect (sMinusInf f lam) :=
      mem_phaseRect_iff.mpr ⟨⟨hε.1.le, hε.2⟩, ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩⟩
    have hτ₂_le : τ₂ ≤ 0 := phaseOrbitDom_eps_subset_Iic hD hf hreg hv hε hτ₂_dom
    have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_le fun h0 ↦
      (hr₁_lt.trans hs₁.2).ne (by rw [← hS₂, h0, phaseOrbit_zero hD hf hpε])
    have hpt_eq : orb τ₁ = phaseOrbit D f lam γ v (ε, 1) τ₂ :=
      Prod.ext (by rw [← hm_M₂, ← hm₂_τ, hm_eq]) (hS₁.trans hS₂.symm)
    let T := min (-τ₁) (-τ₂)
    have hT_pos : 0 < T := lt_min (neg_pos.mpr hτ₁_neg) (neg_pos.mpr hτ₂_neg)
    have hdom : ∀ p ∈ phaseRect (sMinusInf f lam), p ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p hp ↦
      ⟨(mem_phaseRect_iff.mp hp).1.2, hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hp).2.1⟩
    have hsol₁ : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) 0 T
        (fun t ↦ orb (τ₁ + t)) := by
      have hsub : Icc τ₁ (τ₁ + T) ⊆ J := by
        have h0 := convex_phaseOrbitDom.segment_subset hτ₁_dom (zero_mem_phaseOrbitDom hp₁)
        rw [segment_eq_Icc hτ₁_neg.le] at h0
        exact fun t ht ↦ h0 ⟨ht.1, ht.2.trans (by linarith [min_le_left (-τ₁) (-τ₂)])⟩
      refine ⟨hT_pos.le, fun t ht ↦ hdom _ (phaseOrbit_mem_phaseRect (hsub ⟨by linarith [ht.1],
        by linarith [ht.2]⟩)), fun t ht ↦ ?_⟩
      have hm : MapsTo (fun u : ℝ ↦ τ₁ + u) (Icc 0 T) J :=
        fun u hu ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simpa only [Function.comp_def, one_smul] using
        (phaseOrbit_hasDerivWithinAt hD hf (hm ht)).scomp t
          ((hasDerivAt_id t).const_add τ₁).hasDerivWithinAt hm
    have hsol₂ : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) 0 T
        (fun t ↦ phaseOrbit D f lam γ v (ε, 1) (τ₂ + t)) := by
      have hsub : Icc τ₂ (τ₂ + T) ⊆ phaseOrbitDom D f lam γ v (ε, 1) := by
        have h0 := convex_phaseOrbitDom.segment_subset hτ₂_dom (zero_mem_phaseOrbitDom hpε)
        rw [segment_eq_Icc hτ₂_neg.le] at h0
        exact fun t ht ↦ h0 ⟨ht.1, ht.2.trans (by linarith [min_le_right (-τ₁) (-τ₂)])⟩
      refine ⟨hT_pos.le, fun t ht ↦ hdom _ (phaseOrbit_mem_phaseRect (hsub ⟨by linarith [ht.1],
        by linarith [ht.2]⟩)), fun t ht ↦ ?_⟩
      have hm : MapsTo (fun u : ℝ ↦ τ₂ + u) (Icc 0 T) (phaseOrbitDom D f lam γ v (ε, 1)) :=
        fun u hu ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simpa only [Function.comp_def, one_smul] using
        (phaseOrbit_hasDerivWithinAt hD hf (hm ht)).scomp t
          ((hasDerivAt_id t).const_add τ₂).hasDerivWithinAt hm
    have huniq := ODE.eqOn_Icc_of_locallyLipschitzOn_mem
      (locallyLipschitzOn_geField hD hf.base lam γ v) hsol₁ hsol₂
      ⟨le_rfl, hT_pos.le⟩ (by simpa using hpt_eq) ⟨hT_pos.le, le_rfl⟩
    dsimp only [T] at huniq
    rcases le_total (-τ₁) (-τ₂) with hleT | hleT
    · dsimp only [orb] at huniq
      rw [min_eq_left hleT, add_neg_cancel, phaseOrbit_zero hD hf hp₁] at huniq
      have h_dom2 : τ₂ + -τ₁ ∈ phaseOrbitDom D f lam γ v (ε, 1) := by
        have h0 := convex_phaseOrbitDom.segment_subset hτ₂_dom (zero_mem_phaseOrbitDom hpε)
        rw [segment_eq_Icc hτ₂_neg.le] at h0; exact h0 ⟨by linarith, by linarith⟩
      obtain ⟨_, τ_s₁, hτ_s₁_dom, hS_s₁, hm_s₁, _⟩ := epsMMap_pos_of_le hD hf hreg hv hε hpos_ε_r₁
        ⟨hr₁_lt.le, hs₁.2.le⟩
      have hτ_eq := (eps_orbit_snd_strictMonoOn hD hf hreg hv hε).injOn h_dom2 hτ_s₁_dom
        (by dsimp only [p₁] at huniq; rw [← huniq, hS_s₁])
      rw [hτ_eq] at huniq
      have hm_eq_s₁ : epsMMap D f lam γ v ε s₁ = M₂ s₁ := by
        rw [hm_s₁, ← huniq]
        dsimp only [M₂]
        rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
          (zero_mem_phaseOrbitDom hp₁) (congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)),
          phaseOrbit_zero hD hf hp₁]
      exact hm₁_lt_ε.ne' hm_eq_s₁
    · rw [min_eq_right hleT, add_neg_cancel, phaseOrbit_zero hD hf hpε] at huniq
      have h_dom1 : τ₁ + -τ₂ ∈ J := by
        have h0 := convex_phaseOrbitDom.segment_subset hτ₁_dom (zero_mem_phaseOrbitDom hp₁)
        rw [segment_eq_Icc hτ₁_neg.le] at h0; exact h0 ⟨by linarith, by linarith⟩
      have h_lt1 : (orb (τ₁ + -τ₂)).2 ≤ (orb 0).2 :=
        hstrict.monotoneOn h_dom1 (zero_mem_phaseOrbitDom hp₁) (by linarith)
      dsimp only [orb] at huniq h_lt1
      rw [huniq, phaseOrbit_zero hD hf hp₁] at h_lt1
      exact hs₁.2.not_ge h_lt1
  have hcov_s : ∃ τ_s ∈ J, (orb τ_s).2 = s :=
    let ⟨τ, hτ, hSr, _⟩ := hcov s ⟨le_rfl, hs_mem.2.le⟩; ⟨τ, hτ, hSr⟩
  obtain ⟨τ_s, hτ_s_dom, hS_s⟩ := hcov_s
  have hτ_s_neg : τ_s < 0 := (hstrict.lt_iff_lt hτ_s_dom (zero_mem_phaseOrbitDom hp₁)).mp
    (by rw [hS_s, phaseOrbit_zero hD hf hp₁]; exact hs_mem.2)
  have hM₂_der : ∀ r ∈ Ioo s s₁, HasDerivAt M₂
      ((v ^ 2 / γ) * (ell f lam γ r - M₂ r) / (f r * M₂ r * D (M₂ r))) r := fun r hr ↦ by
    obtain ⟨τ_r, hτ_r_dom, hS_r, hm_r⟩ := hcov r (Ioo_subset_Icc_self hr)
    have hτ_gt : τ_s < τ_r :=
      (hstrict.lt_iff_lt hτ_s_dom hτ_r_dom).mp (by rw [hS_s, hS_r]; exact hr.1)
    have hτ_lt : τ_r < 0 := (hstrict.lt_iff_lt hτ_r_dom (zero_mem_phaseOrbitDom hp₁)).mp
      (by rw [hS_r, phaseOrbit_zero hD hf hp₁]; exact hr.2)
    have hτ_int : τ_r ∈ interior J := mem_interior_iff_mem_nhds.mpr <| mem_of_superset
      (Ioo_mem_nhds hτ_gt hτ_lt) fun t ht ↦ by
        have hsub := convex_phaseOrbitDom.segment_subset hτ_s_dom (zero_mem_phaseOrbitDom hp₁)
        rw [segment_eq_Icc hτ_s_neg.le] at hsub
        exact hsub (Ioo_subset_Icc_self ht)
    have hder := orbitMMap_hasDerivAt hD hf hreg hv hτ_int hS_r hm_r.1 hstrict.injOn
    rwa [← interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s hτ_r_dom hS_r] at hder
  let K : ℝ := (v ^ 2 / (γ * f (sMinusInf f lam))) * (m_min * D m_min)⁻¹
  have hGronwall : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc s s₁,
      0 ≤ phiFunc D (epsMMap D f lam γ v ε r) - phiFunc D (M₂ r) ∧
      phiFunc D (epsMMap D f lam γ v ε r) - phiFunc D (M₂ r) ≤
        Real.exp (K * (s₁ - r)) *
          (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁)) := by
    intro ε hε
    let y₂ : ℝ → ℝ := fun r ↦ phiFunc D (M₂ r)
    let yε : ℝ → ℝ := fun r ↦ phiFunc D (epsMMap D f lam γ v ε r)
    let u : ℝ → ℝ := fun r ↦ yε r - y₂ r
    have hu_nn : ∀ r ∈ Icc s s₁, 0 ≤ u r := fun r hr ↦ sub_nonneg.mpr <|
      hD.strictMonoOn_phiFunc.monotoneOn (Ioo_subset_Ico_self (hM₂_oo r hr))
        epsMMap_mem_Ico (hM₂_lt_eps ε hε r hr).le
    have hy₂_cont : ContinuousOn y₂ (Icc s s₁) :=
      hD.continuousOn_phiFunc.comp hM₂_cont fun r hr ↦ Ioo_subset_Ico_self (hM₂_oo r hr)
    have hyε_cont : ContinuousOn yε (Icc s s₁) := hD.continuousOn_phiFunc.comp
      ((epsMMap_continuousOn hD hf hreg hv hε).mono fun r hr ↦
        ⟨hs_mem.1.trans hr.1, hr.2.trans hs₁.2.le⟩)
      fun _ _ ↦ epsMMap_mem_Ico
    let w : ℝ → ℝ := fun r ↦ Real.exp (K * r) * u r
    have hw_cont : ContinuousOn w (Icc s s₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hyε_cont.sub hy₂_cont)
    have hw_der : ∀ r ∈ Ioo s s₁, HasDerivAt w
        (Real.exp (K * r) * (K * u r - (v ^ 2 / (γ * f r)) *
          (epsMMap D f lam γ v ε r - M₂ r))) r := fun r hr ↦ by
      have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 := ⟨hs_mem.1.trans_lt hr.1, hr.2.trans hs₁.2⟩
      have hpos_ε_r : 0 < epsMMap D f lam γ v ε r :=
        (hM₂_oo r (Ioo_subset_Icc_self hr)).1.trans (hM₂_lt_eps ε hε r (Ioo_subset_Icc_self hr))
      have hdε := epsMMap_phi_hasDerivAt hD hf hreg hv hε hr_oo hpos_ε_r
      have hd2 : HasDerivAt (fun t ↦ phiFunc D (M₂ t))
          ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M₂ r)) r := by
        refine ((hD.hasDerivAt_phiFunc (hM₂_oo r (Ioo_subset_Icc_self hr))).comp r
          (hM₂_der r hr)).congr_deriv ?_
        have hD_ne : D (M₂ r) ≠ 0 := (hD.pos _ (hM₂_oo r (Ioo_subset_Icc_self hr))).ne'
        have hf_ne : f r ≠ 0 :=
          (hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans hr_oo.1, hr_oo.2.le⟩).ne'
        field_simp [hγ.ne', hf_ne, (hM₂_oo r (Ioo_subset_Icc_self hr)).1.ne', hD_ne]
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (K * t)) (K * Real.exp (K * r)) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul K).exp
      refine (hexp.mul (hdε.sub hd2)).congr_deriv ?_
      dsimp only [Pi.sub_apply, u, yε, y₂, Function.comp_apply]
      ring
    have hw_mono : MonotoneOn w (Icc s s₁) := monotoneOn_of_deriv_nonneg (convex_Icc s s₁) hw_cont
      (fun r hr ↦ (hw_der r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hw_der r hr).deriv]
        refine mul_nonneg (Real.exp_pos _).le ?_
        have hr_cc := Ioo_subset_Icc_self hr
        have hy₂_pos : 0 < y₂ r := phiFunc_zero D ▸ hD.strictMonoOn_phiFunc
          ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self (hM₂_oo r hr_cc)) (hM₂_oo r hr_cc).1
        have hlt_y : y₂ r ≤ yε r := le_of_lt (hD.strictMonoOn_phiFunc
          (Ioo_subset_Ico_self (hM₂_oo r hr_cc)) epsMMap_mem_Ico (hM₂_lt_eps ε hε r hr_cc))
        have hdiff_le := hD.phiInv_sub_le hy₂_pos hlt_y
        rw [hD.phiInv_phiFunc epsMMap_mem_Ico,
          hD.phiInv_phiFunc (Ioo_subset_Ico_self (hM₂_oo r hr_cc))] at hdiff_le
        have hmin_le : m_min ≤ M₂ r := hm_isMin hr_cc
        have hD_min : m_min * D m_min ≤ M₂ r * D (M₂ r) := mul_le_mul hmin_le
          (hD.monotoneOn (Ioo_subset_Ico_self hm_min_oo) (Ioo_subset_Ico_self (hM₂_oo r hr_cc))
            hmin_le) (hD.pos _ hm_min_oo).le (hM₂_oo r hr_cc).1.le
        have hinv_D : (M₂ r * D (M₂ r))⁻¹ ≤ (m_min * D m_min)⁻¹ :=
          inv_anti₀ (mul_pos hm_min_oo.1 (hD.pos _ hm_min_oo)) hD_min
        have hfs_pos : 0 < f (sMinusInf f lam) :=
          hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1, hf.sMinusInf_mem_Ioo_one.2.le⟩
        have hf_le : f (sMinusInf f lam) ≤ f r := hf.base.monotoneOn
          ⟨hf.sMinusInf_mem_Ioo.1.le, hf.sMinusInf_mem_Ioo_one.2.le⟩
          ⟨(hf.sMinusInf_mem_Ioo.1.trans_le (hs_mem.1.trans hr.1.le)).le,
            (hr.2.trans hs₁.2).le⟩ (hs_mem.1.trans hr.1.le)
        have hinv_f : v ^ 2 / (γ * f r) ≤ v ^ 2 / (γ * f (sMinusInf f lam)) :=
          div_le_div_of_nonneg_left (sq_nonneg v) (mul_pos hγ hfs_pos)
            (mul_le_mul_of_nonneg_left hf_le hγ.le)
        have h1 : (v ^ 2 / (γ * f r)) * (epsMMap D f lam γ v ε r - M₂ r) ≤
            (v ^ 2 / (γ * f r)) * ((M₂ r * D (M₂ r))⁻¹ * u r) :=
          mul_le_mul_of_nonneg_left hdiff_le (div_nonneg (sq_nonneg v)
            (mul_pos hγ (hfs_pos.trans_le hf_le)).le)
        have h2 : (v ^ 2 / (γ * f r)) * ((M₂ r * D (M₂ r))⁻¹ * u r) ≤ K * u r := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hinv_f hinv_D (inv_nonneg.mpr
            (mul_pos (hM₂_oo r hr_cc).1 (hD.pos _ (hM₂_oo r hr_cc))).le) (div_nonneg (sq_nonneg v)
              (mul_pos hγ hfs_pos).le)) (hu_nn r hr_cc)
        linarith
    intro r hr
    refine ⟨hu_nn r hr, ?_⟩
    have hle := hw_mono hr ⟨hs_mem.2.le, le_rfl⟩ hr.2
    have hdiv := div_le_div_of_nonneg_right hle (Real.exp_pos (K * r)).le
    rw [mul_div_cancel_left₀ _ (Real.exp_pos (K * r)).ne'] at hdiv
    dsimp only [u, yε, y₂] at hdiv ⊢
    calc phiFunc D (epsMMap D f lam γ v ε r) - phiFunc D (M₂ r)
        ≤ (Real.exp (K * s₁) *
            (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁))) / Real.exp (K * r) := hdiv
      _ = (Real.exp (K * s₁) / Real.exp (K * r)) *
            (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁)) := by ring
      _ = Real.exp (K * (s₁ - r)) *
            (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁)) := by
          rw [← Real.exp_sub, ← mul_sub]
  intro r hr
  have hr_cc : r ∈ Icc (sMinusInf f lam) 1 := ⟨hs_mem.1.trans hr.1, hr.2.trans hs₁.2.le⟩
  have hlim_r : Tendsto (fun ε ↦ phiFunc D (epsMMap D f lam γ v ε r) - phiFunc D (M₂ r))
      (𝓝[>] 0) (𝓝 (phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M₂ r))) :=
    ((hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_epsMMap_limitMMap hD hf hreg hv hr_cc)
        (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))).sub_const _
  have hM₂_s₁ : M₂ s₁ = limitMMap D f lam γ v s₁ := by
    dsimp only [M₂]
    rw [interior_orbitMMap_eq_of_mem_dom hD hf hreg hv hp₁_m hp₁_s
      (zero_mem_phaseOrbitDom hp₁) (congrArg Prod.snd (phaseOrbit_zero hD hf hp₁)),
      phaseOrbit_zero hD hf hp₁]
  have hlim_s₁ : Tendsto (fun ε ↦ Real.exp (K * (s₁ - r)) *
      (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε ↦ Real.exp (K * (s₁ - r)) *
        (phiFunc D (epsMMap D f lam γ v ε s₁) - phiFunc D (M₂ s₁))) (𝓝[>] 0)
        (𝓝 (Real.exp (K * (s₁ - r)) *
          (phiFunc D (limitMMap D f lam γ v s₁) - phiFunc D (M₂ s₁)))) :=
      tendsto_const_nhds.mul (((hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_epsMMap_limitMMap hD hf hreg hv ⟨hs₁.1.le, hs₁.2.le⟩)
          (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))).sub_const (phiFunc D (M₂ s₁)))
    rwa [← hM₂_s₁, sub_self, mul_zero] at h
  have hge0 : 0 ≤ phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M₂ r) :=
    ge_of_tendsto hlim_r (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun ε hε ↦ (hGronwall ε hε r hr).1)
  have hle0 : phiFunc D (limitMMap D f lam γ v r) - phiFunc D (M₂ r) ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_r hlim_s₁ (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun ε hε ↦ (hGronwall ε hε r hr).2)
  exact hD.strictMonoOn_phiFunc.injOn limitMMap_mem_Ico
    (Ioo_subset_Ico_self (hM₂_oo r hr)) (sub_eq_zero.mp (le_antisymm hle0 hge0))

end OrbitIdentification

end Papers.arxiv_2202_07748
