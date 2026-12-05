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

public import Papers.arxiv_2202_07748.ZetaMap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Boundary Behaviour of $\zeta$ at `orbitExitS`

Asymptotic bounds for `limitMMap` and `phiFunc` near zero, divergence of `zetaMap` to $-\infty$
at $(0, s_{-\infty})$, and improper integrability / continuity of `zetaMap` at interior exit
points `orbitExitS` in Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.phiFunc_le_const_mul_rpow_near_zero`
* `Papers.arxiv_2202_07748.zetaMap_tendsto_atBot_of_exitS_eq`
* `Papers.arxiv_2202_07748.limitMMap_inv_integrableOn_of_exitS`
* `Papers.arxiv_2202_07748.zetaMap_tendsto_exitS`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, , `ms.tex:774-785`): boundary behaviour
    of $\zeta(s)$ as $s \searrow s_0$, establishing finite entry $\underline{\xi} \in \mathbb{R}^-$
    when $s_0 > s_{-\infty}$ or $\mathfrak{M}(s_{-\infty}) > 0$ and $\underline{\xi} = -\infty$
    when connecting to the equilibrium $(0, s_{-\infty})$.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

section ZetaBoundary

private lemma limitMMap_le_ell_of_zero_sMinusInf {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    ∀ s ∈ Ioo (sMinusInf f lam) (sM f lam), limitMMap D f lam γ v s ≤ ell f lam γ s := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  intro s hs
  by_contra hgt; push Not at hgt
  let m_s := limitMMap D f lam γ v s
  let m_half := (ell f lam γ s + m_s) / 2
  have hm_half_gt : ell f lam γ s < m_half := by dsimp [m_half]; linarith
  have hm_half_lt : m_half < m_s := by dsimp [m_half]; linarith
  have hm_half_pos : 0 < m_half :=
    (hf.ell_pos_on_Ioo hγ s ⟨hs.1, hs.2.trans hf.sM_mem_Ioo.2⟩).trans hm_half_gt
  let Z : Set ℝ := {r ∈ Icc (sMinusInf f lam) s | limitMMap D f lam γ v r ≤ m_half}
  have hcont : ContinuousOn (limitMMap D f lam γ v) (Icc (sMinusInf f lam) s) :=
    (limitMMap_continuousOn hD hf hreg hv).mono
      (Icc_subset_Icc_right (hs.2.trans hf.sM_mem_Ioo.2).le)
  have hZ_cl : IsClosed Z := by
    convert hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := m_half)) using 1
    ext r; simp [Z]
  have hsi_Z : sMinusInf f lam ∈ Z := ⟨⟨le_rfl, hs.1.le⟩, h0 ▸ hm_half_pos.le⟩
  let r₁ := sSup Z
  have hr₁_Z : r₁ ∈ Z := hZ_cl.csSup_mem ⟨sMinusInf f lam, hsi_Z⟩ ⟨s, fun _ h ↦ h.1.2⟩
  have hr₁_lt : r₁ < s := lt_of_le_of_ne hr₁_Z.1.2 fun h ↦ by linarith [h ▸ hr₁_Z.2]
  have hr₁_gt : ∀ r ∈ Ioc r₁ s, m_half < limitMMap D f lam γ v r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup (⟨s, fun _ q ↦ q.1.2⟩ : BddAbove Z)
      ⟨⟨hr₁_Z.1.1.trans hr.1.le, hr.2⟩, hle⟩).not_gt hr.1
  have hr₁_eq : limitMMap D f lam γ v r₁ = m_half := by
    refine le_antisymm hr₁_Z.2 ?_
    have hle : 𝓝[>] r₁ ≤ 𝓝[Icc (sMinusInf f lam) s] r₁ := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi r₁) (Iio_mem_nhds hr₁_lt))
        fun r hr ↦ ⟨hr₁_Z.1.1.trans hr.1.le, hr.2.le⟩)
    exact ge_of_tendsto ((hcont r₁ hr₁_Z.1).tendsto.mono_left hle)
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi r₁) (Iio_mem_nhds hr₁_lt))
        fun r hr ↦ (hr₁_gt r ⟨hr.1, hr.2.le⟩).le)
  have hr₁_gt_si : sMinusInf f lam < r₁ := lt_of_le_of_ne hr₁_Z.1.1 fun h ↦ by
    linarith [h ▸ hr₁_eq, h0, hm_half_pos]
  have hΦ_cont : ContinuousOn (fun r ↦ phiFunc D (limitMMap D f lam γ v r)) (Icc r₁ s) :=
    hD.continuousOn_phiFunc.comp (hcont.mono (Icc_subset_Icc_left hr₁_Z.1.1))
      fun _ _ ↦ limitMMap_mem_Ico
  have hΦ_anti : AntitoneOn (fun r ↦ phiFunc D (limitMMap D f lam γ v r)) (Icc r₁ s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r₁ s) hΦ_cont (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 :=
        ⟨hr₁_gt_si.trans hr.1, (hr.2.trans hs.2).trans hf.sM_mem_Ioo.2⟩
      exact (limitMMap_phi_hasDerivAt hD hf hreg hv hr_oo
        (hm_half_pos.trans (hr₁_gt r (Ioo_subset_Ioc_self hr)))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 :=
        ⟨hr₁_gt_si.trans hr.1, (hr.2.trans hs.2).trans hf.sM_mem_Ioo.2⟩
      have hm_pos : 0 < limitMMap D f lam γ v r :=
        hm_half_pos.trans (hr₁_gt r (Ioo_subset_Ioc_self hr))
      rw [(limitMMap_phi_hasDerivAt hD hf hreg hv hr_oo hm_pos).deriv]
      have hell_lt : ell f lam γ r ≤ ell f lam γ s := (hf.strictMonoOn_ell_left hγ).monotoneOn
        ⟨hf.sMinusInf_mem_Ioo.1.trans hr_oo.1, (hr.2.trans hs.2).le⟩
        ⟨hf.sMinusInf_mem_Ioo.1.trans hs.1, hs.2.le⟩ hr.2.le
      have hf_pos : 0 < f r := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans hr_oo.1, hr_oo.2.le⟩
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg v) (mul_pos hγ hf_pos).le)
        (by linarith [hr₁_gt r (Ioo_subset_Ioc_self hr)])
  have hΦ_le := hΦ_anti (left_mem_Icc.mpr hr₁_lt.le) (right_mem_Icc.mpr hr₁_lt.le) hr₁_lt.le
  dsimp only at hΦ_le
  rw [hr₁_eq] at hΦ_le
  have hm_half_ico : m_half ∈ Ico (0 : ℝ) 1 :=
    ⟨hm_half_pos.le, hm_half_lt.trans limitMMap_mem_Ico.2⟩
  exact (hD.strictMonoOn_phiFunc hm_half_ico limitMMap_mem_Ico hm_half_lt).not_ge hΦ_le

/-- When `orbitExitS = sMinusInf f lam` and `limitMMap (sMinusInf f lam) = 0`, we have
$\zeta(s) \to -\infty$ as $s \searrow s_{-\infty}$ (so $\underline{\xi} = -\infty$). -/
theorem zetaMap_tendsto_atBot_of_exitS_eq {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hex : orbitExitS D f lam γ v = sMinusInf f lam)
    (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    Tendsto (zetaMap D f lam γ v) (𝓝[>] (sMinusInf f lam)) atBot := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let s_m := (sMinusInf f lam + sM f lam) / 2
  have hs_m_gt : sMinusInf f lam < s_m := by
    dsimp [s_m]; linarith [hf.sMinusInf_mem_Ioo.2]
  have hs_m_lt_sM : s_m < sM f lam := by dsimp [s_m]; linarith [hf.sMinusInf_mem_Ioo.2]
  have hs_m_oo : s_m ∈ Ioo (sMinusInf f lam) 1 := ⟨hs_m_gt, hs_m_lt_sM.trans hf.sM_mem_Ioo.2⟩
  have hsub_oc : Icc (sMinusInf f lam) s_m ⊆ Ioc 0 1 := fun r hr ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le hr.1, hr.2.trans hs_m_oo.2.le⟩
  have hcont_ell : ContinuousOn (ell f lam γ) (Icc (sMinusInf f lam) s_m) :=
    (hf.base.continuousOn_ell lam γ).mono hsub_oc
  have hcont_ell' : ContinuousOn (fun r ↦ γ⁻¹ * (-1 + lam / f r)) (Icc (sMinusInf f lam) s_m) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun r hr ↦ (hf.base.pos r (hsub_oc hr)).ne'))
  obtain ⟨L_max, _, hL_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨sMinusInf f lam, left_mem_Icc.mpr hs_m_gt.le⟩ (ContinuousOn.abs hcont_ell')
  let C : ℝ := max 1 |γ⁻¹ * (-1 + lam / f L_max)|
  have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
  have hell_lip : ∀ r ∈ Ioc (sMinusInf f lam) s_m, ell f lam γ r ≤ C * (r - sMinusInf f lam) := by
    intro r hr
    obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ell f lam γ)
      (fun t ↦ γ⁻¹ * (-1 + lam / f t)) hr.1 (hcont_ell.mono (Icc_subset_Icc_right hr.2))
      fun t ht ↦ by
        have ht_oo : t ∈ Ioo 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans ht.1,
          (ht.2.trans_le hr.2).trans hs_m_oo.2⟩
        exact ((hf.base.hasDerivWithinAt_ell lam γ (Ioo_subset_Ioc_self ht_oo)).hasDerivAt
          (mem_of_superset (Ioo_mem_nhds ht_oo.1 ht_oo.2) Ioo_subset_Ioc_self)).congr_deriv
          (by ring)
    have hc_mem : c ∈ Icc (sMinusInf f lam) s_m := ⟨hc_oo.1.le, hc_oo.2.le.trans hr.2⟩
    have hc_le : γ⁻¹ * (-1 + lam / f c) ≤ C := (le_abs_self _).trans
      ((hL_max hc_mem).trans (le_max_right _ _))
    have hmul : (ell f lam γ r - ell f lam γ (sMinusInf f lam)) / (r - sMinusInf f lam) ≤ C :=
      hc_eq ▸ hc_le
    rw [hf.ell_sMinusInf, sub_zero, div_le_iff₀ (sub_pos.mpr hr.1)] at hmul
    exact hmul
  let K : ℝ := (v / γ) / (f 1 * C)
  have hK_pos : 0 < K :=
    div_pos (div_pos hv hγ) (mul_pos (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩) hC_pos)
  have hbound : ∀ s ∈ Ioo (sMinusInf f lam) s_m,
      zetaMap D f lam γ v s ≤ zetaMap D f lam γ v s_m -
        K * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam)) := fun s hs ↦ by
    have hs_oo : s ∈ Ioo (sMinusInf f lam) 1 := ⟨hs.1, hs.2.trans hs_m_oo.2⟩
    have hs_pos : 0 < limitMMap D f lam γ v s :=
      limitMMap_pos_of_orbitExitS_lt hD hf hreg hv (hex ▸ hs_oo)
    have hsub_eq := zetaMap_sub_eq hD hf hreg hv hs_oo hs_m_oo hs.2.le hs_pos
    have hi1 : IntervalIntegrable (fun ρ ↦ (f 1 * C * (ρ - sMinusInf f lam))⁻¹) volume s s_m := by
      have hpos_diff : ∀ ρ ∈ uIcc s s_m, ρ - sMinusInf f lam ≠ 0 := fun ρ hρ ↦ by
        rw [uIcc_of_le hs.2.le] at hρ
        exact (sub_pos.mpr (hs.1.trans_le hρ.1)).ne'
      exact (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).inv₀
        fun ρ hρ ↦ mul_ne_zero (mul_ne_zero (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩).ne'
          hC_pos.ne') (hpos_diff ρ hρ))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹) volume s s_m := by
      have hsub_ss : Icc s s_m ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
        ⟨hs.1.trans_le hρ.1, hρ.2.trans_lt hs_m_oo.2⟩
      have hcont : ContinuousOn (fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹) (Icc s s_m) :=
        ContinuousOn.inv₀ ((hf.base.continuousOn.mono fun ρ hρ ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub_ss hρ).1).le, (hsub_ss hρ).2.le⟩).mul
          ((limitMMap_continuousOn hD hf hreg hv).mono (hsub_ss.trans Ioo_subset_Icc_self)))
          fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_ss hρ).1,
            (hsub_ss hρ).2.le⟩) (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv
            (hex ▸ hsub_ss hρ))).ne'
      exact (uIcc_of_le hs.2.le ▸ hcont).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hs.2.le hi1 hi2 fun ρ hρ ↦ by
      have hρ_ioc : ρ ∈ Ioc (sMinusInf f lam) s_m := ⟨hs.1.trans_le hρ.1, hρ.2⟩
      have hρ_oo : ρ ∈ Ioo (sMinusInf f lam) 1 := ⟨hρ_ioc.1, hρ_ioc.2.trans_lt hs_m_oo.2⟩
      have hM_pos : 0 < limitMMap D f lam γ v ρ :=
        limitMMap_pos_of_orbitExitS_lt hD hf hreg hv (hex ▸ hρ_oo)
      have hM_le : limitMMap D f lam γ v ρ ≤ C * (ρ - sMinusInf f lam) :=
        (limitMMap_le_ell_of_zero_sMinusInf hD hf hreg hv h0 ρ
          ⟨hρ_ioc.1, hρ_ioc.2.trans_lt hs_m_lt_sM⟩).trans (hell_lip ρ hρ_ioc)
      have hf_le : f ρ ≤ f 1 := hf.base.monotoneOn
        ⟨(hf.sMinusInf_mem_Ioo.1.trans hρ_oo.1).le, hρ_oo.2.le⟩ ⟨zero_le_one, le_rfl⟩ hρ_oo.2.le
      have hf_pos : 0 < f ρ := hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans hρ_oo.1, hρ_oo.2.le⟩
      rw [mul_assoc]
      exact inv_anti₀ (mul_pos hf_pos hM_pos)
        (mul_le_mul hf_le hM_le hM_pos.le (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩).le)
    have hlog_eq : ∫ ρ in s..s_m, (f 1 * C * (ρ - sMinusInf f lam))⁻¹ =
        (f 1 * C)⁻¹ * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam)) := by
      rw [intervalIntegral.integral_congr (g := fun ρ ↦ (f 1 * C)⁻¹ * (ρ - sMinusInf f lam)⁻¹)
        fun ρ _ ↦ by dsimp only; rw [mul_inv], intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t⁻¹) (sMinusInf f lam),
        integral_inv_of_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs_m_gt)]
    have hmul : K * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam)) ≤
        (v / γ) * ∫ ρ in s..s_m, (f ρ * limitMMap D f lam γ v ρ)⁻¹ := by
      calc K * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam))
          = (v / γ) * ((f 1 * C)⁻¹ *
              Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam))) := by
            dsimp only [K]; ring
        _ ≤ (v / γ) * ∫ ρ in s..s_m, (f ρ * limitMMap D f lam γ v ρ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hlog_eq ▸ hmono) (div_pos hv hγ).le
    linarith
  have hlog_lim : Tendsto (fun s ↦ zetaMap D f lam γ v s_m -
      K * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam)))
      (𝓝[>] (sMinusInf f lam)) atBot := by
    have hsub_pos : Tendsto (fun s : ℝ ↦ s - sMinusInf f lam) (𝓝[>] (sMinusInf f lam)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨sub_self (sMinusInf f lam) ▸
        ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds),
        eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr hs⟩
    have hdiv_top : Tendsto (fun s : ℝ ↦ (s_m - sMinusInf f lam) / (s - sMinusInf f lam))
        (𝓝[>] (sMinusInf f lam)) atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hs_m_gt) (tendsto_inv_nhdsGT_zero.comp hsub_pos)
    have hKlog : Tendsto (fun s ↦ K * Real.log ((s_m - sMinusInf f lam) / (s - sMinusInf f lam)))
        (𝓝[>] (sMinusInf f lam)) atTop :=
      Tendsto.const_mul_atTop hK_pos (Real.tendsto_log_atTop.comp hdiv_top)
    exact (tendsto_atBot_add_const_left (𝓝[>] (sMinusInf f lam)) (zetaMap D f lam γ v s_m)
      (tendsto_neg_atBot_iff.mpr hKlog)).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  refine tendsto_atBot_mono' (𝓝[>] (sMinusInf f lam)) ?_ hlog_lim
  filter_upwards [inter_mem_nhdsWithin (Ioi (sMinusInf f lam)) (Iio_mem_nhds hs_m_gt)] with s hs
  exact hbound s hs

/-- Upper asymptotic bound $\Phi(m) \le C \, m^{a + 2}$ near $m = 0$. -/
theorem phiFunc_le_const_mul_rpow_near_zero {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) :
    ∃ L₀ > (0 : ℝ), ∃ m₀ ∈ Ioo (0 : ℝ) 1, ∀ m ∈ Ico 0 m₀,
      phiFunc D m ≤ ((L₀ + 1) / (a + 2)) * m ^ (a + 2) := by
  obtain ⟨L₀, hL₀_pos, hlim⟩ := hD.tendsto_zero_ratio
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (Iio_mem_nhds (lt_add_one L₀)))
  let m₀ := min (δ / 2) (1 / 2)
  have hm₀_mem : m₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ_pos) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨L₀, hL₀_pos, m₀, hm₀_mem, fun m hm ↦ ?_⟩
  have hm_lt1 : m < 1 := hm.2.trans hm₀_mem.2
  have hi1 : IntervalIntegrable (fun ρ ↦ ρ * D ρ) volume 0 m :=
    (continuousOn_id.mul (hD.continuousOn.mono (uIcc_of_le hm.1 ▸ fun ρ hρ ↦
      ⟨hρ.1, hρ.2.trans_lt hm_lt1⟩))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ (L₀ + 1) * ρ ^ (a + 1)) volume 0 m :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun ρ hρ ↦
      Or.inr (by linarith [hD.one_lt_a]))).intervalIntegrable
  have hle_int : phiFunc D m ≤ ∫ ρ in (0 : ℝ)..m, (L₀ + 1) * ρ ^ (a + 1) := by
    rw [phiFunc_apply]
    refine intervalIntegral.integral_mono_on hm.1 hi1 hi2 fun ρ hρ ↦ ?_
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · simp only [zero_mul]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
    · have hρ_ltδ : ρ < δ :=
        (hρ.2.trans_lt hm.2).trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      have hdiv_le : D ρ / ρ ^ a ≤ L₀ + 1 := (hball ⟨Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; exact hρ_ltδ, hρ_pos⟩).le
      rw [Real.rpow_add hρ_pos a 1, Real.rpow_one]
      calc ρ * D ρ = (D ρ / ρ ^ a) * (ρ ^ a * ρ) := by
            field_simp [(Real.rpow_pos_of_pos hρ_pos a).ne']
        _ ≤ (L₀ + 1) * (ρ ^ a * ρ) :=
            mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg (Real.rpow_pos_of_pos hρ_pos a).le
              hρ_pos.le)
  have hpow_int : ∫ ρ in (0 : ℝ)..m, (L₀ + 1) * ρ ^ (a + 1) =
      ((L₀ + 1) / (a + 2)) * m ^ (a + 2) := by
    have ha1 : (-1 : ℝ) < a + 1 := by linarith [hD.one_lt_a]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha1),
      Real.zero_rpow (by linarith), sub_zero, show a + 1 + 1 = a + 2 by ring]
    ring
  exact hpow_int ▸ hle_int

/-- Improper integrability of $(f \mathfrak{M})^{-1}$ on `(orbitExitS, 1)` whenever
$\mathfrak{M}(s_{-\infty}) > 0$ or $s_{-\infty} < s_0$. -/
theorem limitMMap_inv_integrableOn_of_exitS {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v)
    (hcase : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
      sMinusInf f lam < orbitExitS D f lam γ v) :
    IntegrableOn (fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹)
      (Ioo (orbitExitS D f lam γ v) 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let s₀ := orbitExitS D f lam γ v
  have hs₀_ico := orbitExitS_mem_Ico hD hf hreg hv
  let s_r := (s₀ + 1) / 2
  have hs_r_gt : s₀ < s_r := by dsimp [s_r]; linarith [hs₀_ico.2]
  have hs_r_lt1 : s_r < 1 := by dsimp [s_r]; linarith [hs₀_ico.2]
  have hs_r_oo : s_r ∈ Ioo (sMinusInf f lam) 1 := ⟨hs₀_ico.1.trans_lt hs_r_gt, hs_r_lt1⟩
  have hs_r_pos : 0 < limitMMap D f lam γ v s_r :=
    limitMMap_pos_of_orbitExitS_lt hD hf hreg hv ⟨hs_r_gt, hs_r_lt1⟩
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hint_right : IntegrableOn φ (Ioc s_r 1) :=
    (limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv hs_r_oo hs_r_pos).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hint_left : IntegrableOn φ (Ioc s₀ s_r) := by
    rcases hcase with hpos_si | hlt_si
    · have hs₀_eq : s₀ = sMinusInf f lam := orbitExitS_eq_sMinusInf_of_pos hD hf hreg hv hpos_si
      have hsub : Icc s₀ s_r ⊆ Icc (sMinusInf f lam) 1 := fun ρ hρ ↦
        ⟨hs₀_ico.1.trans hρ.1, hρ.2.trans hs_r_lt1.le⟩
      have hφ_cont : ContinuousOn φ (Icc s₀ s_r) := ContinuousOn.inv₀
        ((hf.base.continuousOn.mono fun ρ hρ ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans_le (hsub hρ).1).le, (hsub hρ).2⟩).mul
          ((limitMMap_continuousOn hD hf hreg hv).mono hsub))
        fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub hρ).1,
          (hsub hρ).2⟩) (limitMMap_pos_upward hD hf hreg hv le_rfl (hs₀_eq ▸ hρ.1)
          (hρ.2.trans_lt hs_r_lt1) hpos_si)).ne'
      exact hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hs₀_0 : limitMMap D f lam γ v s₀ = 0 :=
        limitMMap_orbitExitS_eq_zero_of_lt hD hf hreg hv hlt_si
      have hs₀_oo : s₀ ∈ Ioo (sMinusInf f lam) 1 := ⟨hlt_si, hs₀_ico.2⟩
      have hell_pos : 0 < ell f lam γ s₀ := hf.ell_pos_on_Ioo hγ s₀ hs₀_oo
      obtain ⟨L₀, hL₀_pos, m₀, hm₀, hphi_le⟩ := phiFunc_le_const_mul_rpow_near_zero hD
      have hell_cont : ContinuousAt (ell f lam γ) s₀ :=
        (hf.base.continuousOn_ell lam γ).continuousAt
          (mem_of_superset (Ioo_mem_nhds (hf.sMinusInf_mem_Ioo.1.trans hlt_si) hs₀_ico.2)
            Ioo_subset_Ioc_self)
      have hm_cont : ContinuousAt (limitMMap D f lam γ v) s₀ :=
        (limitMMap_continuousOn hD hf hreg hv).continuousAt (Icc_mem_nhds hlt_si hs₀_ico.2)
      have hsub_tend := (hell_cont.sub hm_cont).tendsto
      have hhalf_pos : ell f lam γ s₀ / 2 < (ell f lam γ - limitMMap D f lam γ v) s₀ := by
        change ell f lam γ s₀ / 2 < ell f lam γ s₀ - limitMMap D f lam γ v s₀
        rw [hs₀_0, sub_zero]; exact half_lt_self hell_pos
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hsub_tend (Ioi_mem_nhds hhalf_pos))
          (hm_cont.tendsto (Iio_mem_nhds (hs₀_0.symm ▸ hm₀.1))))
      let s_δ := min s_r (s₀ + δ / 2)
      have hs_δ_gt : s₀ < s_δ := lt_min hs_r_gt (by linarith)
      have hs_δ_le : s_δ ≤ s_r := min_le_left _ _
      have hs_δ_lt1 : s_δ < 1 := hs_δ_le.trans_lt hs_r_lt1
      have hm_small : ∀ ρ ∈ Icc s₀ s_δ,
          ell f lam γ s₀ / 2 ≤ ell f lam γ ρ - limitMMap D f lam γ v ρ ∧
          limitMMap D f lam γ v ρ < m₀ := fun ρ hρ ↦ by
        have hdist : ρ ∈ Metric.ball s₀ δ := Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hρ.1)]
          linarith [hρ.2, min_le_right s_r (s₀ + δ / 2)])
        have hmem := hball hdist
        exact ⟨hmem.1.le, hmem.2⟩
      let c₁ : ℝ := (v ^ 2 / γ) * (ell f lam γ s₀ / (2 * f 1))
      have hc₁_pos : 0 < c₁ := mul_pos (div_pos (sq_pos_of_pos hv) hγ)
        (div_pos hell_pos (mul_pos zero_lt_two (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩)))
      have hphi_lb : ∀ r ∈ Ioc s₀ s_δ, c₁ * (r - s₀) ≤ phiFunc D (limitMMap D f lam γ v r) := by
        intro r hr
        have hc₁_le : ∀ u ∈ Ioo s₀ r,
            c₁ * (r - u) ≤ phiFunc D (limitMMap D f lam γ v r) -
              phiFunc D (limitMMap D f lam γ v u) := fun u hu ↦ by
          have hsub_ur : Icc u r ⊆ Ioo (sMinusInf f lam) 1 := fun ρ hρ ↦
            ⟨hlt_si.trans (hu.1.trans_le hρ.1), (hρ.2.trans hr.2).trans_lt hs_δ_lt1⟩
          have hm_cont_ur := (limitMMap_continuousOn hD hf hreg hv).mono
            (hsub_ur.trans Ioo_subset_Icc_self)
          have hΦ_cont_ur := hD.continuousOn_phiFunc.comp hm_cont_ur fun _ _ ↦ limitMMap_mem_Ico
          let g_ur : ℝ → ℝ :=
            fun ρ ↦ (v ^ 2 / (γ * f ρ)) * (ell f lam γ ρ - limitMMap D f lam γ v ρ)
          have hsub_oc : Icc u r ⊆ Ioc 0 1 := fun ρ hρ ↦
            ⟨hf.sMinusInf_mem_Ioo.1.trans (hsub_ur hρ).1, (hsub_ur hρ).2.le⟩
          have hg_cont_ur : ContinuousOn g_ur (Icc u r) :=
            (continuousOn_const.div (continuousOn_const.mul (hf.base.continuousOn.mono
              (hsub_oc.trans Ioc_subset_Icc_self))) fun ρ hρ ↦
                (mul_pos hγ (hf.base.pos ρ (hsub_oc hρ))).ne').mul
              (((hf.base.continuousOn_ell lam γ).mono hsub_oc).sub hm_cont_ur)
          have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2.le hΦ_cont_ur
            (fun ρ hρ ↦ limitMMap_phi_hasDerivAt hD hf hreg hv
              (hsub_ur (Ioo_subset_Icc_self hρ))
              (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv
                ⟨hu.1.trans hρ.1, lt_trans (lt_of_lt_of_le hρ.2 hr.2) hs_δ_lt1⟩))
            ((uIcc_of_le hu.2.le).symm ▸ hg_cont_ur).intervalIntegrable
          dsimp only [Function.comp_apply] at hFTC
          have hconst_int : c₁ * (r - u) = ∫ _ in u..r, c₁ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hconst_int, ← hFTC]
          refine intervalIntegral.integral_mono_on hu.2.le continuousOn_const.intervalIntegrable
            ((uIcc_of_le hu.2.le).symm ▸ hg_cont_ur).intervalIntegrable fun ρ hρ ↦ ?_
          have hρ_sd : ρ ∈ Icc s₀ s_δ := ⟨hu.1.le.trans hρ.1, hρ.2.trans hr.2⟩
          have hf_le : f ρ ≤ f 1 := hf.base.monotoneOn
            ⟨(hf.sMinusInf_mem_Ioo.1.trans (hsub_ur hρ).1).le, (hsub_ur hρ).2.le⟩
            ⟨zero_le_one, le_rfl⟩ (hsub_ur hρ).2.le
          have hf_pos := hf.base.pos ρ (hsub_oc hρ)
          have hdiff_ge := (hm_small ρ hρ_sd).1
          dsimp only [g_ur, c₁]
          have hinv_le : v ^ 2 / (γ * f 1) ≤ v ^ 2 / (γ * f ρ) :=
            div_le_div_of_nonneg_left (sq_nonneg v) (mul_pos hγ hf_pos)
              (mul_le_mul_of_nonneg_left hf_le hγ.le)
          have hmul_le : (v ^ 2 / γ) * (ell f lam γ s₀ / (2 * f 1)) ≤
              (v ^ 2 / (γ * f ρ)) * (ell f lam γ s₀ / 2) := by
            rw [show (v ^ 2 / γ) * (ell f lam γ s₀ / (2 * f 1)) =
              (v ^ 2 / (γ * f 1)) * (ell f lam γ s₀ / 2) by ring]
            exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
          exact hmul_le.trans (mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg (sq_nonneg v)
            (mul_pos hγ hf_pos).le))
        have hLHS : Tendsto (fun u ↦ c₁ * (r - u)) (𝓝[>] s₀) (𝓝 (c₁ * (r - s₀))) :=
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub
            continuousAt_id.tendsto)).mono_left nhdsWithin_le_nhds
        have hRHS : Tendsto (fun u ↦ phiFunc D (limitMMap D f lam γ v r) -
            phiFunc D (limitMMap D f lam γ v u)) (𝓝[>] s₀)
            (𝓝 (phiFunc D (limitMMap D f lam γ v r))) := by
          have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
          rw [phiFunc_zero] at hΦ0
          have hm_lim : Tendsto (limitMMap D f lam γ v) (𝓝[>] s₀) (𝓝[Ico 0 1] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hs₀_0 ▸ hm_cont.tendsto.mono_left nhdsWithin_le_nhds)
              (Eventually.of_forall fun _ ↦ limitMMap_mem_Ico)
          simpa only [sub_zero, Function.comp_apply] using
            tendsto_const_nhds.sub (hΦ0.comp hm_lim)
        exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ioi s₀) (Iio_mem_nhds hr.1)) fun u hu ↦ hc₁_le u hu)
      let C_φ := (L₀ + 1) / (a + 2)
      have hC_φ_pos : 0 < C_φ := div_pos (by linarith) (by linarith [hD.one_lt_a])
      let C_m := (c₁ / C_φ) ^ (1 / (a + 2))
      have hC_m_pos : 0 < C_m := Real.rpow_pos_of_pos (div_pos hc₁_pos hC_φ_pos) _
      have hm_lb : ∀ r ∈ Ioc s₀ s_δ, C_m * (r - s₀) ^ (1 / (a + 2)) ≤ limitMMap D f lam γ v r :=
        fun r hr ↦ by
        have hr_oo : r ∈ Ioo s₀ 1 := ⟨hr.1, hr.2.trans_lt hs_δ_lt1⟩
        have hm_pos : 0 < limitMMap D f lam γ v r :=
          limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hr_oo
        have h1 : c₁ * (r - s₀) ≤ C_φ * (limitMMap D f lam γ v r) ^ (a + 2) :=
          (hphi_lb r hr).trans (hphi_le _ ⟨hm_pos.le, (hm_small r ⟨hr.1.le, hr.2⟩).2⟩)
        have h2 : (c₁ / C_φ) * (r - s₀) ≤ (limitMMap D f lam γ v r) ^ (a + 2) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hC_φ_pos]; linarith
        have ha2_pos : 0 < a + 2 := by linarith [hD.one_lt_a]
        have hrpow := Real.rpow_le_rpow (mul_nonneg (div_nonneg hc₁_pos.le hC_φ_pos.le)
          (sub_pos.mpr hr.1).le) h2 (inv_pos.mpr ha2_pos).le
        rw [Real.mul_rpow (div_nonneg hc₁_pos.le hC_φ_pos.le) (sub_pos.mpr hr.1).le,
          ← Real.rpow_mul hm_pos.le, mul_inv_cancel₀ ha2_pos.ne', Real.rpow_one] at hrpow
        simpa only [C_m, one_div] using hrpow
      let fs₀ := f s₀
      have hfs₀_pos : 0 < fs₀ := hf.base.pos s₀ ⟨hf.sMinusInf_mem_Ioo.1.trans hlt_si, hs₀_ico.2.le⟩
      let K_bd := (fs₀ * C_m)⁻¹
      have hφ_cont_δ : ContinuousOn φ (Ioc s₀ s_δ) := ContinuousOn.inv₀
        ((hf.base.continuousOn.mono fun ρ (hρ : ρ ∈ Ioc s₀ s_δ) ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hlt_si.trans hρ.1)).le, (hρ.2.trans hs_δ_lt1.le)⟩).mul
          ((limitMMap_continuousOn hD hf hreg hv).mono fun ρ (hρ : ρ ∈ Ioc s₀ s_δ) ↦
            ⟨(hlt_si.trans hρ.1).le, hρ.2.trans hs_δ_lt1.le⟩))
        fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hlt_si.trans hρ.1),
          hρ.2.trans hs_δ_lt1.le⟩) (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv
          ⟨hρ.1, hρ.2.trans_lt hs_δ_lt1⟩)).ne'
      have hint_δ : IntegrableOn φ (Ioc s₀ s_δ) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hs_δ_gt.le).mp
          (TauCeti.intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_right
            (u := -(1 / (a + 2))) (K := K_bd) (by
              have ha2 : 1 < a + 2 := by linarith [hD.one_lt_a]
              linarith [div_lt_one (by linarith : 0 < a + 2) |>.mpr ha2])
            hs_δ_gt.le (hφ_cont_δ.aestronglyMeasurable measurableSet_Ioc)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ ↦ ?_))
        have hρ_oo : ρ ∈ Ioo s₀ 1 := ⟨hρ.1, hρ.2.trans_lt hs_δ_lt1⟩
        have hm_pos := limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hρ_oo
        have hf_ge : fs₀ ≤ f ρ := hf.base.monotoneOn
          ⟨(hf.sMinusInf_mem_Ioo.1.trans hlt_si).le, hs₀_ico.2.le⟩
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hlt_si.trans hρ.1)).le, hρ_oo.2.le⟩ hρ.1.le
        have hmul_ge : fs₀ * (C_m * (ρ - s₀) ^ (1 / (a + 2))) ≤ f ρ * limitMMap D f lam γ v ρ :=
          mul_le_mul hf_ge (hm_lb ρ hρ)
            (mul_nonneg hC_m_pos.le (Real.rpow_nonneg (sub_pos.mpr hρ.1).le _))
            (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hlt_si.trans hρ.1),
              hρ_oo.2.le⟩).le
        have hden_pos : 0 < fs₀ * (C_m * (ρ - s₀) ^ (1 / (a + 2))) :=
          mul_pos hfs₀_pos (mul_pos hC_m_pos (Real.rpow_pos_of_pos (sub_pos.mpr hρ.1) _))
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg
          (hfs₀_pos.trans_le hf_ge).le hm_pos.le))]
        calc (f ρ * limitMMap D f lam γ v ρ)⁻¹ ≤ (fs₀ * (C_m * (ρ - s₀) ^ (1 / (a + 2))))⁻¹ :=
              inv_anti₀ hden_pos hmul_ge
          _ = K_bd * (ρ - s₀) ^ (-(1 / (a + 2))) := by
              rw [Real.rpow_neg (sub_pos.mpr hρ.1).le, mul_inv, mul_inv]; dsimp only [K_bd]
              rw [mul_inv]; ring
      have hint_mid : IntegrableOn φ (Ioc s_δ s_r) := by
        have hsub : Icc s_δ s_r ⊆ Ioo s₀ 1 := fun ρ hρ ↦
          ⟨hs_δ_gt.trans_le hρ.1, hρ.2.trans_lt hs_r_lt1⟩
        have hφ_cont_m : ContinuousOn φ (Icc s_δ s_r) := ContinuousOn.inv₀
          ((hf.base.continuousOn.mono fun ρ hρ ↦
            ⟨(hf.sMinusInf_mem_Ioo.1.trans (hs₀_ico.1.trans_lt (hsub hρ).1)).le,
              (hsub hρ).2.le⟩).mul
            ((limitMMap_continuousOn hD hf hreg hv).mono fun ρ hρ ↦
              ⟨(hs₀_ico.1.trans_lt (hsub hρ).1).le, (hsub hρ).2.le⟩))
          fun ρ hρ ↦ (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans
            (hs₀_ico.1.trans_lt (hsub hρ).1), (hsub hρ).2.le⟩)
            (limitMMap_pos_of_orbitExitS_lt hD hf hreg hv (hsub hρ))).ne'
        exact hφ_cont_m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact (Ioc_union_Ioc_eq_Ioc hs_δ_gt.le hs_δ_le) ▸ hint_δ.union hint_mid
  exact ((Ioc_union_Ioc_eq_Ioc hs_r_gt.le hs_r_lt1.le) ▸
    hint_left.union hint_right).mono_set Ioo_subset_Ioc_self

/-- Continuity from the right of $\zeta$ at `orbitExitS` whenever $\mathfrak{M}(s_{-\infty}) > 0$
or $s_{-\infty} < s_0$. -/
theorem zetaMap_tendsto_exitS {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v)
    (hcase : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
      sMinusInf f lam < orbitExitS D f lam γ v) :
    Tendsto (zetaMap D f lam γ v) (𝓝[>] (orbitExitS D f lam γ v))
      (𝓝 (zetaMap D f lam γ v (orbitExitS D f lam γ v))) := by
  let s₀ := orbitExitS D f lam γ v
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * limitMMap D f lam γ v ρ)⁻¹
  have hint := limitMMap_inv_integrableOn_of_exitS hD hf hreg hv hcase
  have hint_ioc : IntegrableOn φ (Ioc s₀ 1) := hint.congr_set_ae Ioo_ae_eq_Ioc.symm
  let μ := volume.restrict (Ioc s₀ 1)
  have hint_μ : Integrable φ μ := hint_ioc
  have hvol : Tendsto (fun r ↦ μ (Ioc s₀ r)) (𝓝[>] s₀) (𝓝 0) := by
    have hle : ∀ r ∈ Ioo s₀ 1, μ (Ioc s₀ r) ≤ volume (Ioc s₀ r) := fun r _ ↦
      Measure.restrict_le_self (Ioc s₀ r)
    have h0 : Tendsto (fun r : ℝ ↦ volume (Ioc s₀ r)) (𝓝[>] s₀) (𝓝 0) := by
      have hsub0 : Tendsto (fun r : ℝ ↦ r - s₀) (𝓝[>] s₀) (𝓝 0) := by
        simpa only [sub_self, id_eq] using
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi s₀) (a := s₀))).sub
            (tendsto_const_nhds (x := s₀))
      have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
      exact (hz ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hsub0).congr fun r ↦
        (Real.volume_Ioc (a := s₀) (b := r)).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ zero_le)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (orbitExitS_mem_Ico hD hf hreg hv).2) hle)
  have hsub_zero := hint_μ.tendsto_setIntegral_nhds_zero hvol
  have hev : (fun r ↦ zetaMap D f lam γ v s₀ + (v / γ) * ∫ ρ in Ioc s₀ r, φ ρ ∂μ) =ᶠ[𝓝[>] s₀]
      zetaMap D f lam γ v := by
    filter_upwards [Ioo_mem_nhdsGT (orbitExitS_mem_Ico hD hf hreg hv).2] with r hr
    have hr_lt1 : r < 1 := hr.2
    have hμ_eq : ∫ ρ in Ioc s₀ r, φ ρ ∂μ = ∫ ρ in Ioc s₀ r, φ ρ := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
        (Ioc_subset_Ioc_right hr_lt1.le)]
    have hint_r : IntegrableOn φ (Ioc r 1) := hint_ioc.mono_set (Ioc_subset_Ioc_left hr.1.le)
    have hint_sr : IntegrableOn φ (Ioc s₀ r) := hint_ioc.mono_set (Ioc_subset_Ioc_right hr_lt1.le)
    have hdisj : Disjoint (Ioc s₀ r) (Ioc r 1) := by
      rw [disjoint_left]; intro ρ h₁ h₂; exact h₁.2.not_gt h₂.1
    have hsplit : ∫ ρ in Ioc s₀ 1, φ ρ = (∫ ρ in Ioc s₀ r, φ ρ) + ∫ ρ in Ioc r 1, φ ρ := by
      rw [← setIntegral_union hdisj measurableSet_Ioc hint_sr hint_r,
        Ioc_union_Ioc_eq_Ioc hr.1.le hr_lt1.le]
    rw [hμ_eq, zetaMap_apply, zetaMap_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_set Ioo_ae_eq_Ioc, hsplit]
    ring
  simpa only [mul_zero, add_zero] using
    (tendsto_const_nhds.add ((tendsto_const_nhds (x := v / γ)).mul hsub_zero)).congr' hev

end ZetaBoundary

end Papers.arxiv_2202_07748
