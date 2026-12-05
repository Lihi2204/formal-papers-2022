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

public import Papers.arxiv_2202_07748.Reduction

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase-Plane Analysis and Maximal Orbits

Formalization of Section 3.1 of Mitra, Hughes, Sonner, Eberl, and Dockery,
*Travelling waves in a PDE--ODE coupled system with nonlinear diffusion* (`arXiv:2202.07748`):

1. **Equilibria and `{m = 1}` barrier**:
   `geField_eq_zero_iff`, uniform forward and backward $1 - \eta$ barrier bounds on
   `phaseRect`, and `IsReducedTW.exists_upper_bound_lt_one`.
2. **Maximal orbits in `phaseRect`**:
   `phaseOrbit`, `phaseOrbitDom`, uniqueness and differentiability of trajectories in
   `phaseRect`, and the forward/backward exit-or-convergence classification
   (`lemma_orbit_exists_forward`, `lemma_orbit_exists_backward`, `lemma_orbit_exists`).

## Main declarations

* `Papers.arxiv_2202_07748.geField_eq_zero_iff`
* `Papers.arxiv_2202_07748.m_upper_barrier_of_forward`
* `Papers.arxiv_2202_07748.m_upper_barrier_of_backward`
* `Papers.arxiv_2202_07748.IsReducedTW.exists_upper_bound_lt_one`
* `Papers.arxiv_2202_07748.phaseOrbit`, `Papers.arxiv_2202_07748.phaseOrbitDom`
* `Papers.arxiv_2202_07748.lemma_orbit_exists_forward`
* `Papers.arxiv_2202_07748.lemma_orbit_exists_backward`
* `Papers.arxiv_2202_07748.lemma_orbit_exists`

## Source correspondence

- `ms.tex`:
  - Section 3.1: equilibria,
    `m = 1` non-exit barrier, Remark on `M ≤ 1 - ε`, and maximal orbit behavior in
    `phaseRect`.

## Formalization Notes

See `README.md#formalization-notes` for : orbits are formalized
on their maximal time domain inside `phaseRect` (`phaseOrbitDom`), and backward case `(ii)`
explicitly includes asymptotic convergence `(M, S) → (0, s_{-∞})` as `τ → -∞`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Equilibria and the `{m = 1}` Barrier -/

section EquilibriaAndBarrier

private lemma phaseRect_subset_openDom {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    phaseRect (sMinusInf f lam) ⊆ Iio 1 ×ˢ Ioi 0 := fun _ hp ↦
  ⟨(mem_phaseRect_iff.mp hp).1.2, hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hp).2.1⟩

private lemma ell_nonneg_of_mem_Icc {f : ℝ → ℝ} {κ lam γ s : ℝ} (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) (hs : s ∈ Icc (sMinusInf f lam) 1) : 0 ≤ ell f lam γ s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [hf.ell_sMinusInf]
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [ell_one]
    · exact (hf.ell_pos_on_Ioo hγ s ⟨hgt, hlt⟩).le

private lemma ell_le_ell_sM {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) {s : ℝ} (hs : s ∈ Ioc 0 1) : ell f lam γ s ≤ ell f lam γ (sM f lam) := by
  have hsm := hf.sM_mem_Ioo
  rcases le_or_gt s (sM f lam) with hle | hgt
  · exact (hf.strictMonoOn_ell_left hγ).monotoneOn ⟨hs.1, hle⟩ ⟨hsm.1, le_rfl⟩ hle
  · exact (hf.strictAntiOn_ell_right hγ).antitoneOn ⟨le_rfl, hsm.2.le⟩ ⟨hgt.le, hs.2⟩ hgt.le

private lemma geField_fst_abs_le {D f : ℝ → ℝ} {κ lam γ v : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {m s : ℝ}
    (hp : (m, s) ∈ phaseRect (sMinusInf f lam)) :
    |(geField D f lam γ v (m, s)).1| ≤ v * max 1 (ell f lam γ (sM f lam)) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hm := (mem_phaseRect_iff.mp hp).1; have hs := (mem_phaseRect_iff.mp hp).2
  have hell_nn := ell_nonneg_of_mem_Icc hf hγ hs
  have hell_le := ell_le_ell_sM hf hγ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2⟩
  have hC : 1 ≤ max 1 (ell f lam γ (sM f lam)) := le_max_left _ _
  have hE : ell f lam γ s ≤ max 1 (ell f lam γ (sM f lam)) := hell_le.trans (le_max_right _ _)
  rw [geField_apply, ellExt_eq_ell f lam γ hs.2, abs_mul, abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩) hv.le

private lemma geField_snd_pos_of_pos {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {p : ℝ × ℝ} (hp : p ∈ phaseRect (sMinusInf f lam)) (hm : 0 < p.1) :
    0 < (geField D f lam γ v p).2 := by
  have hms := mem_phaseRect_iff.mp hp
  have hs_oc : p.2 ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hms.2.1, hms.2.2⟩
  rw [← Prod.eta p, geField_apply, fExt_of_le_one f hms.2.2, dExt_of_pos D hm]
  exact mul_pos (mul_pos (mul_pos (div_pos hγ hv) (hf.base.pos _ hs_oc)) hm)
    (hD.pos _ ⟨hm, hms.1.2⟩)

private lemma geField_snd_nonneg {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {p : ℝ × ℝ} (hdom : p ∈ Iio 1 ×ˢ Ioi 0) (hm : 0 ≤ p.1) :
    0 ≤ (geField D f lam γ v p).2 := by
  rw [← Prod.eta p, geField_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hγ.le hv.le)
    (hf.base.fExt_pos p.2 hdom.2).le) hm) (hD.dExt_nonneg hdom.1)

/-- Equilibria of `geField` inside `phaseRect (sMinusInf f lam)`: the vector field vanishes at
`p ∈ phaseRect` if and only if `p = (0, sMinusInf f lam)` or `p = (0, 1)`. -/
theorem geField_eq_zero_iff {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p : ℝ × ℝ}
    (hp : p ∈ phaseRect (sMinusInf f lam)) :
    geField D f lam γ v p = 0 ↔ p = (0, sMinusInf f lam) ∨ p = (0, 1) := by
  rcases p with ⟨m, s⟩; have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hms := mem_phaseRect_iff.mp hp
  constructor
  · intro hz
    have h1 : v * (ellExt f lam γ s - m) = 0 := by simpa [geField_apply] using congrArg Prod.fst hz
    have hm_zero : m = 0 := by
      by_contra hm_ne
      exact (geField_snd_pos_of_pos hD hf hγ hv hp
        (lt_of_le_of_ne hms.1.1 (Ne.symm hm_ne))).ne' (congrArg Prod.snd hz)
    subst hm_zero
    rw [ellExt_eq_ell f lam γ hms.2.2, sub_zero, mul_eq_zero, or_iff_right hv.ne'] at h1
    rcases eq_or_lt_of_le hms.2.1 with rfl | hgt
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hms.2.2 with rfl | hlt
      · exact Or.inr rfl
      · exact absurd h1 (hf.ell_pos_on_Ioo hγ s ⟨hgt, hlt⟩).ne'
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · ext
      · simp only [geField_apply, sub_zero, Prod.fst_zero]
        rw [ellExt_eq_ell f lam γ hf.sMinusInf_mem_Ioo_one.2.le, hf.ell_sMinusInf, mul_zero]
      · simp only [geField_apply, Prod.snd_zero, dExt_of_le_zero D le_rfl, mul_zero]
    · ext
      · simp only [geField_apply, sub_zero, Prod.fst_zero]
        rw [ellExt_eq_ell f lam γ le_rfl, ell_one, mul_zero]
      · simp only [geField_apply, Prod.snd_zero, dExt_of_le_zero D le_rfl, mul_zero]

private lemma exists_diffusion_lower_rpow {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ∃ m₀ ∈ Ioo (0 : ℝ) 1, ∃ c > (0 : ℝ), ∀ m ∈ Ico m₀ 1, c * (1 - m) ^ (-b) ≤ D m := by
  obtain ⟨L₁, hL₁, hlim⟩ := hD.tendsto_one_mul
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (Ici_mem_nhds (half_lt_self hL₁)))
  let m₀ : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨m₀, ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩, L₁ / 2,
    half_pos hL₁, fun m hm ↦ ?_⟩
  have h1m : 0 < 1 - m := sub_pos.mpr hm.2
  rw [Real.rpow_neg h1m.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h1m b), mul_comm]
  exact hball ⟨Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1m]
    linarith [hm.1, le_max_right (1 / 2 : ℝ) (1 - δ / 2), hδ], hm.2⟩

private lemma m_upper_barrier_of_localODESol_aux {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {M₀ : ℝ} (hM₀ : M₀ < 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ (σ : ℝ), |σ| = 1 → ∀ {T : ℝ}, 0 ≤ T → ∀ {x : ℝ → ℝ × ℝ},
      (∀ t ∈ Icc 0 T, x t ∈ phaseRect (sMinusInf f lam)) → (x 0).1 = M₀ →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (σ • geField D f lam γ v (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, (x t).1 ≤ 1 - η := by
  obtain ⟨m₀, hm₀, c_D, hc_D, hD_low⟩ := exists_diffusion_lower_rpow hD
  have hγ := (parameterRegime_iff.mp hreg).2.2.1; have hsi := hf.sMinusInf_mem_Ioo_one
  have hf_min : 0 < f (sMinusInf f lam) := hf.base.pos _ ⟨hsi.1, hsi.2.le⟩
  let C : ℝ := v * max 1 (ell f lam γ (sM f lam))
  have hC : 0 < C := mul_pos hv (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let c₂ : ℝ := (γ / v) * f (sMinusInf f lam) * (1 / 2) * c_D * (1 / (2 * C))
  have hc₂ : 0 < c₂ := by positivity
  have hb1 : 0 < b - 1 := sub_pos.mpr hD.one_lt_b
  let K : ℝ := (1 - sMinusInf f lam) / c₂
  let η₀ : ℝ := (K + 1) ^ (-(1 / (b - 1)))
  have hK_nn : 0 ≤ K := div_nonneg (sub_nonneg.mpr hsi.2.le) hc₂.le
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos (by linarith) _
  let η : ℝ := min ((1 - max M₀ (max m₀ (1 / 2))) / 2) (η₀ / 2)
  have hmax_lt : max M₀ (max m₀ (1 / 2)) < 1 := max_lt hM₀ (max_lt hm₀.2 (by norm_num))
  refine ⟨η, ⟨lt_min (half_pos (sub_pos.mpr hmax_lt)) (half_pos hη₀_pos),
    (min_le_right _ _).trans_lt (by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ K + 1)
        (neg_nonpos.mpr (div_nonneg zero_le_one hb1.le))])⟩, fun σ hσ T hT x hx_mem hx0 hx_d ↦ ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨t₂, ht₂, hxt₂⟩ := hnot
  let ε : ℝ := 2 * η; have hε_pos : 0 < ε := by dsimp [ε, η]; positivity [sub_pos.mpr hmax_lt]
  have hε_le : ε ≤ 1 - max M₀ (max m₀ (1 / 2)) := by
    dsimp [ε, η]; linarith [min_le_left ((1 - max M₀ (max m₀ (1 / 2))) / 2) (η₀ / 2)]
  have hM0_le : (x 0).1 ≤ 1 - ε := by rw [hx0]; linarith [le_max_left M₀ (max m₀ (1 / 2))]
  have hm0_le : m₀ ≤ 1 - ε := by
    linarith [le_trans (le_max_left m₀ (1 / 2)) (le_max_right M₀ (max m₀ (1 / 2)))]
  have hhalf_le : 1 / 2 ≤ 1 - ε := by
    linarith [le_trans (le_max_right m₀ (1 / 2)) (le_max_right M₀ (max m₀ (1 / 2)))]
  have hx1_cont : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) := fun t ht ↦
    continuous_fst.continuousAt.comp_continuousWithinAt (hx_d t ht).continuousWithinAt
  have h_one_sub : 1 - ε / 2 < (x t₂).1 := by dsimp [ε]; linarith
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc ht₂.1
    (hx1_cont.mono (Icc_subset_Icc_right ht₂.2)) ⟨hM0_le, by linarith⟩
  let A : Set ℝ := {t ∈ Icc 0 t₂ | (x t).1 = 1 - ε}
  have hA_bdd : BddAbove A := ⟨t₂, fun _ h ↦ h.1.2⟩
  let t₁ : ℝ := sSup A
  have ht₁_mem : t₁ ∈ A := ((hx1_cont.mono (Icc_subset_Icc_right
    ht₂.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
      ⟨s₁, hs₁, hs₁_eq⟩ hA_bdd
  have ht₁_eq : (x t₁).1 = 1 - ε := ht₁_mem.2
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by linarith [h ▸ ht₁_eq]
  have ht₁_band : ∀ t ∈ Icc t₁ t₂, 1 - ε ≤ (x t).1 := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht.2 (hx1_cont.mono fun _ h ↦
      ⟨(ht₁_mem.1.1.trans ht.1).trans h.1, h.2.trans ht₂.2⟩) ⟨hlt.le, by linarith⟩
    linarith [le_csSup hA_bdd ⟨⟨(ht₁_mem.1.1.trans ht.1).trans hu.1, hu.2⟩, hu_eq⟩, hu.1,
      lt_of_le_of_ne ht.1 fun h0 ↦ by linarith [h0 ▸ ht₁_eq]]
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := intermediate_value_Icc ht₁_lt_t₂.le
    (hx1_cont.mono (Icc_subset_Icc ht₁_mem.1.1 ht₂.2)) ⟨by linarith [ht₁_eq], h_one_sub.le⟩
  let B : Set ℝ := {t ∈ Icc t₁ t₂ | (x t).1 = 1 - ε / 2}
  let t₃ : ℝ := sInf B
  have ht₃_mem : t₃ ∈ B := ((hx1_cont.mono (Icc_subset_Icc ht₁_mem.1.1
    ht₂.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      ⟨u₂, hu₂, hu₂_eq⟩ ⟨t₁, fun _ h ↦ h.1.1⟩
  have ht₃_eq : (x t₃).1 = 1 - ε / 2 := ht₃_mem.2
  have ht₁_lt_t₃ : t₁ < t₃ := lt_of_le_of_ne ht₃_mem.1.1 fun h ↦ by linarith [h ▸ ht₁_eq, ht₃_eq]
  have hsub13 : Icc t₁ t₃ ⊆ Icc 0 T := fun _ ht ↦
    ⟨ht₁_mem.1.1.trans ht.1, ht.2.trans (ht₃_mem.1.2.trans ht₂.2)⟩
  have hd_fst : ∀ t ∈ Icc t₁ t₃,
      HasDerivWithinAt (fun u ↦ (x u).1) (σ * (geField D f lam γ v (x t)).1) (Icc t₁ t₃) t ∧
        |σ * (geField D f lam γ v (x t)).1| ≤ C := fun t ht ↦
    ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      ((hx_d t (hsub13 ht)).mono hsub13)).congr_deriv (by simp), by
        rw [abs_mul, hσ, one_mul]; exact geField_fst_abs_le hf hreg hv (hx_mem t (hsub13 ht))⟩
  have hmvt : |(x t₃).1 - (x t₁).1| ≤ C * (t₃ - t₁) := by
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment
      (fun t ht ↦ (hd_fst t ht).1.differentiableWithinAt) (fun t ht ↦ by
        rw [Real.norm_eq_abs, (hd_fst t (Ico_subset_Icc_self ht)).1.derivWithin
          (uniqueDiffOn_Icc ht₁_lt_t₃ t (Ico_subset_Icc_self ht))]
        exact (hd_fst t (Ico_subset_Icc_self ht)).2) t₃ ⟨ht₁_lt_t₃.le, le_rfl⟩
  have hdt : ε / (2 * C) ≤ t₃ - t₁ := by
    rw [show |(x t₃).1 - (x t₁).1| = ε / 2 by
      rw [ht₃_eq, ht₁_eq, show 1 - ε / 2 - (1 - ε) = ε / 2 by ring,
        abs_of_pos (half_pos hε_pos)]] at hmvt
    rw [div_le_iff₀ (mul_pos two_pos hC)]; linarith
  have hS_deriv : ∀ t ∈ Icc t₁ t₃,
      c_D * ε ^ (-b) * ((γ / v) * f (sMinusInf f lam) * (1 / 2)) ≤
        (geField D f lam γ v (x t)).2 := fun t ht ↦ by
    have hms := mem_phaseRect_iff.mp (hx_mem t (hsub13 ht))
    have h1m_pos : 0 < 1 - (x t).1 := sub_pos.mpr hms.1.2
    have hband := ht₁_band t ⟨ht.1, ht.2.trans ht₃_mem.1.2⟩
    have hm_half : 1 / 2 ≤ (x t).1 := hhalf_le.trans hband
    have hm_pos : 0 < (x t).1 := lt_of_lt_of_le (by norm_num) hm_half
    have hpow : ε ^ (-b) ≤ (1 - (x t).1) ^ (-b) := by
      rw [Real.rpow_neg hε_pos.le, Real.rpow_neg h1m_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1m_pos b)
        (Real.rpow_le_rpow h1m_pos.le (by linarith) (zero_lt_one.trans hD.one_lt_b).le)
    have hD_bd := (mul_le_mul_of_nonneg_left hpow hc_D.le).trans
      (hD_low (x t).1 ⟨hm0_le.trans hband, hms.1.2⟩)
    have hf_bd := hf.base.monotoneOn ⟨hsi.1.le, hsi.2.le⟩
      ⟨hsi.1.le.trans hms.2.1, hms.2.2⟩ hms.2.1
    rw [← Prod.eta (x t), geField_apply, fExt_of_le_one f hms.2.2, dExt_of_pos D hm_pos]
    have h1 : (γ / v) * f (sMinusInf f lam) * (1 / 2) ≤ (γ / v) * f (x t).2 * (x t).1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf_bd (div_nonneg hγ.le hv.le)) hm_half
        (by positivity) (mul_nonneg (div_nonneg hγ.le hv.le) (hf_min.le.trans hf_bd))
    nlinarith [mul_le_mul h1 hD_bd (by positivity)
      (mul_nonneg (mul_nonneg (div_nonneg hγ.le hv.le) (hf_min.le.trans hf_bd)) hm_pos.le)]
  have hS_diff : c_D * ε ^ (-b) * ((γ / v) * f (sMinusInf f lam) * (1 / 2)) * (t₃ - t₁) ≤
      |(x t₃).2 - (x t₁).2| := by
    let g2 : ℝ → ℝ := fun u ↦ σ * (x u).2
    have hg2_d : ∀ t ∈ Ioo t₁ t₃, HasDerivAt g2 (geField D f lam γ v (x t)).2 t := fun t ht ↦ by
      have hxt := ((hx_d t (hsub13 (Ioo_subset_Icc_self ht))).mono hsub13).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).const_mul
        σ).congr_deriv ?_
      change σ * (σ * (geField D f lam γ v (x t)).2) = _
      rw [← mul_assoc, ← sq, ← sq_abs, hσ, one_pow, one_mul]
    have hmono := (convex_Icc t₁ t₃).mul_sub_le_image_sub_of_le_deriv
      (fun t ht ↦ (continuous_const.mul continuous_snd).continuousAt.comp_continuousWithinAt
        ((hx_d t (hsub13 ht)).continuousWithinAt.mono hsub13))
      (fun t ht ↦
        (hg2_d t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo t₁ t₃ := by rwa [interior_Icc] at ht
        change _ ≤ deriv g2 t
        rw [(hg2_d t ht').deriv]; exact hS_deriv t (Ioo_subset_Icc_self ht'))
      t₁ ⟨le_rfl, ht₁_lt_t₃.le⟩ t₃ ⟨ht₁_lt_t₃.le, le_rfl⟩ ht₁_lt_t₃.le
    refine hmono.trans ?_
    change σ * (x t₃).2 - σ * (x t₁).2 ≤ _
    rw [← mul_sub, show |(x t₃).2 - (x t₁).2| = |σ * ((x t₃).2 - (x t₁).2)| by
      rw [abs_mul, hσ, one_mul]]
    exact le_abs_self _
  have hS_rect : |(x t₃).2 - (x t₁).2| ≤ 1 - sMinusInf f lam := by
    have hm1 := (mem_phaseRect_iff.mp (hx_mem t₁ (hsub13 ⟨le_rfl, ht₁_lt_t₃.le⟩))).2
    have hm3 := (mem_phaseRect_iff.mp (hx_mem t₃ (hsub13 ⟨ht₁_lt_t₃.le, le_rfl⟩))).2
    exact abs_le.mpr ⟨by linarith [hm3.1, hm1.2], by linarith [hm1.1, hm3.2]⟩
  have hrpow : ε * ε ^ (-b) = ε ^ (1 - b) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε_pos]; ring_nf
  have hcomb : c₂ * ε ^ (1 - b) ≤ 1 - sMinusInf f lam := calc
    c₂ * ε ^ (1 - b)
      = (c_D * ε ^ (-b) * ((γ / v) * f (sMinusInf f lam) * (1 / 2))) * (ε / (2 * C)) := by
          rw [← hrpow]; dsimp [c₂]; ring
    _ ≤ (c_D * ε ^ (-b) * ((γ / v) * f (sMinusInf f lam) * (1 / 2))) * (t₃ - t₁) :=
          mul_le_mul_of_nonneg_left hdt (by positivity)
    _ ≤ |(x t₃).2 - (x t₁).2| := hS_diff
    _ ≤ 1 - sMinusInf f lam := hS_rect
  have hpow_lt : η₀ < (ε ^ (1 - b)) ^ (-(1 / (b - 1))) :=
    Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hε_pos _)
      (((le_div_iff₀ hc₂).mpr (by linarith)).trans_lt (lt_add_one K))
      (neg_neg_of_pos (div_pos zero_lt_one hb1))
  rw [← Real.rpow_mul hε_pos.le, show (1 - b) * (-(1 / (b - 1))) = 1 by
    field_simp [hb1.ne']; ring, Real.rpow_one] at hpow_lt
  linarith [min_le_right ((1 - max M₀ (max m₀ (1 / 2))) / 2) (η₀ / 2)]

private lemma m_upper_barrier_signed {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {M₀ : ℝ} (hM₀ : M₀ < 1) (σ : ℝ) (hσ : |σ| = 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ {T : ℝ} {x : ℝ → ℝ × ℝ}, 0 < T →
      (∀ t ∈ Ico 0 T, x t ∈ phaseRect (sMinusInf f lam)) → (x 0).1 = M₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt x (σ • geField D f lam γ v (x t)) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, (x t).1 ≤ 1 - η := by
  obtain ⟨η, hη, hbound⟩ := m_upper_barrier_of_localODESol_aux hD hf hreg hv hM₀
  refine ⟨η, hη, fun {T x} hT hx_mem hx0 hx_deriv t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hbound σ hσ le_rfl (fun _ _ ↦ hx_mem 0 ⟨le_rfl, hT⟩) hx0 (fun u hu ↦ by
      obtain rfl : u = 0 := le_antisymm hu.2 hu.1
      rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)) 0 ⟨le_rfl, le_rfl⟩
  · have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
    exact hbound σ hσ ht_pos.le (fun u hu ↦ hx_mem u (hsub hu)) hx0
      (fun u hu ↦ (hx_deriv u (hsub hu)).mono hsub) t ⟨ht_pos.le, le_rfl⟩

/-- Uniform upper barrier away from `{m = 1}` in forward time:
any forward ODE solution of `geField` on `[0, T)` remaining in `phaseRect` stays uniformly
below `1 - η` for a constant `η ∈ (0, 1)` depending only on `(D, f, lam, γ, v, M₀)`. -/
theorem m_upper_barrier_of_forward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {M₀ : ℝ} (hM₀ : M₀ < 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ {T : ℝ} {x : ℝ → ℝ × ℝ}, 0 < T →
      (∀ t ∈ Ico 0 T, x t ∈ phaseRect (sMinusInf f lam)) → (x 0).1 = M₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt x (geField D f lam γ v (x t)) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, (x t).1 ≤ 1 - η :=
  let ⟨η, hη, hb⟩ := m_upper_barrier_signed hD hf hreg hv hM₀ 1 (by norm_num)
  ⟨η, hη, fun hT xm x0 xd ↦ hb hT xm x0 fun t ht ↦ by simpa only [one_smul] using xd t ht⟩

/-- Uniform upper barrier away from `{m = 1}` in backward time:
any backward ODE solution of `geField` (i.e. forward solution of `-geField`) on `[0, T)`
remaining in `phaseRect` stays uniformly below `1 - η`. -/
theorem m_upper_barrier_of_backward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {M₀ : ℝ} (hM₀ : M₀ < 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ {T : ℝ} {x : ℝ → ℝ × ℝ}, 0 < T →
      (∀ t ∈ Ico 0 T, x t ∈ phaseRect (sMinusInf f lam)) → (x 0).1 = M₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt x (-geField D f lam γ v (x t)) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, (x t).1 ≤ 1 - η :=
  let ⟨η, hη, hb⟩ := m_upper_barrier_signed hD hf hreg hv hM₀ (-1) (by norm_num)
  ⟨η, hη, fun hT xm x0 xd ↦ hb hT xm x0 fun t ht ↦ by simpa only [neg_one_smul] using xd t ht⟩

/-- Uniform upper bound away from the `m = 1` singularity: any reduced travelling-wave solution
`(M, S)` satisfies `∃ ε > 0, ∀ ξ : ℝ, 0 ≤ M ξ ∧ M ξ ≤ 1 - ε`. -/
theorem IsReducedTW.exists_upper_bound_lt_one {D f : ℝ → ℝ} {lam γ v : ℝ}
    {M S : ℝ → ℝ} (hRed : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    ∃ ε > (0 : ℝ), ∀ ξ : ℝ, 0 ≤ M ξ ∧ M ξ ≤ 1 - ε := by
  obtain ⟨_, hMS_mem, hM_cont, _, _, _, _, hM_bot, _, h_right⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hRed
  obtain ⟨R, hR⟩ := eventually_atBot.mp
    (hM_bot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let A : ℝ := min R (-1)
  obtain ⟨Mmax, _, hMmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ((min_le_right R (-1)).trans_lt (by norm_num : (-1 : ℝ) < 0)).le, le_rfl⟩
    hM_cont.continuousOn
  refine ⟨min (1 / 2 : ℝ) (1 - M Mmax), lt_min (by norm_num) (sub_pos.mpr (hMS_mem Mmax).1.2),
    fun ξ ↦ ⟨(hMS_mem ξ).1.1, ?_⟩⟩
  by_cases hξA : ξ ≤ A
  · linarith [hR ξ (hξA.trans (min_le_left _ _)), min_le_left (1 / 2 : ℝ) (1 - M Mmax)]
  · by_cases hξ0 : ξ ≤ 0
    · have hMx : M ξ ≤ M Mmax := hMmax ⟨(not_le.mp hξA).le, hξ0⟩
      linarith [hMx, min_le_right (1 / 2 : ℝ) (1 - M Mmax)]
    · rw [(h_right ξ (not_le.mp hξ0).le).1]
      linarith [min_le_left (1 / 2 : ℝ) (1 - M Mmax)]

end EquilibriaAndBarrier

/-! ## 2. Maximal Orbits in `phaseRect` and  -/

section MaximalOrbits

private lemma isOpen_openDom : IsOpen (Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  isOpen_Iio.prod isOpen_Ioi

private lemma m_nonneg_of_forward {D f : ℝ → ℝ} {κ lam γ v : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) (hv : 0 < v)
    {T : ℝ} {x : ℝ → ℝ × ℝ} (hx0 : 0 ≤ (x 0).1)
    (hx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (geField D f lam γ v (x t)) (Icc 0 T) t)
    (hs_bound : ∀ t ∈ Icc 0 T, (x t).2 ∈ Icc (sMinusInf f lam) 1) :
    ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 := by
  intro t ht; by_contra hlt; push Not at hlt
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hx1_cont : ContinuousOn (fun u ↦ (x u).1) (Icc 0 T) := fun u hu ↦
    continuous_fst.continuousAt.comp_continuousWithinAt (hx_deriv u hu).continuousWithinAt
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht.1
    (hx1_cont.mono (Icc_subset_Icc_right ht.2)) ⟨hlt.le, hx0⟩
  let A : Set ℝ := {u ∈ Icc 0 t | (x u).1 = 0}
  have hA_bdd : BddAbove A := ⟨t, fun _ h ↦ h.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := ((hx1_cont.mono (Icc_subset_Icc_right
    ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
      ⟨s, hs, hs_eq⟩ hA_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ ht₀_mem.2]
  have hneg : ∀ u ∈ Ioc t₀ t, (x u).1 < 0 := fun u hu ↦ by
    by_contra hge; push Not at hge
    obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc' hu.2
      (hx1_cont.mono fun _ h ↦ ⟨(ht₀_mem.1.1.trans hu.1.le).trans h.1, h.2.trans ht.2⟩)
      ⟨hlt.le, hge⟩
    linarith [le_csSup hA_bdd ⟨⟨(ht₀_mem.1.1.trans hu.1.le).trans hw.1, hw.2⟩, hw_eq⟩, hw.1, hu.1]
  have hsub : Icc t₀ t ⊆ Icc 0 T := fun _ hu ↦ ⟨ht₀_mem.1.1.trans hu.1, hu.2.trans ht.2⟩
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) (hx1_cont.mono hsub)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hxt := (hx_deriv u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
        (Icc_mem_nhds (ht₀_mem.1.1.trans_lt hu.1) (hu.2.trans_le ht.2))
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
        hxt).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hd1 : HasDerivAt (fun z ↦ (x z).1) (v * (ellExt f lam γ (x u).2 - (x u).1)) u :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
          ((hx_deriv u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
            (Icc_mem_nhds (ht₀_mem.1.1.trans_lt hu.1) (hu.2.trans_le ht.2)))).congr_deriv (by
              rw [← Prod.eta (x u), geField_apply]; rfl)
      have hs_mem := hs_bound u (hsub (Ioo_subset_Icc_self hu))
      rw [hd1.deriv, ellExt_eq_ell f lam γ hs_mem.2]
      exact mul_nonneg hv.le
        (by linarith [ell_nonneg_of_mem_Icc hf hγ hs_mem, hneg u ⟨hu.1, hu.2.le⟩]))
  linarith [hmono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le, ht₀_mem.2]

private lemma s_monotone_signed {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {J : Set ℝ} (hJ : Convex ℝ J) {x : ℝ → ℝ × ℝ} {σ : ℝ}
    (hx_dom : ∀ t ∈ J, x t ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ)) (hx_m : ∀ t ∈ J, 0 ≤ (x t).1)
    (hx_deriv : ∀ t ∈ J, HasDerivWithinAt x (σ • geField D f lam γ v (x t)) J t) :
    (0 ≤ σ → MonotoneOn (fun t ↦ (x t).2) J) ∧
      (σ ≤ 0 → AntitoneOn (fun t ↦ (x t).2) J) := by
  have hcont : ContinuousOn (fun t ↦ (x t).2) J := fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt (hx_deriv t ht).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t ↦ (x t).2) (interior J) := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hx_deriv t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht))).differentiableAt.differentiableWithinAt
  have hd : ∀ t ∈ interior J, deriv (fun u ↦ (x u).2) t = σ * (geField D f lam γ v (x t)).2 :=
    fun t ht ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hx_deriv t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht))).congr_deriv (by simp)).deriv
  have hnn : ∀ t ∈ interior J, 0 ≤ (geField D f lam γ v (x t)).2 := fun t ht ↦
    geField_snd_nonneg hD hf hγ hv (hx_dom t (interior_subset ht)) (hx_m t (interior_subset ht))
  exact ⟨fun hσ ↦ monotoneOn_of_deriv_nonneg hJ hcont hdiff fun t ht ↦
      (hd t ht).symm ▸ mul_nonneg hσ (hnn t ht),
    fun hσ ↦ antitoneOn_of_deriv_nonpos hJ hcont hdiff fun t ht ↦
      (hd t ht).symm ▸ mul_nonpos_of_nonpos_of_nonneg hσ (hnn t ht)⟩

private lemma s_strictMono_of_m_pos {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {J : Set ℝ} (hJ : Convex ℝ J) {x : ℝ → ℝ × ℝ}
    (hx_rect : ∀ t ∈ J, x t ∈ phaseRect (sMinusInf f lam))
    (hx_mpos : ∀ t ∈ interior J, 0 < (x t).1)
    (hx_deriv : ∀ t ∈ J, HasDerivWithinAt x (geField D f lam γ v (x t)) J t) :
    StrictMonoOn (fun t ↦ (x t).2) J :=
  strictMonoOn_of_deriv_pos hJ (fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt (hx_deriv t ht).continuousWithinAt)
    fun t ht ↦ by
      have hd2 : HasDerivAt (fun u ↦ (x u).2) (geField D f lam γ v (x t)).2 t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hx_deriv t (interior_subset ht)).hasDerivAt
            (mem_interior_iff_mem_nhds.mp ht))).congr_deriv (by simp)
      rw [hd2.deriv]
      exact geField_snd_pos_of_pos hD hf hγ hv (hx_rect t (interior_subset ht)) (hx_mpos t ht)

private lemma backward_strictAnti_s {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {J : Set ℝ} (hJ : Convex ℝ J) {y : ℝ → ℝ × ℝ}
    (hy_rect : ∀ t ∈ J, y t ∈ phaseRect (sMinusInf f lam))
    (hy_mpos : ∀ t ∈ interior J, 0 < (y t).1)
    (hy_deriv : ∀ t ∈ J, HasDerivWithinAt y (-geField D f lam γ v (y t)) J t) :
    StrictAntiOn (fun t ↦ (y t).2) J :=
  strictAntiOn_of_deriv_neg hJ (fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt (hy_deriv t ht).continuousWithinAt)
    fun t ht ↦ by
      have hd2 : HasDerivAt (fun z ↦ (y z).2) (-(geField D f lam γ v (y t)).2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hy_deriv t (interior_subset ht)).hasDerivAt
            (mem_interior_iff_mem_nhds.mp ht))).congr_deriv (by simp)
      rw [hd2.deriv]
      exact neg_neg_of_pos (geField_snd_pos_of_pos hD hf hγ hv
        (hy_rect t (interior_subset ht)) (hy_mpos t ht))

private lemma eq_const_of_geField_zero {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    {x : ℝ → ℝ × ℝ} {c : ℝ × ℝ} {a' b' t₀ : ℝ}
    (hJ : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) a' b' x)
    (hc_dom : c ∈ Iio 1 ×ˢ Ioi 0) (hc_zero : geField D f lam γ v c = 0)
    (ht₀ : t₀ ∈ Icc a' b') (hxt₀ : x t₀ = c) : EqOn x (fun _ ↦ c) (Icc a' b') :=
  ODE.eqOn_Icc_of_locallyLipschitzOn_mem (locallyLipschitzOn_geField hD hf.base lam γ v)
    hJ ⟨hJ.le, fun _ _ ↦ hc_dom, fun t _ ↦ hc_zero ▸ hasDerivWithinAt_const t (Icc a' b') c⟩
    ht₀ hxt₀

private lemma m_pos_of_mem_Ioo_forward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx_rect : ∀ t ∈ Ico 0 T, x t ∈ phaseRect (sMinusInf f lam))
    (hx_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (geField D f lam γ v (x t)) (Ico 0 T) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hne : (x t₀).1 ≠ 0 ∨ (x t₀).2 ≠ sMinusInf f lam)
    (h_not_one : (x t₀).2 < 1) : ∀ t ∈ Ioo t₀ T, 0 < (x t).1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1; intro t ht
  rcases lt_trichotomy (x t).1 0 with hlt | heq | hgt
  · exact absurd (mem_phaseRect_iff.mp (hx_rect t ⟨ht₀.1.trans ht.1.le, ht.2⟩)).1.1 hlt.not_ge
  · exfalso
    have hsub : Icc t₀ t ⊆ Ico 0 T := fun _ hu ↦ ⟨ht₀.1.trans hu.1, hu.2.trans_lt ht.2⟩
    have hx_sol : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) t₀ t x :=
      ⟨ht.1.le, fun u hu ↦ phaseRect_subset_openDom hf (hx_rect u (hsub hu)),
        fun u hu ↦ (hx_deriv u (hsub hu)).mono hsub⟩
    have hms := mem_phaseRect_iff.mp (hx_rect t ⟨ht₀.1.trans ht.1.le, ht.2⟩)
    rcases lt_or_eq_of_le hms.2.2 with hs_lt | hs_eq
    · have hs_gt : sMinusInf f lam < (x t).2 := by
        have hs_mono := (s_monotone_signed hD hf hγ hv (convex_Ico 0 T) (σ := 1)
          (fun u hu ↦ phaseRect_subset_openDom hf (hx_rect u hu))
          (fun u hu ↦ (mem_phaseRect_iff.mp (hx_rect u hu)).1.1)
          (fun u hu ↦ by simpa only [one_smul] using hx_deriv u hu)).1 zero_le_one
        rcases eq_or_lt_of_le (mem_phaseRect_iff.mp (hx_rect t₀ ht₀)).2.1 with h0 | h0
        · have hm_pos : 0 < (x t₀).1 := lt_of_le_of_ne
            (mem_phaseRect_iff.mp (hx_rect t₀ ht₀)).1.1
            (Ne.symm (hne.resolve_right (not_not.mpr h0.symm)))
          obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp
            ((continuous_fst.continuousAt.comp_continuousWithinAt
              (hx_sol.hasDerivWithinAt ⟨le_rfl, ht.1.le⟩).continuousWithinAt).tendsto
                (Ioi_mem_nhds hm_pos))
          let t₁ := min t (t₀ + δ / 2)
          have ht₁_gt : t₀ < t₁ := lt_min ht.1 (by linarith)
          have ht₁_sub : Icc t₀ t₁ ⊆ Icc t₀ t := Icc_subset_Icc_right (min_le_left _ _)
          have hs_strict := s_strictMono_of_m_pos hD hf hγ hv (convex_Icc t₀ t₁)
            (fun u hu ↦ hx_rect u (hsub (ht₁_sub hu))) (fun u hu ↦ by
              rw [interior_Icc] at hu
              refine hball ⟨Metric.mem_ball.mpr ?_, ⟨hu.1.le, hu.2.le.trans (min_le_left _ _)⟩⟩
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
              linarith [hu.2, min_le_right t (t₀ + δ / 2)])
            (fun u hu ↦ (hx_sol.hasDerivWithinAt (ht₁_sub hu)).mono ht₁_sub)
          have hlt_s := hs_strict ⟨le_rfl, ht₁_gt.le⟩ ⟨ht₁_gt.le, le_rfl⟩ ht₁_gt
          dsimp only at hlt_s; rw [← h0] at hlt_s
          exact hlt_s.trans_le (hs_mono ⟨ht₀.1.trans ht₁_gt.le, (min_le_left _ _).trans_lt ht.2⟩
            ⟨ht₀.1.trans ht.1.le, ht.2⟩ (min_le_left _ _))
        · exact h0.trans_le (hs_mono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)
      have hx_dt : HasDerivAt (fun u ↦ (x u).1) (v * ell f lam γ (x t).2) t := by
        have hxt := (hx_deriv t ⟨ht₀.1.trans ht.1.le, ht.2⟩).hasDerivAt
          (Ico_mem_nhds (ht₀.1.trans_lt ht.1) ht.2)
        refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).congr_deriv ?_
        rw [← Prod.eta (x t), geField_apply, ellExt_eq_ell f lam γ hms.2.2, heq, sub_zero]; rfl
      obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hx_dt).mono_left
        (nhdsWithin_mono t fun _ (hu : _ ∈ Iio t) ↦ ne_of_lt hu)).eventually
          (Ioi_mem_nhds (mul_pos hv (hf.ell_pos_on_Ioo hγ _ ⟨hs_gt, hs_lt⟩))) |>.and
          (Ioo_mem_nhdsLT ht.1) |>.and self_mem_nhdsWithin).exists
      rw [slope_def_field, heq, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
      linarith [(mem_phaseRect_iff.mp
        (hx_rect u ⟨ht₀.1.trans hu_gt.1.le, hu_gt.2.trans ht.2⟩)).1.1,
        show (x u).1 < 0 by nlinarith [sub_neg.mpr hu_lt]]
    · have hp01 : (0, 1) ∈ phaseRect (sMinusInf f lam) :=
        mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩⟩
      have hconst := eq_const_of_geField_zero hD hf hx_sol (phaseRect_subset_openDom hf hp01)
        ((geField_eq_zero_iff hD hf hreg hv hp01).mpr (Or.inr rfl)) ⟨ht.1.le, le_rfl⟩
        (Prod.ext heq hs_eq) ⟨le_rfl, ht.1.le⟩
      linarith [h_not_one, congrArg Prod.snd hconst]
  · exact hgt

private lemma m_pos_of_mem_Ioo_backward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {T : ℝ} {y : ℝ → ℝ × ℝ}
    (hy_rect : ∀ t ∈ Ico 0 T, y t ∈ phaseRect (sMinusInf f lam))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (-geField D f lam γ v (y t)) (Ico 0 T) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hm0 : 0 < (y t₀).1) :
    ∀ t ∈ Ioo t₀ T, 0 < (y t).1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1; intro t ht
  rcases lt_trichotomy (y t).1 0 with hlt | heq | hgt
  · exact absurd (mem_phaseRect_iff.mp (hy_rect t ⟨ht₀.1.trans ht.1.le, ht.2⟩)).1.1 hlt.not_ge
  · exfalso
    have hsub : Icc t₀ t ⊆ Ico 0 T := fun _ hu ↦ ⟨ht₀.1.trans hu.1, hu.2.trans_lt ht.2⟩
    have hy_rev : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) (-t) (-t₀)
        (fun u ↦ y (-u)) :=
      ⟨neg_le_neg ht.1.le, fun u hu ↦ phaseRect_subset_openDom hf
        (hy_rect (-u) (hsub ⟨by linarith [hu.2], by linarith [hu.1]⟩)), fun u hu ↦ by
          have hm : MapsTo (fun z : ℝ ↦ -z) (Icc (-t) (-t₀)) (Ico 0 T) := fun z hz ↦
            hsub ⟨by linarith [hz.2], by linarith [hz.1]⟩
          simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply, neg_neg] using
            (hy_deriv (-u) (hm hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt hm⟩
    have hs_anti := (s_monotone_signed hD hf hγ hv (convex_Ico 0 T) (σ := -1)
      (fun u hu ↦ phaseRect_subset_openDom hf (hy_rect u hu))
      (fun u hu ↦ (mem_phaseRect_iff.mp (hy_rect u hu)).1.1)
      (fun u hu ↦ by simpa only [neg_one_smul] using hy_deriv u hu)).2 (by norm_num)
    have hms := mem_phaseRect_iff.mp (hy_rect t ⟨ht₀.1.trans ht.1.le, ht.2⟩)
    rcases lt_or_eq_of_le hms.2.1 with hs_gt | hs_eq
    · have hs_lt : (y t).2 < 1 := by
        rcases eq_or_lt_of_le (mem_phaseRect_iff.mp (hy_rect t₀ ht₀)).2.2 with h1 | h1
        · obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp
            ((continuous_fst.continuousAt.comp_continuousWithinAt
              ((hy_deriv t₀ ht₀).continuousWithinAt.mono hsub)).tendsto (Ioi_mem_nhds hm0))
          let t₁ := min t (t₀ + δ / 2)
          have ht₁_gt : t₀ < t₁ := lt_min ht.1 (by linarith)
          have hs_strict := backward_strictAnti_s hD hf hγ hv (convex_Icc t₀ t₁)
            (fun u hu ↦ hy_rect u (hsub ⟨hu.1, hu.2.trans (min_le_left _ _)⟩))
            (fun u hu ↦ by
              rw [interior_Icc] at hu
              refine hball ⟨Metric.mem_ball.mpr ?_, ⟨hu.1.le, hu.2.le.trans (min_le_left _ _)⟩⟩
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
              linarith [hu.2, min_le_right t (t₀ + δ / 2)])
            (fun u hu ↦ (hy_deriv u (hsub ⟨hu.1, hu.2.trans (min_le_left _ _)⟩)).mono
              ((Icc_subset_Icc_right (min_le_left _ _)).trans hsub))
          exact (hs_anti ⟨ht₀.1.trans ht₁_gt.le, (min_le_left _ _).trans_lt ht.2⟩
            ⟨ht₀.1.trans ht.1.le, ht.2⟩ (min_le_left _ _)).trans_lt
              (h1 ▸ hs_strict ⟨le_rfl, ht₁_gt.le⟩ ⟨ht₁_gt.le, le_rfl⟩ ht₁_gt)
        · exact (hs_anti ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le).trans_lt h1
      have hy_dt : HasDerivAt (fun u ↦ (y u).1) (-(v * ell f lam γ (y t).2)) t := by
        have hyt := (hy_deriv t ⟨ht₀.1.trans ht.1.le, ht.2⟩).hasDerivAt
          (Ico_mem_nhds (ht₀.1.trans_lt ht.1) ht.2)
        refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyt).congr_deriv ?_
        change -(geField D f lam γ v (y t)).1 = -(v * ell f lam γ (y t).2)
        rw [← Prod.eta (y t), geField_apply, ellExt_eq_ell f lam γ hms.2.2, heq, sub_zero]
      obtain ⟨u, ⟨hu_sl, hu_lt⟩, hu_gt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hy_dt).mono_left
        (nhdsWithin_mono t fun _ (hu : _ ∈ Ioi t) ↦ ne_of_gt hu)).eventually
          (Iio_mem_nhds (neg_neg_of_pos (mul_pos hv (hf.ell_pos_on_Ioo hγ _ ⟨hs_gt, hs_lt⟩))))
          |>.and (Ioo_mem_nhdsGT ht.2) |>.and self_mem_nhdsWithin).exists
      rw [slope_def_field, heq, sub_zero, div_lt_iff₀ (sub_pos.mpr hu_gt)] at hu_sl
      linarith [(mem_phaseRect_iff.mp
        (hy_rect u ⟨ht₀.1.trans (ht.1.le.trans hu_gt.le), hu_lt.2⟩)).1.1,
        show (y u).1 < 0 by nlinarith [sub_pos.mpr hu_gt]]
    · have hpsi : (0, sMinusInf f lam) ∈ phaseRect (sMinusInf f lam) :=
        mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩⟩
      have hconst := eq_const_of_geField_zero hD hf hy_rev (phaseRect_subset_openDom hf hpsi)
        ((geField_eq_zero_iff hD hf hreg hv hpsi).mpr (Or.inl rfl))
        ⟨le_rfl, neg_le_neg ht.1.le⟩ (by simpa using Prod.ext heq hs_eq.symm)
        ⟨neg_le_neg ht.1.le, le_rfl⟩
      linarith [congrArg Prod.fst (by simpa using hconst : y t₀ = (0, sMinusInf f lam))]
  · exact hgt

private lemma s_ge_sInf_of_forward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {T : ℝ} {x : ℝ → ℝ × ℝ} (hT : 0 ≤ T)
    (hx_dom : ∀ t ∈ Icc 0 T, x t ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hx0_m : 0 ≤ (x 0).1) (hx0_s : sMinusInf f lam ≤ (x 0).2)
    (hx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (geField D f lam γ v (x t)) (Icc 0 T) t)
    (hs_le : ∀ t ∈ Icc 0 T, (x t).2 ≤ 1) :
    ∀ t ∈ Icc 0 T, x t ∈ phaseRect (sMinusInf f lam) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hs_mono : MonotoneOn (fun t ↦ (x t).2) (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ continuous_snd.continuousAt.comp_continuousWithinAt
        (hx_deriv t ht).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hx_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd2 : HasDerivAt (fun u ↦ (x u).2) (geField D f lam γ v (x t)).2 t :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((hx_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
              (Icc_mem_nhds ht.1 ht.2))).congr_deriv (by simp)
        have hd := hx_dom t (Ioo_subset_Icc_self ht)
        rw [hd2.deriv, ← Prod.eta (x t), geField_apply]
        rcases le_or_gt (x t).1 0 with hm0 | hm0
        · rw [dExt_of_le_zero D hm0, mul_zero]
        · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hγ.le hv.le)
            (hf.base.fExt_pos (x t).2 hd.2).le) hm0.le) (hD.dExt_nonneg hd.1)
  have hs_bound : ∀ t ∈ Icc 0 T, (x t).2 ∈ Icc (sMinusInf f lam) 1 := fun t ht ↦
    ⟨hx0_s.trans (hs_mono ⟨le_rfl, hT⟩ ht ht.1), hs_le t ht⟩
  exact fun t ht ↦ mem_phaseRect_iff.mpr
    ⟨⟨m_nonneg_of_forward hf hreg hv hx0_m hx_deriv hs_bound t ht, (hx_dom t ht).1⟩, hs_bound t ht⟩

private lemma omegaLimit_characterize {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {σ : ℝ} (hσ : |σ| = 1)
    {p₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} {S_lim : ℝ}
    (hx : ODE.IsGlobalForwardODESol (σ • geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ x)
    (hx_rect : ∀ t ∈ Ici 0, x t ∈ phaseRect (sMinusInf f lam))
    (hS_tend : Tendsto (fun t ↦ (x t).2) atTop (𝓝 S_lim)) :
    ∀ (s_target : ℝ), (σ = 1 → s_target = 1 ∧ sMinusInf f lam < S_lim) →
      (σ = -1 → s_target = sMinusInf f lam ∧ S_lim < 1) →
      Tendsto x atTop (𝓝 (0, s_target)) := by
  intro s_target hpos_spec hneg_spec
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hLip : LocallyLipschitzOn (Iio 1 ×ˢ Ioi 0) (σ • geField D f lam γ v) := by
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
    · simpa only [one_smul] using locallyLipschitzOn_geField hD hf.base lam γ v
    · simpa only [neg_one_smul] using (locallyLipschitzOn_geField hD hf.base lam γ v).neg
  obtain ⟨η, hη, hbar⟩ := m_upper_barrier_signed hD hf hreg hv
    (mem_phaseRect_iff.mp (hx_rect 0 le_rfl)).1.2 σ hσ
  have hm_le : ∀ t ≥ 0, (x t).1 ≤ 1 - η := fun t ht ↦
    hbar (by linarith : (0 : ℝ) < t + 1) (fun u hu ↦ hx_rect u hu.1) rfl
      (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono Ico_subset_Ici_self) t ⟨ht, by linarith⟩
  let K : Set (ℝ × ℝ) := Icc 0 (1 - η) ×ˢ Icc (sMinusInf f lam) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Iio 1 ×ˢ Ioi 0 := fun p hp ↦
    ⟨hp.1.2.trans_lt (sub_lt_self 1 hη.1), hf.sMinusInf_mem_Ioo.1.trans_le hp.2.1⟩
  have hxK : ODE.IsGlobalForwardODESol (σ • geField D f lam γ v) K p₀ x :=
    ⟨hx.apply_zero, fun t ht ↦ ⟨⟨(mem_phaseRect_iff.mp (hx_rect t ht)).1.1, hm_le t ht⟩,
      (mem_phaseRect_iff.mp (hx_rect t ht)).2⟩, hx.2.2⟩
  obtain ⟨hsubK, hne, _, hinv⟩ := ODE.exists_isGlobalODESol_omegaLimitSet_of_isCompact
    isOpen_openDom hLip hK_comp hK_sub hxK
  have hω_snd : ∀ z ∈ ODE.omegaLimitSet x, z.2 = S_lim := fun z hz ↦ by
    obtain ⟨u, hu_top, hu_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hz
    exact tendsto_nhds_unique
      (continuous_snd.continuousAt.tendsto.comp hu_lim) (hS_tend.comp hu_top)
  have hω_eq : ∀ z ∈ ODE.omegaLimitSet x, z = (0, s_target) := fun z hz ↦ by
    obtain ⟨y, hy_sol⟩ := hinv z hz
    have hy_rect : ∀ t : ℝ, y t ∈ phaseRect (sMinusInf f lam) := fun t ↦
      let hK := hsubK (hy_sol.mem_domain t)
      mem_phaseRect_iff.mpr ⟨⟨hK.1.1, hK.1.2.trans_lt (sub_lt_self 1 hη.1)⟩, hK.2⟩
    have hy_snd : ∀ t : ℝ, (y t).2 = S_lim := fun t ↦ hω_snd (y t) (hy_sol.mem_domain t)
    have hy_d2 : σ * (geField D f lam γ v (y 0)).2 = 0 :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hy_sol.hasDerivAt 0)).congr_deriv rfl).unique
          ((hasDerivAt_const 0 S_lim).congr_of_eventuallyEq (Eventually.of_forall hy_snd))
    have hm0 : z.1 = 0 := by
      by_contra hm_ne
      have hd2 := geField_snd_pos_of_pos hD hf hγ hv (hy_rect 0)
        (lt_of_le_of_ne (mem_phaseRect_iff.mp (hy_rect 0)).1.1
          (Ne.symm (hy_sol.apply_zero ▸ hm_ne)))
      rw [hy_sol.apply_zero] at hy_d2 hd2
      rcases mul_eq_zero.mp hy_d2 with hσ0 | h20
      · rw [hσ0, abs_zero] at hσ; norm_num at hσ
      · exact hd2.ne' h20
    have hM_sol : ∀ t : ℝ,
        HasDerivAt (fun u ↦ (y u).1) (σ * v * (ell f lam γ S_lim - (y t).1)) t := fun t ↦ by
      have hd1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hy_sol.hasDerivAt t)).congr_deriv rfl
      have h1 : (σ • geField D f lam γ v (y t)).1 = σ * v * (ell f lam γ S_lim - (y t).1) := by
        rw [Prod.smul_fst, smul_eq_mul, ← Prod.eta (y t), geField_apply,
          ellExt_eq_ell f lam γ (mem_phaseRect_iff.mp (hy_rect t)).2.2, hy_snd t]; ring
      exact h1 ▸ hd1
    have hell_eq : ell f lam γ S_lim = 0 := by
      by_contra hell_ne
      let k : ℝ := ell f lam γ S_lim
      have h_lin : ∀ t : ℝ, (y t).1 = k * (1 - Real.exp (-σ * v * t)) := fun t ↦ by
        let g : ℝ → ℝ := fun u ↦ ((y u).1 - k) * Real.exp (σ * v * u)
        have hg_d : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦
          (((hM_sol u).sub_const k).mul (hasDerivAt_const_mul (σ * v)).exp).congr_deriv
            (by dsimp [k]; ring)
        have hgc := is_const_of_deriv_eq_zero
          (fun u ↦ (hg_d u).differentiableAt) (fun u ↦ (hg_d u).deriv) t 0
        simp only [g, hy_sol.apply_zero, hm0, zero_sub, mul_zero, Real.exp_zero, mul_one] at hgc
        have hdiv := (eq_div_iff (Real.exp_pos _).ne').mpr hgc
        rw [show (y t).1 = k + -k / Real.exp (σ * v * t) by linarith,
          show Real.exp (-σ * v * t) = (Real.exp (σ * v * t))⁻¹ by
            rw [← Real.exp_neg]; congr 1; ring]
        ring
      have hpos_f : 0 < 1 - Real.exp (-σ * v * σ) := sub_pos.mpr <| Real.exp_lt_one_iff.mpr <| by
        rw [show -σ * v * σ = -(v * |σ| ^ 2) by rw [sq_abs]; ring, hσ, one_pow, mul_one]
        exact neg_lt_zero.mpr hv
      rcases lt_or_gt_of_ne hell_ne with hk_neg | hk_pos
      · exact (by rw [h_lin σ]; exact mul_neg_of_neg_of_pos hk_neg hpos_f : (y σ).1 < 0).not_ge
          (mem_phaseRect_iff.mp (hy_rect σ)).1.1
      · have hS_pos := geField_snd_pos_of_pos hD hf hγ hv (hy_rect σ)
          (by rw [h_lin σ]; exact mul_pos hk_pos hpos_f)
        have hmul0 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ
          (hy_sol.hasDerivAt σ)).congr_deriv rfl).unique
            ((hasDerivAt_const σ S_lim).congr_of_eventuallyEq (Eventually.of_forall hy_snd))
        rcases mul_eq_zero.mp hmul0 with hσ0 | h20
        · rw [hσ0, abs_zero] at hσ; norm_num at hσ
        · exact hS_pos.ne' h20
    have hmz := mem_phaseRect_iff.mp (hy_rect 0); rw [hy_sol.apply_zero] at hmz
    rcases eq_or_eq_neg_of_abs_eq hσ with hσ1 | hσ1
    · obtain ⟨rfl, hgt⟩ := hpos_spec hσ1
      rcases eq_or_lt_of_le hmz.2.2 with h1 | h1
      · exact Prod.ext hm0 ((hω_snd z hz).trans (by rw [← hω_snd z hz, h1]))
      · exact absurd (hω_snd z hz ▸ hell_eq) (hf.ell_pos_on_Ioo hγ z.2 ⟨hω_snd z hz ▸ hgt, h1⟩).ne'
    · obtain ⟨rfl, hlt⟩ := hneg_spec hσ1
      rcases eq_or_lt_of_le hmz.2.1 with h0 | h0
      · exact Prod.ext hm0 ((hω_snd z hz).trans (by rw [← hω_snd z hz, h0]))
      · exact absurd (hω_snd z hz ▸ hell_eq) (hf.ell_pos_on_Ioo hγ z.2 ⟨h0, hω_snd z hz ▸ hlt⟩).ne'
  have hω_sing : ODE.omegaLimitSet x = {(0, s_target)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨by obtain ⟨z, hz⟩ := hne; rwa [← hω_eq z hz], hω_eq⟩
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  simpa only [hω_sing, Metric.infDist_singleton] using
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure
      (hK_comp.of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hxK.mem_domain ht) hK_comp.isClosed))

private lemma forward_limit_zero_one {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hp₀_ne : p₀ ≠ (0, sMinusInf f lam))
    (hx : ODE.IsGlobalForwardODESol (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ x)
    (hx_rect : ∀ t ∈ Ici 0, x t ∈ phaseRect (sMinusInf f lam)) :
    Tendsto x atTop (𝓝 (0, 1)) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hS_mono : Monotone (fun t : ℝ ↦ (x (max t 0)).2) := fun _ _ hab ↦
    (s_monotone_signed hD hf hγ hv (convex_Ici 0) (σ := 1) (fun t ht ↦ hx.mem_domain ht)
      (fun t ht ↦ (mem_phaseRect_iff.mp (hx_rect t ht)).1.1)
      (fun t ht ↦ by simpa only [one_smul] using hx.hasDerivWithinAt ht)).1 zero_le_one
      (le_max_right _ 0) (le_max_right _ 0) (max_le_max hab le_rfl)
  let S_lim : ℝ := ⨆ t : ℝ, (x (max t 0)).2
  have hS_bdd : BddAbove (range fun t : ℝ ↦ (x (max t 0)).2) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (mem_phaseRect_iff.mp (hx_rect _ (le_max_right t 0))).2.2⟩
  have hS_tend : Tendsto (fun t : ℝ ↦ (x t).2) atTop (𝓝 S_lim) :=
    (tendsto_atTop_ciSup hS_mono hS_bdd).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  have hS_lim_gt : sMinusInf f lam < S_lim := by
    rcases eq_or_lt_of_le (mem_phaseRect_iff.mp (hx_rect 0 le_rfl)).2.1 with h0 | h0
    · have hm_pos := m_pos_of_mem_Ioo_forward hD hf hreg hv (fun u hu ↦ hx_rect u hu.1)
        (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono Ico_subset_Ici_self) ⟨le_rfl, zero_lt_one⟩
        (Or.inl fun hm0 ↦ hp₀_ne (hx.apply_zero ▸ Prod.ext hm0 h0.symm))
        (h0.symm ▸ hf.sMinusInf_mem_Ioo_one.2)
      have hs_strict := s_strictMono_of_m_pos hD hf hγ hv (convex_Icc 0 1)
        (fun u hu ↦ hx_rect u hu.1) (fun u hu ↦ by rw [interior_Icc] at hu; exact hm_pos u hu)
        (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self)
      exact h0.symm ▸ (hs_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one).trans_le
        (by simpa [max_eq_left zero_le_one] using le_ciSup hS_bdd (1 : ℝ))
    · exact h0.trans_le (by simpa using le_ciSup hS_bdd (0 : ℝ))
  exact omegaLimit_characterize hD hf hreg hv (σ := 1) (by norm_num)
    (by simpa only [one_smul] using hx) hx_rect hS_tend 1
    (fun _ ↦ ⟨rfl, hS_lim_gt⟩) (fun h ↦ by norm_num at h)

private lemma backward_limit_zero_sInf {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hp₀_ne : p₀ ≠ (0, 1))
    (hy : ODE.IsGlobalForwardODESol (-geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ y)
    (hy_rect : ∀ t ∈ Ici 0, y t ∈ phaseRect (sMinusInf f lam)) :
    Tendsto y atTop (𝓝 (0, sMinusInf f lam)) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hs_anti := (s_monotone_signed hD hf hγ hv (convex_Ici 0) (σ := -1)
    (fun t ht ↦ hy.mem_domain ht) (fun t ht ↦ (mem_phaseRect_iff.mp (hy_rect t ht)).1.1)
    (fun t ht ↦ (hy.hasDerivWithinAt ht).congr_deriv (by
      simp only [Pi.neg_apply, neg_one_smul]))).2 (by norm_num)
  have hS_anti : Antitone (fun t : ℝ ↦ (y (max t 0)).2) := fun _ _ hab ↦
    hs_anti (le_max_right _ 0) (le_max_right _ 0) (max_le_max hab le_rfl)
  let S_lim : ℝ := ⨅ t : ℝ, (y (max t 0)).2
  have hS_bdd : BddBelow (range fun t : ℝ ↦ (y (max t 0)).2) :=
    ⟨sMinusInf f lam, fun _ ⟨t, ht⟩ ↦
      ht ▸ (mem_phaseRect_iff.mp (hy_rect _ (le_max_right t 0))).2.1⟩
  have hS_tend : Tendsto (fun t : ℝ ↦ (y t).2) atTop (𝓝 S_lim) :=
    (tendsto_atTop_ciInf hS_anti hS_bdd).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  have hS_lim_lt : S_lim < 1 := by
    rcases eq_or_lt_of_le (mem_phaseRect_iff.mp (hy_rect 0 le_rfl)).2.2 with h1 | h1
    · have hm0_pos : 0 < (y 0).1 := lt_of_le_of_ne (mem_phaseRect_iff.mp (hy_rect 0 le_rfl)).1.1
        fun hm0 ↦ hp₀_ne (hy.apply_zero ▸ Prod.ext hm0.symm h1)
      have hm_pos := m_pos_of_mem_Ioo_backward hD hf hreg hv (fun u hu ↦ hy_rect u hu.1)
        (fun u hu ↦ (hy.hasDerivWithinAt hu.1).mono Ico_subset_Ici_self)
        ⟨le_rfl, zero_lt_one⟩ hm0_pos
      have hs_strict := backward_strictAnti_s hD hf hγ hv (convex_Icc 0 1)
        (fun u hu ↦ hy_rect u hu.1) (fun u hu ↦ by rw [interior_Icc] at hu; exact hm_pos u hu)
        (fun u hu ↦ (hy.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self)
      have hge : S_lim ≤ (y 1).2 := by
        simpa [max_eq_left zero_le_one] using ciInf_le hS_bdd (1 : ℝ)
      have hlt_y := hs_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      dsimp only at hlt_y; rw [h1] at hlt_y; exact hge.trans_lt hlt_y
    · have h0 : S_lim ≤ (y 0).2 := by simpa using ciInf_le hS_bdd (0 : ℝ)
      exact h0.trans_lt h1
  exact omegaLimit_characterize hD hf hreg hv (σ := -1) (by norm_num)
    (by simpa only [neg_one_smul] using hy) hy_rect hS_tend (sMinusInf f lam)
    (fun h ↦ by norm_num at h) (fun _ ↦ ⟨rfl, hS_lim_lt⟩)

private lemma forward_exit_one_of_gt {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) (hp₀_ne : p₀ ≠ (0, sMinusInf f lam))
    (hs₀_lt : p₀.2 < 1) {T₂ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ T₂ x)
    (hS₂ : 1 < (x T₂).2) :
    ∃ τ₁ ≥ (0 : ℝ), ∃ y : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ τ₁ y ∧
      (∀ t ∈ Icc 0 τ₁, y t ∈ phaseRect (sMinusInf f lam)) ∧
      (y τ₁).2 = 1 ∧ (∀ t ∈ Ico 0 τ₁, (y t).2 < 1) ∧
      (∀ t ∈ Ioo 0 τ₁, (y t).1 ∈ Ioo 0 1) := by
  have hm₀ := (mem_phaseRect_iff.mp hp₀).1; have hs₀ := (mem_phaseRect_iff.mp hp₀).2
  have hp₀_or : p₀.1 ≠ 0 ∨ p₀.2 ≠ sMinusInf f lam := by
    by_contra hnot; push Not at hnot; exact hp₀_ne (Prod.ext hnot.1 hnot.2)
  have hx2_cont : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T₂) := fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt (hx.hasDerivWithinAt ht).continuousWithinAt
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := intermediate_value_Icc hx.nonneg hx2_cont
    ⟨hx.apply_zero ▸ hs₀.2, hS₂.le⟩
  let A : Set ℝ := {t ∈ Icc 0 T₂ | (x t).2 = 1}
  let τ₁ : ℝ := sInf A
  have hτ₁_mem : τ₁ ∈ A := (hx2_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨u₁, hu₁, hu₁_eq⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have hτ₁_lt : ∀ t ∈ Ico 0 τ₁, (x t).2 < 1 := fun t ht ↦ by
    by_contra hge; push Not at hge
    obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc ht.1
      (hx2_cont.mono (Icc_subset_Icc_right (ht.2.le.trans hτ₁_mem.1.2)))
      ⟨hx.apply_zero ▸ hs₀.2, hge⟩
    linarith [csInf_le (⟨0, fun _ h ↦ h.1.1⟩ : BddBelow A)
      ⟨⟨hw.1, hw.2.trans (ht.2.le.trans hτ₁_mem.1.2)⟩, hw_eq⟩, hw.2, ht.2]
  have hs_le_one : ∀ t ∈ Icc 0 τ₁, (x t).2 ≤ 1 := fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hτ₁_mem.2.le) fun h ↦ (hτ₁_lt t ⟨ht.1, h⟩).le
  have hx_rect := s_ge_sInf_of_forward hD hf hreg hv hτ₁_mem.1.1
    (fun u hu ↦ hx.mem_domain ⟨hu.1, hu.2.trans hτ₁_mem.1.2⟩)
    (hx.apply_zero ▸ hm₀.1) (hx.apply_zero ▸ hs₀.1)
    (fun u hu ↦ (hx.hasDerivWithinAt ⟨hu.1, hu.2.trans hτ₁_mem.1.2⟩).mono
      (Icc_subset_Icc_right hτ₁_mem.1.2)) hs_le_one
  have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 ↦
    hs₀_lt.ne (by rw [← hx.apply_zero, h0, hτ₁_mem.2])
  exact ⟨τ₁, hτ₁_mem.1.1, x, hx.restrict_Icc hτ₁_mem.1.1 hτ₁_mem.1.2, hx_rect, hτ₁_mem.2,
    hτ₁_lt, fun t ht ↦ ⟨m_pos_of_mem_Ioo_forward hD hf hreg hv
      (fun u hu ↦ hx_rect u (Ico_subset_Icc_self hu))
      (fun u hu ↦ ((hx.restrict_Icc hτ₁_mem.1.1 hτ₁_mem.1.2).hasDerivWithinAt
        (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self) ⟨le_rfl, hτ₁_pos⟩
      (by rw [hx.apply_zero]; exact hp₀_or) (by rw [hx.apply_zero]; exact hs₀_lt) t ht,
    (mem_phaseRect_iff.mp (hx_rect t (Ioo_subset_Icc_self ht))).1.2⟩⟩

private lemma exists_forward_phaseRect_sol {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) (hp₀_ne : p₀ ≠ (0, sMinusInf f lam)) :
    (∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ phaseRect (sMinusInf f lam)) ∧ Tendsto x atTop (𝓝 (0, 1))) ∨
    (∃ τ₁ ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ τ₁ x ∧
      (∀ t ∈ Icc 0 τ₁, x t ∈ phaseRect (sMinusInf f lam)) ∧ (x τ₁).2 = 1 ∧
      (∀ t ∈ Ico 0 τ₁, (x t).2 < 1) ∧ (∀ t ∈ Ioo 0 τ₁, (x t).1 ∈ Ioo 0 1)) := by
  classical
  have hLip := locallyLipschitzOn_geField hD hf.base lam γ v
  have hp₀_dom := phaseRect_subset_openDom hf hp₀
  have hm₀ := (mem_phaseRect_iff.mp hp₀).1; have hs₀ := (mem_phaseRect_iff.mp hp₀).2
  by_cases hs₀_one : p₀.2 = 1
  · exact Or.inr ⟨0, le_rfl, fun _ ↦ p₀, ODE.IsLocalForwardODESol.of_zero rfl hp₀_dom,
      fun t ht ↦ (le_antisymm ht.2 ht.1) ▸ hp₀, hs₀_one,
      fun _ ht ↦ absurd ht.2 ht.1.not_gt, fun _ ht ↦ absurd ht.2 ht.1.not_gt⟩
  · have hs₀_lt : p₀.2 < 1 := lt_of_le_of_ne hs₀.2 hs₀_one
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_openDom hLip hp₀_dom with
      ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
    · by_cases hstay : ∀ t ∈ Ici 0, (x t).2 ≤ 1
      · have hx_rect : ∀ t ∈ Ici 0, x t ∈ phaseRect (sMinusInf f lam) := fun t ht ↦
          s_ge_sInf_of_forward hD hf hreg hv ht (fun u hu ↦ hx.mem_domain hu.1)
            (hx.apply_zero ▸ hm₀.1) (hx.apply_zero ▸ hs₀.1)
            (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self)
            (fun u hu ↦ hstay u hu.1) t ⟨ht, le_rfl⟩
        exact Or.inl ⟨x, hx, hx_rect, forward_limit_zero_one hD hf hreg hv hp₀_ne hx hx_rect⟩
      · push Not at hstay; obtain ⟨T₂, hT₂, hS₂⟩ := hstay
        exact Or.inr (forward_exit_one_of_gt hD hf hreg hv hp₀ hp₀_ne hs₀_lt
          (hx.restrict_Icc hT₂) hS₂)
    · by_cases hstay : ∀ t ∈ Ico 0 T_max, (x t).2 ≤ 1
      · exfalso
        have hx_rect : ∀ t ∈ Ico 0 T_max, x t ∈ phaseRect (sMinusInf f lam) := fun t ht ↦
          s_ge_sInf_of_forward hD hf hreg hv ht.1
            (fun u hu ↦ hx.mem_domain ⟨hu.1, hu.2.trans_lt ht.2⟩)
            (hx.apply_zero ▸ hm₀.1) (hx.apply_zero ▸ hs₀.1)
            (fun u hu ↦ (hx.hasDerivWithinAt ⟨hu.1, hu.2.trans_lt ht.2⟩).mono
              fun _ hw ↦ ⟨hw.1, hw.2.trans_lt ht.2⟩)
            (fun u hu ↦ hstay u ⟨hu.1, hu.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩
        obtain ⟨η, hη, hbar⟩ := m_upper_barrier_of_forward hD hf hreg hv hm₀.2
        obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 (1 - η) ×ˢ Icc (sMinusInf f lam) 1)
          (isCompact_Icc.prod isCompact_Icc) fun p hp ↦
            ⟨hp.1.2.trans_lt (sub_lt_self 1 hη.1), hf.sMinusInf_mem_Ioo.1.trans_le hp.2.1⟩
        exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨(mem_phaseRect_iff.mp (hx_rect t₀ ht₀)).1.1,
          hbar hT_pos hx_rect (congrArg Prod.fst hx.apply_zero) hx.2.2.2 t₀ ht₀⟩,
          (mem_phaseRect_iff.mp (hx_rect t₀ ht₀)).2⟩
      · push Not at hstay; obtain ⟨T₂, hT₂, hS₂⟩ := hstay
        exact Or.inr (forward_exit_one_of_gt hD hf hreg hv hp₀ hp₀_ne hs₀_lt
          (hx.restrict_Icc hT₂.1 hT₂.2) hS₂)

private lemma backward_exit_of_out {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) (h_bdry : p₀.1 ≠ 0 ∧ p₀.2 ≠ sMinusInf f lam)
    {T₂ : ℝ} {y : ℝ → ℝ × ℝ}
    (hy : ODE.IsLocalForwardODESol (-geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ T₂ y)
    (h_out : (y T₂).1 < 0 ∨ (y T₂).2 < sMinusInf f lam) :
    ∃ τ₀ ≥ (0 : ℝ), ∃ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (-geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ τ₀ z ∧
      (∀ t ∈ Icc 0 τ₀, z t ∈ phaseRect (sMinusInf f lam)) ∧
      (((z τ₀).1 = 0 ∧ (z τ₀).2 ∈ Icc (sMinusInf f lam) 1) ∨
        ((z τ₀).2 = sMinusInf f lam ∧ (z τ₀).1 ∈ Ico 0 1)) ∧
      (∀ t ∈ Ioo 0 τ₀, (z t).1 ∈ Ioo 0 1 ∧ (z t).2 ∈ Ioo (sMinusInf f lam) 1) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hm₀ := (mem_phaseRect_iff.mp hp₀).1; have hs₀ := (mem_phaseRect_iff.mp hp₀).2
  have hy1_c : ContinuousOn (fun t ↦ (y t).1) (Icc 0 T₂) := fun t ht ↦
    continuous_fst.continuousAt.comp_continuousWithinAt (hy.continuousOn t ht)
  have hy2_c : ContinuousOn (fun t ↦ (y t).2) (Icc 0 T₂) := fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt (hy.continuousOn t ht)
  have h_hit : ∃ u ∈ Icc 0 T₂, (y u).1 = 0 ∨ (y u).2 = sMinusInf f lam := by
    rcases h_out with hm_lt | hs_lt
    · obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hy.nonneg hy1_c
        ⟨hm_lt.le, hy.apply_zero ▸ hm₀.1⟩
      exact ⟨u, hu, Or.inl hu_eq⟩
    · obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hy.nonneg hy2_c
        ⟨hs_lt.le, hy.apply_zero ▸ hs₀.1⟩
      exact ⟨u, hu, Or.inr hu_eq⟩
  let A : Set ℝ := {t ∈ Icc 0 T₂ | (y t).1 = 0 ∨ (y t).2 = sMinusInf f lam}
  have hA_cl : IsClosed A := by
    have h1 := hy1_c.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton : IsClosed {(0 : ℝ)})
    have h2 := hy2_c.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton : IsClosed {sMinusInf f lam})
    convert h1.union h2 using 1
    ext t; simp [A]
  obtain ⟨u₁, hu₁⟩ := h_hit
  let τ₀ : ℝ := sInf A
  have hτ₀_mem : τ₀ ∈ A := hA_cl.csInf_mem ⟨u₁, hu₁⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_mem.1.1 fun h0 ↦ by
    rcases hτ₀_mem.2 with hm | hs
    · exact h_bdry.1 (by rw [← hy.apply_zero]; exact (congrArg (fun t ↦ (y t).1) h0).trans hm)
    · exact h_bdry.2 (by rw [← hy.apply_zero]; exact (congrArg (fun t ↦ (y t).2) h0).trans hs)
  have hτ₀_bef : ∀ t ∈ Ico 0 τ₀, 0 < (y t).1 ∧ sMinusInf f lam < (y t).2 := fun t ht ↦ by
    have ht_le : t ≤ T₂ := ht.2.le.trans hτ₀_mem.1.2
    have hB_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1.1⟩
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
    · push Not at hle
      obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc' ht.1
        (hy1_c.mono (Icc_subset_Icc_right ht_le)) ⟨hle, hy.apply_zero ▸ hm₀.1⟩
      linarith [csInf_le hB_bdd ⟨⟨hw.1, hw.2.trans ht_le⟩, Or.inl hw_eq⟩, hw.2, ht.2]
    · push Not at hle
      obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc' ht.1
        (hy2_c.mono (Icc_subset_Icc_right ht_le)) ⟨hle, hy.apply_zero ▸ hs₀.1⟩
      linarith [csInf_le hB_bdd ⟨⟨hw.1, hw.2.trans ht_le⟩, Or.inr hw_eq⟩, hw.2, ht.2]
  have hm_nn : ∀ t ∈ Icc 0 τ₀, 0 ≤ (y t).1 := fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun ht_eq ↦ ht_eq ▸ ge_of_tendsto
      ((hy1_c τ₀ ⟨hτ₀_mem.1.1, hτ₀_mem.1.2⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ico_mem_nhdsLT hτ₀_pos) fun u hu ↦ ⟨hu.1, hu.2.le.trans hτ₀_mem.1.2⟩)))
      (Filter.mem_of_superset (Ico_mem_nhdsLT hτ₀_pos) fun u hu ↦ (hτ₀_bef u hu).1.le))
      fun ht_lt ↦ (hτ₀_bef t ⟨ht.1, ht_lt⟩).1.le
  have hy_res := hy.restrict_Icc hτ₀_mem.1.1 hτ₀_mem.1.2
  have hs_anti := (s_monotone_signed hD hf hγ hv (convex_Icc 0 τ₀) (σ := -1)
    (fun t ht ↦ hy_res.mem_domain ht) hm_nn
    (fun t ht ↦ (hy_res.hasDerivWithinAt ht).congr_deriv (by
      simp only [Pi.neg_apply, neg_one_smul]))).2 (by norm_num)
  have hy_rect : ∀ t ∈ Icc 0 τ₀, y t ∈ phaseRect (sMinusInf f lam) := fun t ht ↦
    mem_phaseRect_iff.mpr ⟨⟨hm_nn t ht, (hy_res.mem_domain ht).1⟩,
      ⟨(eq_or_lt_of_le ht.2).elim (fun ht_eq ↦ ht_eq ▸ ge_of_tendsto
        ((hy2_c τ₀ ⟨hτ₀_mem.1.1, hτ₀_mem.1.2⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ico_mem_nhdsLT hτ₀_pos) fun u hu ↦ ⟨hu.1, hu.2.le.trans hτ₀_mem.1.2⟩)))
        (Filter.mem_of_superset (Ico_mem_nhdsLT hτ₀_pos) fun u hu ↦ (hτ₀_bef u hu).2.le))
        fun ht_lt ↦ (hτ₀_bef t ⟨ht.1, ht_lt⟩).2.le,
       (hs_anti ⟨le_rfl, hτ₀_mem.1.1⟩ ht ht.1).trans
         (by dsimp only; rw [hy.apply_zero]; exact hs₀.2)⟩⟩
  refine ⟨τ₀, hτ₀_mem.1.1, y, hy_res, hy_rect,
    hτ₀_mem.2.imp (fun hm ↦ ⟨hm, (mem_phaseRect_iff.mp (hy_rect τ₀ ⟨hτ₀_mem.1.1, le_rfl⟩)).2⟩)
      fun hs ↦ ⟨hs, (mem_phaseRect_iff.mp (hy_rect τ₀ ⟨hτ₀_mem.1.1, le_rfl⟩)).1⟩,
    fun t ht ↦ ⟨⟨(hτ₀_bef t ⟨ht.1.le, ht.2⟩).1, (hy_res.mem_domain (Ioo_subset_Icc_self ht)).1⟩,
      ⟨(hτ₀_bef t ⟨ht.1.le, ht.2⟩).2, lt_of_le_of_ne
        (mem_phaseRect_iff.mp (hy_rect t (Ioo_subset_Icc_self ht))).2.2 fun h1 ↦ by
          have hs_strict := backward_strictAnti_s hD hf hγ hv (convex_Icc 0 t)
            (fun u hu ↦ hy_rect u ⟨hu.1, hu.2.trans ht.2.le⟩)
            (fun u hu ↦ by rw [interior_Icc] at hu; exact (hτ₀_bef u ⟨hu.1.le, hu.2.trans ht.2⟩).1)
            (fun u hu ↦ (hy_res.hasDerivWithinAt ⟨hu.1, hu.2.trans ht.2.le⟩).mono
              (Icc_subset_Icc_right ht.2.le))
          have h_lt : (y t).2 < (y 0).2 := hs_strict ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
          rw [hy.apply_zero, h1] at h_lt; exact h_lt.not_ge hs₀.2⟩⟩⟩

private lemma exists_backward_phaseRect_sol {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) (hp₀_ne : p₀ ≠ (0, 1)) :
    (∃ y : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (-geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ y ∧
      (∀ t ∈ Ici 0, y t ∈ phaseRect (sMinusInf f lam)) ∧
      Tendsto y atTop (𝓝 (0, sMinusInf f lam))) ∨
    (∃ τ₀ ≥ (0 : ℝ), ∃ y : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (-geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) p₀ τ₀ y ∧
      (∀ t ∈ Icc 0 τ₀, y t ∈ phaseRect (sMinusInf f lam)) ∧
      (((y τ₀).1 = 0 ∧ (y τ₀).2 ∈ Icc (sMinusInf f lam) 1) ∨
        ((y τ₀).2 = sMinusInf f lam ∧ (y τ₀).1 ∈ Ico 0 1)) ∧
      (∀ t ∈ Ioo 0 τ₀, (y t).1 ∈ Ioo 0 1 ∧ (y t).2 ∈ Ioo (sMinusInf f lam) 1)) := by
  classical
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hLip := (locallyLipschitzOn_geField hD hf.base lam γ v).neg
  have hp₀_dom := phaseRect_subset_openDom hf hp₀
  have hm₀ := (mem_phaseRect_iff.mp hp₀).1; have hs₀ := (mem_phaseRect_iff.mp hp₀).2
  by_cases h_bdry : p₀.1 = 0 ∨ p₀.2 = sMinusInf f lam
  · exact Or.inr ⟨0, le_rfl, fun _ ↦ p₀, ODE.IsLocalForwardODESol.of_zero rfl hp₀_dom,
      fun t ht ↦ (le_antisymm ht.2 ht.1) ▸ hp₀, h_bdry.imp (fun hm ↦ ⟨hm, hs₀⟩) fun hs ↦ ⟨hs, hm₀⟩,
      fun _ ht ↦ absurd ht.2 ht.1.not_gt⟩
  · push Not at h_bdry
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_openDom hLip hp₀_dom with
      ⟨y, hy, _⟩ | ⟨T_max, hT_pos, y, _, hy, _, hexit⟩
    · by_cases hstay : ∀ t ∈ Ici 0, 0 ≤ (y t).1 ∧ sMinusInf f lam ≤ (y t).2
      · have hs_anti := (s_monotone_signed hD hf hγ hv (convex_Ici 0) (σ := -1)
          (fun t ht ↦ hy.mem_domain ht) (fun t ht ↦ (hstay t ht).1)
          (fun t ht ↦ (hy.hasDerivWithinAt ht).congr_deriv (by
            simp only [Pi.neg_apply, neg_one_smul]))).2 (by norm_num)
        have hy_rect : ∀ t ∈ Ici 0, y t ∈ phaseRect (sMinusInf f lam) := fun t ht ↦
          mem_phaseRect_iff.mpr ⟨⟨(hstay t ht).1, (hy.mem_domain ht).1⟩, ⟨(hstay t ht).2,
            (hs_anti le_rfl ht ht).trans (by dsimp only; rw [hy.apply_zero]; exact hs₀.2)⟩⟩
        exact Or.inl ⟨y, hy, hy_rect, backward_limit_zero_sInf hD hf hreg hv hp₀_ne hy hy_rect⟩
      · right; push Not at hstay; obtain ⟨T₂, hT₂, h_out⟩ := hstay
        exact backward_exit_of_out hD hf hreg hv hp₀ h_bdry (hy.restrict_Icc hT₂)
          ((lt_or_ge (y T₂).1 0).elim Or.inl fun h1 ↦ Or.inr (h_out h1))
    · by_cases hstay : ∀ t ∈ Ico 0 T_max, 0 ≤ (y t).1 ∧ sMinusInf f lam ≤ (y t).2
      · exfalso
        have hs_anti := (s_monotone_signed hD hf hγ hv (convex_Ico 0 T_max) (σ := -1)
          (fun t ht ↦ hy.mem_domain ht) (fun t ht ↦ (hstay t ht).1)
          (fun t ht ↦ (hy.hasDerivWithinAt ht).congr_deriv (by
            simp only [Pi.neg_apply, neg_one_smul]))).2 (by norm_num)
        have hy_rect : ∀ t ∈ Ico 0 T_max, y t ∈ phaseRect (sMinusInf f lam) := fun t ht ↦
          mem_phaseRect_iff.mpr ⟨⟨(hstay t ht).1, (hy.mem_domain ht).1⟩, ⟨(hstay t ht).2,
          (hs_anti ⟨le_rfl, hT_pos⟩ ht ht.1).trans
            (by dsimp only; rw [hy.apply_zero]; exact hs₀.2)⟩⟩
        obtain ⟨η, hη, hbar⟩ := m_upper_barrier_of_backward hD hf hreg hv hm₀.2
        obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 (1 - η) ×ˢ Icc (sMinusInf f lam) 1)
          (isCompact_Icc.prod isCompact_Icc) fun p hp ↦
            ⟨hp.1.2.trans_lt (sub_lt_self 1 hη.1), hf.sMinusInf_mem_Ioo.1.trans_le hp.2.1⟩
        exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨(mem_phaseRect_iff.mp (hy_rect t₀ ht₀)).1.1,
          hbar hT_pos hy_rect (congrArg Prod.fst hy.apply_zero) hy.2.2.2 t₀ ht₀⟩,
          (mem_phaseRect_iff.mp (hy_rect t₀ ht₀)).2⟩
      · right; push Not at hstay; obtain ⟨T₂, hT₂, h_out⟩ := hstay
        exact backward_exit_of_out hD hf hreg hv hp₀ h_bdry (hy.restrict_Icc hT₂.1 hT₂.2)
          ((lt_or_ge (y T₂).1 0).elim Or.inl fun h1 ↦ Or.inr (h_out h1))

/-- Maximal time domain in `ℝ` of the phase-plane trajectory starting at `p₀ ∈ phaseRect`
before leaving `phaseRect`. -/
noncomputable def phaseOrbitDom (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) : Set ℝ :=
  ⋃ (a : ℝ) (b : ℝ)
    (_ : a ≤ 0 ∧ 0 ≤ b ∧ ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x ∧ x 0 = p₀),
    Icc a b

/-- Defining equality for `phaseOrbitDom`. -/
theorem phaseOrbitDom_def (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) :
    phaseOrbitDom D f lam γ v p₀ =
      ⋃ (a : ℝ) (b : ℝ)
        (_ : a ≤ 0 ∧ 0 ≤ b ∧ ∃ x : ℝ → ℝ × ℝ,
          ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x ∧
            x 0 = p₀),
        Icc a b := by
  rfl

/-- Canonical trajectory of `geField` inside `phaseRect` starting at `p₀` at `τ = 0`,
defined on `phaseOrbitDom D f lam γ v p₀`. -/
noncomputable def phaseOrbit (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) (τ : ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ (a b : ℝ) (x : ℝ → ℝ × ℝ),
      a ≤ τ ∧ τ ≤ b ∧ a ≤ 0 ∧ 0 ≤ b ∧
        ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x ∧ x 0 = p₀
  then (Classical.choose (Classical.choose_spec (Classical.choose_spec h))) τ
  else p₀

/-- Defining equality for `phaseOrbit`. -/
theorem phaseOrbit_def (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) (τ : ℝ) :
    phaseOrbit D f lam γ v p₀ τ =
      let _ := Classical.propDecidable
      if h : ∃ (a b : ℝ) (x : ℝ → ℝ × ℝ),
          a ≤ τ ∧ τ ≤ b ∧ a ≤ 0 ∧ 0 ≤ b ∧
            ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x ∧
              x 0 = p₀
      then (Classical.choose (Classical.choose_spec (Classical.choose_spec h))) τ
      else p₀ := by
  rfl

lemma mem_phaseOrbitDom_iff {D f : ℝ → ℝ} {lam γ v : ℝ} {p₀ : ℝ × ℝ} {τ : ℝ} :
    τ ∈ phaseOrbitDom D f lam γ v p₀ ↔
      ∃ (a b : ℝ) (x : ℝ → ℝ × ℝ), a ≤ τ ∧ τ ≤ b ∧ a ≤ 0 ∧ 0 ≤ b ∧
        ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x ∧
          x 0 = p₀ := by
  rw [phaseOrbitDom_def]; simp only [mem_iUnion, exists_prop, mem_Icc]
  exact ⟨fun ⟨a, b, ⟨ha0, hb0, x, hx, hx0⟩, haτ, hτb⟩ ↦ ⟨a, b, x, haτ, hτb, ha0, hb0, hx, hx0⟩,
    fun ⟨a, b, x, haτ, hτb, ha0, hb0, hx, hx0⟩ ↦ ⟨a, b, ⟨ha0, hb0, x, hx, hx0⟩, haτ, hτb⟩⟩

lemma zero_mem_phaseOrbitDom {D f : ℝ → ℝ} {lam γ v : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) : (0 : ℝ) ∈ phaseOrbitDom D f lam γ v p₀ :=
  mem_phaseOrbitDom_iff.mpr ⟨0, 0, fun _ ↦ p₀, le_rfl, le_rfl, le_rfl, le_rfl,
    ⟨le_rfl, fun t ht ↦ (le_antisymm ht.2 ht.1) ▸ hp₀, fun t ht ↦ by
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)⟩, rfl⟩

lemma phaseOrbit_eq_of_isLocalODESolIcc {D f : ℝ → ℝ} {a' b' : ℝ} {κ lam γ v : ℝ}
    (hD : DiffusionAssump D a' b') (hf : SourceAssump f κ lam) {p₀ : ℝ × ℝ} {a b : ℝ}
    {x : ℝ → ℝ × ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hx : ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x)
    (hx0 : x 0 = p₀) : EqOn (phaseOrbit D f lam γ v p₀) x (Icc a b) := fun τ hτ ↦ by
  classical
  have hmem : ∃ (a₁ b₁ : ℝ) (y : ℝ → ℝ × ℝ), a₁ ≤ τ ∧ τ ≤ b₁ ∧ a₁ ≤ 0 ∧ 0 ≤ b₁ ∧
      ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a₁ b₁ y ∧
        y 0 = p₀ := ⟨a, b, x, hτ.1, hτ.2, ha0, hb0, hx, hx0⟩
  rw [phaseOrbit_def]; dsimp only; split_ifs
  let a₁ := Classical.choose hmem; let b₁ := Classical.choose (Classical.choose_spec hmem)
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmem))
  have hL0 : max a a₁ ≤ 0 := max_le ha0 hspec.2.2.1
  have h0R : 0 ≤ min b b₁ := le_min hb0 hspec.2.2.2.1
  exact ODE.eqOn_Icc_of_locallyLipschitzOn_mem (locallyLipschitzOn_geField hD hf.base lam γ v)
    ((hspec.2.2.2.2.1.restrict_Icc (le_max_right a a₁) (hL0.trans h0R)
      (min_le_right b b₁)).mono_domain (phaseRect_subset_openDom hf))
    ((hx.restrict_Icc (le_max_left a a₁) (hL0.trans h0R)
      (min_le_left b b₁)).mono_domain (phaseRect_subset_openDom hf))
    ⟨hL0, h0R⟩ (hspec.2.2.2.2.2.trans hx0.symm) ⟨max_le hτ.1 hspec.1, le_min hτ.2 hspec.2.1⟩

lemma phaseOrbit_zero {D f : ℝ → ℝ} {a' b' : ℝ} {κ lam γ v : ℝ}
    (hD : DiffusionAssump D a' b') (hf : SourceAssump f κ lam)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam)) :
    phaseOrbit D f lam γ v p₀ 0 = p₀ :=
  phaseOrbit_eq_of_isLocalODESolIcc hD hf le_rfl le_rfl (x := fun _ ↦ p₀)
    ⟨le_rfl, fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; exact hp₀, fun t ht ↦ by
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)⟩ rfl ⟨le_rfl, le_rfl⟩

lemma phaseOrbit_mem_phaseRect {D f : ℝ → ℝ} {lam γ v : ℝ} {p₀ : ℝ × ℝ} {τ : ℝ}
    (hτ : τ ∈ phaseOrbitDom D f lam γ v p₀) :
    phaseOrbit D f lam γ v p₀ τ ∈ phaseRect (sMinusInf f lam) := by
  have hmem := mem_phaseOrbitDom_iff.mp hτ
  rw [phaseOrbit_def]; dsimp only; split_ifs
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmem))
  exact hspec.2.2.2.2.1.mem_domain ⟨hspec.1, hspec.2.1⟩

lemma convex_phaseOrbitDom {D f : ℝ → ℝ} {lam γ v : ℝ} {p₀ : ℝ × ℝ} :
    Convex ℝ (phaseOrbitDom D f lam γ v p₀) := by
  rw [convex_iff_segment_subset]
  rintro τ₁ hτ₁ τ₂ hτ₂ _ ⟨a, b, ha, hb, hab, rfl⟩
  let τ : ℝ := a * τ₁ + b * τ₂
  have hmin : min τ₁ τ₂ ≤ τ := calc
    min τ₁ τ₂ = a * min τ₁ τ₂ + b * min τ₁ τ₂ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * τ₁ + b * τ₂ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have hmax : τ ≤ max τ₁ τ₂ := calc
    a * τ₁ + b * τ₂ ≤ a * max τ₁ τ₂ + b * max τ₁ τ₂ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max τ₁ τ₂ := by rw [← add_mul, hab, one_mul]
  change τ ∈ phaseOrbitDom D f lam γ v p₀
  rcases le_or_gt τ 0 with hτ0 | hτ0
  · rcases le_total τ₁ τ₂ with h12 | h21
    · rw [min_eq_left h12] at hmin
      obtain ⟨a₁, b₁, x₁, ha₁, _, ha₁0, hb₁0, hx₁, hx₁0⟩ := mem_phaseOrbitDom_iff.mp hτ₁
      exact mem_phaseOrbitDom_iff.mpr ⟨a₁, b₁, x₁, ha₁.trans hmin, hτ0.trans hb₁0, ha₁0, hb₁0,
        hx₁, hx₁0⟩
    · rw [min_eq_right h21] at hmin
      obtain ⟨a₂, b₂, x₂, ha₂, _, ha₂0, hb₂0, hx₂, hx₂0⟩ := mem_phaseOrbitDom_iff.mp hτ₂
      exact mem_phaseOrbitDom_iff.mpr ⟨a₂, b₂, x₂, ha₂.trans hmin, hτ0.trans hb₂0, ha₂0, hb₂0,
        hx₂, hx₂0⟩
  · rcases le_total τ₁ τ₂ with h12 | h21
    · rw [max_eq_right h12] at hmax
      obtain ⟨a₂, b₂, x₂, _, hb₂, ha₂0, hb₂0, hx₂, hx₂0⟩ := mem_phaseOrbitDom_iff.mp hτ₂
      exact mem_phaseOrbitDom_iff.mpr ⟨a₂, b₂, x₂, ha₂0.trans hτ0.le, hmax.trans hb₂, ha₂0, hb₂0,
        hx₂, hx₂0⟩
    · rw [max_eq_left h21] at hmax
      obtain ⟨a₁, b₁, x₁, _, hb₁, ha₁0, hb₁0, hx₁, hx₁0⟩ := mem_phaseOrbitDom_iff.mp hτ₁
      exact mem_phaseOrbitDom_iff.mpr ⟨a₁, b₁, x₁, ha₁0.trans hτ0.le, hmax.trans hb₁, ha₁0, hb₁0,
        hx₁, hx₁0⟩

lemma phaseOrbit_hasDerivWithinAt {D f : ℝ → ℝ} {a' b' : ℝ} {κ lam γ v : ℝ}
    (hD : DiffusionAssump D a' b') (hf : SourceAssump f κ lam)
    {p₀ : ℝ × ℝ} {τ : ℝ} (hτ : τ ∈ phaseOrbitDom D f lam γ v p₀) :
    HasDerivWithinAt (phaseOrbit D f lam γ v p₀)
      (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ)) (phaseOrbitDom D f lam γ v p₀) τ := by
  let J := phaseOrbitDom D f lam γ v p₀; let φ := phaseOrbit D f lam γ v p₀
  have hd_Icc : ∀ {a b : ℝ} {x : ℝ → ℝ × ℝ}, a ≤ 0 → 0 ≤ b →
      ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x →
      x 0 = p₀ → τ ∈ Icc a b → HasDerivWithinAt φ (geField D f lam γ v (φ τ)) (Icc a b) τ := by
    intro a b x ha0 hb0 hx hx0 hτ_ab
    have heq := phaseOrbit_eq_of_isLocalODESolIcc hD hf ha0 hb0 hx hx0
    change HasDerivWithinAt φ (geField D f lam γ v (φ τ)) (Icc a b) τ
    rw [show φ τ = x τ from heq hτ_ab]
    exact (hx.hasDerivWithinAt hτ_ab).congr heq (heq hτ_ab)
  have hsing : ∀ {S : Set ℝ}, S ⊆ {τ} →
      HasDerivWithinAt φ (geField D f lam γ v (φ τ)) S τ := fun hsub ↦
    (hasDerivWithinAt_iff_tendsto_slope.mpr (by
      rw [show ({τ} : Set ℝ) \ {τ} = ∅ by simp, nhdsWithin_empty]; exact tendsto_bot)).mono hsub
  have hleft : HasDerivWithinAt φ (geField D f lam γ v (φ τ)) (J ∩ Iic τ) τ := by
    by_cases h_lt : ∃ τ' ∈ J, τ' < τ
    · obtain ⟨τ', hτ', hlt⟩ := h_lt
      rcases lt_or_ge 0 τ with hτ_pos | hτ_le
      · obtain ⟨a, b, x, haτ, hτb, ha0, hb0, hx, hx0⟩ := mem_phaseOrbitDom_iff.mp hτ
        exact (hd_Icc ha0 hb0 hx hx0 ⟨haτ, hτb⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (J ∩ Iic τ) (Ioi_mem_nhds (ha0.trans_lt hτ_pos)))
            fun _ hu ↦ ⟨hu.2.le, hu.1.2.trans hτb⟩)
      · obtain ⟨a', b', x', ha'τ, _, ha'0, hb'0, hx', hx'0⟩ := mem_phaseOrbitDom_iff.mp hτ'
        exact (hd_Icc ha'0 hb'0 hx' hx'0
            ⟨ha'τ.trans hlt.le, hτ_le.trans hb'0⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (J ∩ Iic τ) (Ioi_mem_nhds (ha'τ.trans_lt hlt)))
            fun _ hu ↦ ⟨hu.2.le, hu.1.2.trans (hτ_le.trans hb'0)⟩)
    · exact hsing fun u ⟨huJ, huτ⟩ ↦ le_antisymm huτ (not_lt.mp fun hlt ↦ h_lt ⟨u, huJ, hlt⟩)
  have hright : HasDerivWithinAt φ (geField D f lam γ v (φ τ)) (J ∩ Ici τ) τ := by
    by_cases h_gt : ∃ τ' ∈ J, τ < τ'
    · obtain ⟨τ', hτ', hgt⟩ := h_gt
      rcases lt_or_ge τ 0 with hτ_neg | hτ_ge
      · obtain ⟨a, b, x, haτ, hτb, ha0, hb0, hx, hx0⟩ := mem_phaseOrbitDom_iff.mp hτ
        exact (hd_Icc ha0 hb0 hx hx0 ⟨haτ, hτb⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (J ∩ Ici τ) (Iio_mem_nhds (hτ_neg.trans_le hb0)))
            fun _ hu ↦ ⟨haτ.trans hu.1.2, hu.2.le⟩)
      · obtain ⟨a', b', x', _, hτb', ha'0, hb'0, hx', hx'0⟩ := mem_phaseOrbitDom_iff.mp hτ'
        exact (hd_Icc ha'0 hb'0 hx' hx'0
            ⟨ha'0.trans hτ_ge, hgt.le.trans hτb'⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (J ∩ Ici τ) (Iio_mem_nhds (hgt.trans_le hτb')))
            fun _ hu ↦ ⟨(ha'0.trans hτ_ge).trans hu.1.2, hu.2.le⟩)
    · exact hsing fun u ⟨huJ, huτ⟩ ↦ le_antisymm (not_lt.mp fun hgt ↦ h_gt ⟨u, huJ, hgt⟩) huτ
  exact (hleft.union hright).mono fun u hu ↦ (le_total u τ).imp (fun h ↦ ⟨hu, h⟩) fun h ↦ ⟨hu, h⟩

lemma phaseOrbit_hasDerivAt {D f : ℝ → ℝ} {a' b' : ℝ} {κ lam γ v : ℝ}
    (hD : DiffusionAssump D a' b') (hf : SourceAssump f κ lam)
    {p₀ : ℝ × ℝ} {τ : ℝ} (hτ : τ ∈ interior (phaseOrbitDom D f lam γ v p₀)) :
    HasDerivAt (phaseOrbit D f lam γ v p₀)
      (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ)) τ :=
  (phaseOrbit_hasDerivWithinAt hD hf (interior_subset hτ)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hτ)

lemma phaseOrbit_unique {D f : ℝ → ℝ} {a' b' : ℝ} {κ lam γ v : ℝ}
    (hD : DiffusionAssump D a' b') (hf : SourceAssump f κ lam)
    {p₀ : ℝ × ℝ} {a b : ℝ} {x : ℝ → ℝ × ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hx : ODE.IsLocalODESolIcc (geField D f lam γ v) (phaseRect (sMinusInf f lam)) a b x)
    (hx0 : x 0 = p₀) :
    Icc a b ⊆ phaseOrbitDom D f lam γ v p₀ ∧
      EqOn x (phaseOrbit D f lam γ v p₀) (Icc a b) :=
  ⟨fun _ hτ ↦ mem_phaseOrbitDom_iff.mpr ⟨a, b, x, hτ.1, hτ.2, ha0, hb0, hx, hx0⟩,
   (phaseOrbit_eq_of_isLocalODESolIcc hD hf ha0 hb0 hx hx0).symm⟩

/-- Forward exit-or-convergence dichotomy for non-equilibrium maximal orbits in `phaseRect`. -/
theorem lemma_orbit_exists_forward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam))
    (hp₀_ne : p₀ ≠ (0, sMinusInf f lam) ∧ p₀ ≠ (0, 1)) :
    (∃ τ₁ ≥ (0 : ℝ), τ₁ ∈ phaseOrbitDom D f lam γ v p₀ ∧
      (phaseOrbit D f lam γ v p₀ τ₁).2 = 1 ∧
      (∀ τ ∈ Ico 0 τ₁, (phaseOrbit D f lam γ v p₀ τ).2 < 1) ∧
      (∀ τ ∈ Ioo 0 τ₁, (phaseOrbit D f lam γ v p₀ τ).1 ∈ Ioo 0 1)) ∨
    (Ici 0 ⊆ phaseOrbitDom D f lam γ v p₀ ∧
      Tendsto (phaseOrbit D f lam γ v p₀) atTop (𝓝 (0, 1))) := by
  rcases exists_forward_phaseRect_sol hD hf hreg hv hp₀ hp₀_ne.1 with
    ⟨x, hx, hx_rect, hx_lim⟩ | ⟨τ₁, hτ₁, x, hx, hx_rect, hx_s1, hx_lt, hx_moo⟩
  · right
    have heq : ∀ T ≥ 0, Icc 0 T ⊆ phaseOrbitDom D f lam γ v p₀ ∧
        EqOn x (phaseOrbit D f lam γ v p₀) (Icc 0 T) := fun T hT ↦
      phaseOrbit_unique hD hf le_rfl hT
        ⟨hT, fun t ht ↦ hx_rect t ht.1, fun t ht ↦ (hx.hasDerivWithinAt ht.1).mono
          Icc_subset_Ici_self⟩ hx.apply_zero
    exact ⟨fun t ht ↦ (heq t ht).1 ⟨ht, le_rfl⟩,
      hx_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq t ht).2 ⟨ht, le_rfl⟩)⟩
  · left
    have huniq := phaseOrbit_unique hD hf le_rfl hτ₁
      ⟨hτ₁, hx_rect, fun t ht ↦ hx.hasDerivWithinAt ht⟩ hx.apply_zero
    exact ⟨τ₁, hτ₁, huniq.1 ⟨hτ₁, le_rfl⟩, huniq.2 ⟨hτ₁, le_rfl⟩ ▸ hx_s1,
      fun τ hτ ↦ huniq.2 (Ico_subset_Icc_self hτ) ▸ hx_lt τ hτ,
      fun τ hτ ↦ huniq.2 (Ioo_subset_Icc_self hτ) ▸ hx_moo τ hτ⟩

/-- Backward entry-or-convergence dichotomy for non-equilibrium maximal orbits in `phaseRect`. -/
theorem lemma_orbit_exists_backward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam))
    (hp₀_ne : p₀ ≠ (0, sMinusInf f lam) ∧ p₀ ≠ (0, 1)) :
    (∃ τ₀ ≤ (0 : ℝ), τ₀ ∈ phaseOrbitDom D f lam γ v p₀ ∧
      (((phaseOrbit D f lam γ v p₀ τ₀).1 = 0 ∧
          (phaseOrbit D f lam γ v p₀ τ₀).2 ∈ Icc (sMinusInf f lam) 1) ∨
        ((phaseOrbit D f lam γ v p₀ τ₀).2 = sMinusInf f lam ∧
          (phaseOrbit D f lam γ v p₀ τ₀).1 ∈ Ico 0 1)) ∧
      (∀ τ ∈ Ioo τ₀ 0, (phaseOrbit D f lam γ v p₀ τ).1 ∈ Ioo 0 1 ∧
        (phaseOrbit D f lam γ v p₀ τ).2 ∈ Ioo (sMinusInf f lam) 1)) ∨
    (Iic 0 ⊆ phaseOrbitDom D f lam γ v p₀ ∧
      Tendsto (phaseOrbit D f lam γ v p₀) atBot (𝓝 (0, sMinusInf f lam))) := by
  rcases exists_backward_phaseRect_sol hD hf hreg hv hp₀ hp₀_ne.2 with
    ⟨y, hy, hy_rect, hy_lim⟩ | ⟨τ₀, hτ₀, y, hy, hy_rect, hy_bdry, hy_oo⟩
  · right
    have heq : ∀ T ≥ 0, Icc (-T) 0 ⊆ phaseOrbitDom D f lam γ v p₀ ∧
        EqOn (fun t ↦ y (-t)) (phaseOrbit D f lam γ v p₀) (Icc (-T) 0) := fun T hT ↦ by
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc (-T) 0) (Ici 0) := fun u hu ↦ neg_nonneg.mpr hu.2
      exact phaseOrbit_unique hD hf (neg_nonpos.mpr hT) le_rfl
        ⟨neg_nonpos.mpr hT, fun t ht ↦ hy_rect (-t) (hmaps ht), fun t ht ↦ by
          simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply, neg_neg] using
            (hy.hasDerivWithinAt (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps⟩
        (by simpa using hy.apply_zero)
    exact ⟨fun t ht ↦ (heq (-t) (neg_nonneg.mpr ht)).1 ⟨by linarith, ht⟩,
      (hy_lim.comp tendsto_neg_atBot_atTop).congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht ↦
        (heq (-t) (neg_nonneg.mpr ht)).2 ⟨by linarith, ht⟩)⟩
  · left
    have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc (-τ₀) 0) (Icc 0 τ₀) := fun u hu ↦
      ⟨neg_nonneg.mpr hu.2, by linarith [hu.1]⟩
    have huniq := phaseOrbit_unique hD hf (neg_nonpos.mpr hτ₀) le_rfl
      ⟨neg_nonpos.mpr hτ₀, fun t ht ↦ hy_rect (-t) (hmaps ht), fun t ht ↦ by
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply, neg_neg] using
          (hy.hasDerivWithinAt (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps⟩
      (by simpa using hy.apply_zero)
    refine ⟨-τ₀, neg_nonpos.mpr hτ₀, huniq.1 ⟨le_rfl, neg_nonpos.mpr hτ₀⟩, ?_, fun τ hτ ↦ ?_⟩
    · rw [← huniq.2 ⟨le_rfl, neg_nonpos.mpr hτ₀⟩]; simpa only [neg_neg] using hy_bdry
    · simpa only [← huniq.2 ⟨hτ.1.le, hτ.2.le⟩] using
        hy_oo (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-- For any non-equilibrium initial point `p₀ ∈ phaseRect (sMinusInf f lam)`, the canonical
trajectory `phaseOrbit D f lam γ v p₀` is a maximal trajectory in `phaseRect` satisfying the
forward exit-or-convergence dichotomy and the backward entry-or-convergence dichotomy. -/
theorem lemma_orbit_exists {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ phaseRect (sMinusInf f lam))
    (hp₀_ne : p₀ ≠ (0, sMinusInf f lam) ∧ p₀ ≠ (0, 1)) :
    (0 ∈ phaseOrbitDom D f lam γ v p₀ ∧ phaseOrbit D f lam γ v p₀ 0 = p₀ ∧
      (∀ τ ∈ phaseOrbitDom D f lam γ v p₀,
        phaseOrbit D f lam γ v p₀ τ ∈ phaseRect (sMinusInf f lam) ∧
          HasDerivWithinAt (phaseOrbit D f lam γ v p₀)
            (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ))
            (phaseOrbitDom D f lam γ v p₀) τ)) ∧
    ((∃ τ₁ ≥ (0 : ℝ), τ₁ ∈ phaseOrbitDom D f lam γ v p₀ ∧
        (phaseOrbit D f lam γ v p₀ τ₁).2 = 1 ∧
        (∀ τ ∈ Ico 0 τ₁, (phaseOrbit D f lam γ v p₀ τ).2 < 1) ∧
        (∀ τ ∈ Ioo 0 τ₁, (phaseOrbit D f lam γ v p₀ τ).1 ∈ Ioo 0 1)) ∨
      (Ici 0 ⊆ phaseOrbitDom D f lam γ v p₀ ∧
        Tendsto (phaseOrbit D f lam γ v p₀) atTop (𝓝 (0, 1)))) ∧
    ((∃ τ₀ ≤ (0 : ℝ), τ₀ ∈ phaseOrbitDom D f lam γ v p₀ ∧
        (((phaseOrbit D f lam γ v p₀ τ₀).1 = 0 ∧
            (phaseOrbit D f lam γ v p₀ τ₀).2 ∈ Icc (sMinusInf f lam) 1) ∨
          ((phaseOrbit D f lam γ v p₀ τ₀).2 = sMinusInf f lam ∧
            (phaseOrbit D f lam γ v p₀ τ₀).1 ∈ Ico 0 1)) ∧
        (∀ τ ∈ Ioo τ₀ 0, (phaseOrbit D f lam γ v p₀ τ).1 ∈ Ioo 0 1 ∧
          (phaseOrbit D f lam γ v p₀ τ).2 ∈ Ioo (sMinusInf f lam) 1)) ∨
      (Iic 0 ⊆ phaseOrbitDom D f lam γ v p₀ ∧
        Tendsto (phaseOrbit D f lam γ v p₀) atBot (𝓝 (0, sMinusInf f lam)))) :=
  ⟨⟨zero_mem_phaseOrbitDom hp₀, phaseOrbit_zero hD hf hp₀, fun _ hτ ↦
      ⟨phaseOrbit_mem_phaseRect hτ, phaseOrbit_hasDerivWithinAt hD hf hτ⟩⟩,
   lemma_orbit_exists_forward hD hf hreg hv hp₀ hp₀_ne,
   lemma_orbit_exists_backward hD hf hreg hv hp₀ hp₀_ne⟩

end MaximalOrbits

end Papers.arxiv_2202_07748
