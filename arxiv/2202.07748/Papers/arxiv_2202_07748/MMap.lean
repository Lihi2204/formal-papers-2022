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

public import Papers.arxiv_2202_07748.PhasePlane

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The $\mathfrak{M}$-Mapping, ODE `(3.10)`, and Ordering in $\varepsilon$

Formalization of Definition 1, differential equations `(3.10a)`--`(3.10b)`, integral equation,
and monotonicity/ordering in $\varepsilon$ from Section 3.2 of Mitra, Hughes, Sonner, Eberl, and
Dockery,
*Travelling waves in a PDE--ODE coupled system with nonlinear diffusion* (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.orbitMMap`
* `Papers.arxiv_2202_07748.epsMMap`
* `Papers.arxiv_2202_07748.epsMMap_mem_Ico`
* `Papers.arxiv_2202_07748.epsMMap_one`
* `Papers.arxiv_2202_07748.epsMMap_pos_of_le`
* `Papers.arxiv_2202_07748.epsMMap_continuousOn`
* `Papers.arxiv_2202_07748.orbitMMap_hasDerivAt`
* `Papers.arxiv_2202_07748.epsMMap_hasDerivAt`
* `Papers.arxiv_2202_07748.epsMMap_phi_hasDerivAt`
* `Papers.arxiv_2202_07748.epsMMap_integral_eq`
* `Papers.arxiv_2202_07748.epsMMap_phi_hasDerivWithinAt`
* `Papers.arxiv_2202_07748.epsMMap_hasDerivWithinAt`
* `Papers.arxiv_2202_07748.epsMMap_mono_eps`
* `Papers.arxiv_2202_07748.epsMMap_strictMono_eps`
* `Papers.arxiv_2202_07748.epsMMap_exists_uniform_upper_bound`

## Source correspondence

- `ms.tex`:
  - Section 3.2: `orbitMMap`, `epsMMap`, domain,
    range, and continuity on `[s_{-∞}, 1]`.
  - Section 3.2: `orbitMMap_hasDerivAt`,
    `epsMMap_hasDerivAt`, `epsMMap_phi_hasDerivAt`, `epsMMap_integral_eq`,
    `epsMMap_phi_hasDerivWithinAt`, `epsMMap_hasDerivWithinAt`.
  - Section 3.2: `epsMMap_mono_eps`, `epsMMap_strictMono_eps`,
    and uniform upper bound away from `m = 1` for `ε ∈ (0, ε₀]`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Definition and Orbit Structure of `orbitMMap` and `epsMMap` -/

section MMapDef

/-- The $\mathfrak{M}$-mapping associated with the maximal phase-plane orbit
`phaseOrbit D f lam γ v p₀` on `phaseOrbitDom D f lam γ v p₀`. -/
noncomputable def orbitMMap (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) (s : ℝ) : ℝ :=
  mMap (sMinusInf f lam) (phaseOrbitDom D f lam γ v p₀) (phaseOrbit D f lam γ v p₀) s

/-- Defining equality for `orbitMMap`. -/
theorem orbitMMap_def (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) :
    orbitMMap D f lam γ v p₀ = fun s ↦
      mMap (sMinusInf f lam) (phaseOrbitDom D f lam γ v p₀) (phaseOrbit D f lam γ v p₀) s := by
  rfl

@[simp]
theorem orbitMMap_apply (D f : ℝ → ℝ) (lam γ v : ℝ) (p₀ : ℝ × ℝ) (s : ℝ) :
    orbitMMap D f lam γ v p₀ s =
      mMap (sMinusInf f lam) (phaseOrbitDom D f lam γ v p₀) (phaseOrbit D f lam γ v p₀) s := by
  rfl

/-- The regularized $\mathfrak{M}^\varepsilon$-mapping originating at `(ε, 1)`. -/
noncomputable def epsMMap (D f : ℝ → ℝ) (lam γ v ε : ℝ) (s : ℝ) : ℝ :=
  orbitMMap D f lam γ v (ε, 1) s

/-- Defining equality for `epsMMap`. -/
theorem epsMMap_def (D f : ℝ → ℝ) (lam γ v ε : ℝ) :
    epsMMap D f lam γ v ε = orbitMMap D f lam γ v (ε, 1) := by
  rfl

@[simp]
theorem epsMMap_apply (D f : ℝ → ℝ) (lam γ v ε s : ℝ) :
    epsMMap D f lam γ v ε s = orbitMMap D f lam γ v (ε, 1) s := by
  rfl

private lemma eps_init_mem_phaseRect {f : ℝ → ℝ} {κ lam ε : ℝ} (hf : SourceAssump f κ lam)
    (hε : ε ∈ Ioo (0 : ℝ) 1) : (ε, (1 : ℝ)) ∈ phaseRect (sMinusInf f lam) :=
  mem_phaseRect_iff.mpr ⟨⟨hε.1.le, hε.2⟩, ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩⟩

private lemma geField_snd_pos {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {p : ℝ × ℝ} (hp : p ∈ phaseRect (sMinusInf f lam)) (hm : 0 < p.1) :
    0 < (geField D f lam γ v p).2 := by
  have hms := mem_phaseRect_iff.mp hp
  have hs_oc : p.2 ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hms.2.1, hms.2.2⟩
  rw [← Prod.eta p, geField_apply, fExt_of_le_one f hms.2.2, dExt_of_pos D hm]
  exact mul_pos (mul_pos (mul_pos (div_pos hγ hv) (hf.base.pos _ hs_oc)) hm)
    (hD.pos _ ⟨hm, hms.1.2⟩)

private lemma phaseOrbit_snd_strictMono_of_m_pos {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (hsub : J ⊆ phaseOrbitDom D f lam γ v p₀)
    (hm_pos : ∀ τ ∈ interior J, 0 < (phaseOrbit D f lam γ v p₀ τ).1) :
    StrictMonoOn (fun τ ↦ (phaseOrbit D f lam γ v p₀ τ).2) J := by
  refine strictMonoOn_of_deriv_pos hJ
    (fun τ hτ ↦ continuous_snd.continuousAt.comp_continuousWithinAt
      ((phaseOrbit_hasDerivWithinAt hD hf (hsub hτ)).continuousWithinAt.mono hsub)) fun τ hτ ↦ ?_
  have hd : HasDerivAt (fun t ↦ (phaseOrbit D f lam γ v p₀ t).2)
      (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ)).2 τ := by
    have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hsub (interior_subset hτ))).mono
      hsub).hasDerivAt (mem_interior_iff_mem_nhds.mp hτ)
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt).congr_deriv rfl
  rw [hd.deriv]
  exact geField_snd_pos hD hf hγ hv (phaseOrbit_mem_phaseRect (hsub (interior_subset hτ)))
    (hm_pos τ hτ)

/-- For any `ε ∈ (0, 1)`, the maximal domain of the orbit through `(ε, 1)` lies in `(-∞, 0]`. -/
lemma phaseOrbitDom_eps_subset_Iic {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    phaseOrbitDom D f lam γ v (ε, 1) ⊆ Iic 0 := by
  intro τ hτ; by_contra hgt; rw [mem_Iic, not_le] at hgt
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₀ := eps_init_mem_phaseRect hf hε
  let orb := phaseOrbit D f lam γ v (ε, 1)
  have h0τ : Icc 0 τ ⊆ phaseOrbitDom D f lam γ v (ε, 1) := by
    have h := convex_phaseOrbitDom.segment_subset (zero_mem_phaseOrbitDom hp₀) hτ
    rwa [segment_eq_Icc hgt.le] at h
  have hc1 : ContinuousOn (fun t ↦ (orb t).1) (Icc 0 τ) := fun t ht ↦
    continuous_fst.continuousAt.comp_continuousWithinAt
      ((phaseOrbit_hasDerivWithinAt hD hf (h0τ ht)).continuousWithinAt.mono h0τ)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hc1 0 ⟨le_rfl, hgt.le⟩).tendsto (Ioi_mem_nhds (by
      simpa only [orb, phaseOrbit_zero hD hf hp₀] using hε.1)))
  let t₁ := min τ (δ / 2); have ht₁_pos : 0 < t₁ := lt_min hgt (half_pos hδ_pos)
  have hsub1 : Icc 0 t₁ ⊆ phaseOrbitDom D f lam γ v (ε, 1) := fun t ht ↦
    h0τ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Icc 0 t₁) hsub1
    fun t ht ↦ by
      rw [interior_Icc] at ht
      refine hball ⟨Metric.mem_ball.mpr ?_, ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2, min_le_right τ (δ / 2)]
  have h1_lt := hstrict ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos
  dsimp only at h1_lt; rw [phaseOrbit_zero hD hf hp₀] at h1_lt
  exact h1_lt.not_ge
    (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hsub1 ⟨ht₁_pos.le, le_rfl⟩))).2.2

private lemma phaseOrbit_eq_const_of_eq_eqm {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ c : ℝ × ℝ} {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (hsub : Icc u₀ u₁ ⊆ phaseOrbitDom D f lam γ v p₀)
    (hc : c = (0, sMinusInf f lam) ∨ c = (0, 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc u₀ u₁)
    (heq : phaseOrbit D f lam γ v p₀ t₀ = c) :
    EqOn (phaseOrbit D f lam γ v p₀) (fun _ ↦ c) (Icc u₀ u₁) := by
  have hc_rect : c ∈ phaseRect (sMinusInf f lam) := by
    rcases hc with rfl | rfl
    · exact mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩⟩
    · exact mem_phaseRect_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩⟩
  have hdom : ∀ p ∈ phaseRect (sMinusInf f lam), p ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p hp ↦
    ⟨(mem_phaseRect_iff.mp hp).1.2, hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hp).2.1⟩
  have hsol : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) u₀ u₁
      (phaseOrbit D f lam γ v p₀) :=
    ⟨hu, fun t ht ↦ hdom _ (phaseOrbit_mem_phaseRect (hsub ht)),
      fun t ht ↦ (phaseOrbit_hasDerivWithinAt hD hf (hsub ht)).mono hsub⟩
  have hzero : geField D f lam γ v c = 0 := (geField_eq_zero_iff hD hf hreg hv hc_rect).mpr hc
  exact ODE.eqOn_Icc_of_locallyLipschitzOn_mem (locallyLipschitzOn_geField hD hf.base lam γ v)
    hsol ⟨hu, fun _ _ ↦ hdom c hc_rect, fun t _ ↦ hzero ▸ hasDerivWithinAt_const t _ c⟩ ht₀ heq

private lemma not_mem_dom_left_of_bdry {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) {τ₀ : ℝ} (hτ₀_neg : τ₀ < 0)
    (hτ₀_dom : τ₀ ∈ phaseOrbitDom D f lam γ v (ε, 1))
    (hτ₀_bd : ((phaseOrbit D f lam γ v (ε, 1) τ₀).1 = 0 ∧
        (phaseOrbit D f lam γ v (ε, 1) τ₀).2 ∈ Icc (sMinusInf f lam) 1) ∨
      ((phaseOrbit D f lam γ v (ε, 1) τ₀).2 = sMinusInf f lam ∧
        (phaseOrbit D f lam γ v (ε, 1) τ₀).1 ∈ Ico 0 1))
    (h_oo : ∀ τ ∈ Ioo τ₀ 0, (phaseOrbit D f lam γ v (ε, 1) τ).1 ∈ Ioo 0 1 ∧
      (phaseOrbit D f lam γ v (ε, 1) τ).2 ∈ Ioo (sMinusInf f lam) 1) :
    ∀ τ ∈ phaseOrbitDom D f lam γ v (ε, 1), τ₀ ≤ τ := by
  intro τ hτ; by_contra hlt; push Not at hlt
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₀ := eps_init_mem_phaseRect hf hε
  let orb := phaseOrbit D f lam γ v (ε, 1)
  have hτ0 : Icc τ 0 ⊆ phaseOrbitDom D f lam γ v (ε, 1) := by
    have := convex_phaseOrbitDom.segment_subset hτ (zero_mem_phaseOrbitDom hp₀)
    rwa [segment_eq_Icc (hlt.trans hτ₀_neg).le] at this
  rcases hτ₀_bd with ⟨hm0, hs_cc⟩ | ⟨hs0, hm_co⟩
  · rcases eq_or_lt_of_le hs_cc.1 with hsi | hs_gt
    · have hc := phaseOrbit_eq_const_of_eq_eqm hD hf hreg hv hτ₀_neg.le
        (fun t ht ↦ hτ0 ⟨hlt.le.trans ht.1, ht.2⟩) (Or.inl rfl) ⟨le_rfl, hτ₀_neg.le⟩
        (Prod.ext hm0 hsi.symm) ⟨hτ₀_neg.le, le_rfl⟩
      rw [phaseOrbit_zero hD hf hp₀] at hc; exact hε.1.ne' (congrArg Prod.fst hc)
    · have hs_lt : (orb τ₀).2 < 1 := by
        have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Icc τ₀ 0)
          (fun t ht ↦ hτ0 ⟨hlt.le.trans ht.1, ht.2⟩) fun t ht ↦ by
            rw [interior_Icc] at ht; exact (h_oo t ht).1.1
        have hlt1 := hstrict ⟨le_rfl, hτ₀_neg.le⟩ ⟨hτ₀_neg.le, le_rfl⟩ hτ₀_neg
        dsimp only at hlt1; rwa [phaseOrbit_zero hD hf hp₀] at hlt1
      have hxt := ((phaseOrbit_hasDerivWithinAt hD hf hτ₀_dom).mono hτ0).hasDerivAt
        (Icc_mem_nhds hlt hτ₀_neg)
      have hd1 : HasDerivAt (fun t ↦ (orb t).1) (v * ell f lam γ (orb τ₀).2) τ₀ := by
        refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hxt).congr_deriv ?_
        change (geField D f lam γ v (orb τ₀)).1 = v * ell f lam γ (orb τ₀).2
        rw [← Prod.eta (orb τ₀), geField_apply, ellExt_eq_ell f lam γ hs_cc.2, hm0, sub_zero]
      obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono τ₀ fun _ (hu : _ ∈ Iio τ₀) ↦ ne_of_lt hu)).eventually
          (Ioi_mem_nhds (mul_pos hv (hf.ell_pos_on_Ioo hγ _ ⟨hs_gt, hs_lt⟩))) |>.and
          (Ioo_mem_nhdsLT hlt) |>.and self_mem_nhdsWithin).exists
      rw [slope_def_field, hm0, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
      linarith [(mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
        (hτ0 ⟨hu_gt.1.le, (hu_gt.2.trans hτ₀_neg).le⟩))).1.1,
        show (orb u).1 < 0 by nlinarith [sub_neg.mpr hu_lt]]
  · rcases eq_or_lt_of_le hm_co.1 with hm0 | hm_pos
    · have hc := phaseOrbit_eq_const_of_eq_eqm hD hf hreg hv hτ₀_neg.le
        (fun t ht ↦ hτ0 ⟨hlt.le.trans ht.1, ht.2⟩) (Or.inl rfl) ⟨le_rfl, hτ₀_neg.le⟩
        (Prod.ext hm0.symm hs0) ⟨hτ₀_neg.le, le_rfl⟩
      rw [phaseOrbit_zero hD hf hp₀] at hc; exact hε.1.ne' (congrArg Prod.fst hc)
    · have hc1 : ContinuousOn (fun t ↦ (orb t).1) (Icc τ τ₀) := fun t ht ↦
        continuous_fst.continuousAt.comp_continuousWithinAt
          ((phaseOrbit_hasDerivWithinAt hD hf
            (hτ0 ⟨ht.1, ht.2.trans hτ₀_neg.le⟩)).continuousWithinAt.mono
            fun u hu ↦ hτ0 ⟨hu.1, hu.2.trans hτ₀_neg.le⟩)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hc1 τ₀ ⟨hlt.le, le_rfl⟩).tendsto (Ioi_mem_nhds hm_pos))
      let t₁ := max τ (τ₀ - δ / 2); have ht₁_lt : t₁ < τ₀ := max_lt hlt (by linarith)
      have hsub1 : Icc t₁ τ₀ ⊆ phaseOrbitDom D f lam γ v (ε, 1) := fun t ht ↦
        hτ0 ⟨(le_max_left τ _).trans ht.1, ht.2.trans hτ₀_neg.le⟩
      have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Icc t₁ τ₀) hsub1
        fun t ht ↦ by
          rw [interior_Icc] at ht
          refine hball ⟨Metric.mem_ball.mpr ?_, ⟨(le_max_left τ _).trans ht.1.le, ht.2.le⟩⟩
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith [ht.1, le_max_right τ (τ₀ - δ / 2)]
      have hlt_s := hstrict ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt
      dsimp only at hlt_s; rw [hs0] at hlt_s
      exact hlt_s.not_ge (mem_phaseRect_iff.mp
        (phaseOrbit_mem_phaseRect (hsub1 ⟨le_rfl, ht₁_lt.le⟩))).2.1

private lemma eps_orbit_classification {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let J := phaseOrbitDom D f lam γ v (ε, 1)
    let orb := phaseOrbit D f lam γ v (ε, 1)
    J ⊆ Iic 0 ∧
    (∀ τ ∈ interior J, (orb τ).1 ∈ Ioo 0 1 ∧ (orb τ).2 ∈ Ioo (sMinusInf f lam) 1) ∧
    (0 < (orb 0).1) ∧
    ((∃ τ₀ < (0 : ℝ), J = Icc τ₀ 0 ∧ (∀ τ ∈ Ioo τ₀ 0, (orb τ).1 ∈ Ioo 0 1 ∧
        (orb τ).2 ∈ Ioo (sMinusInf f lam) 1) ∧
      (((orb τ₀).1 = 0 ∧ (orb τ₀).2 ∈ Ioo (sMinusInf f lam) 1) ∨
        ((orb τ₀).2 = sMinusInf f lam ∧ (orb τ₀).1 ∈ Ioo 0 1))) ∨
    (J = Iic 0 ∧ Tendsto orb atBot (𝓝 (0, sMinusInf f lam)))) := by
  intro J orb
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₀ := eps_init_mem_phaseRect hf hε
  have hp₀_ne : (ε, (1 : ℝ)) ≠ (0, sMinusInf f lam) ∧ (ε, (1 : ℝ)) ≠ (0, 1) :=
    ⟨fun h ↦ hε.1.ne' (congrArg Prod.fst h), fun h ↦ hε.1.ne' (congrArg Prod.fst h)⟩
  have hJ_Iic := phaseOrbitDom_eps_subset_Iic hD hf hreg hv hε
  have horb0 : (orb 0).1 = ε := by simp only [orb, phaseOrbit_zero hD hf hp₀]
  rcases lemma_orbit_exists_backward hD hf hreg hv hp₀ hp₀_ne with
    ⟨τ₀, hτ₀_le, hτ₀_dom, hτ₀_bd, h_oo⟩ | ⟨hIic_sub, hlim⟩
  · have hτ₀_neg : τ₀ < 0 := lt_of_le_of_ne hτ₀_le fun h0 ↦ by
      rw [h0, phaseOrbit_zero hD hf hp₀] at hτ₀_bd
      rcases hτ₀_bd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hε.1.ne' h1
      · exact hf.sMinusInf_mem_Ioo_one.2.ne' h2
    have hτ₀_sub : Icc τ₀ 0 ⊆ J := fun t ht ↦ by
      have h := convex_phaseOrbitDom.segment_subset hτ₀_dom (zero_mem_phaseOrbitDom hp₀)
      rw [segment_eq_Icc hτ₀_neg.le] at h; exact h ht
    have hτ₀_bd_strict : ((orb τ₀).1 = 0 ∧ (orb τ₀).2 ∈ Ioo (sMinusInf f lam) 1) ∨
        ((orb τ₀).2 = sMinusInf f lam ∧ (orb τ₀).1 ∈ Ioo 0 1) := by
      rcases hτ₀_bd with ⟨hm0, hs_cc⟩ | ⟨hs0, hm_co⟩
      · have hs_gt : sMinusInf f lam < (orb τ₀).2 := by
          by_contra hle
          have hs_eq : (orb τ₀).2 = sMinusInf f lam := le_antisymm (not_lt.mp hle) hs_cc.1
          have hc := phaseOrbit_eq_const_of_eq_eqm hD hf hreg hv hτ₀_neg.le hτ₀_sub (Or.inl rfl)
            ⟨le_rfl, hτ₀_neg.le⟩ (Prod.ext hm0 hs_eq) ⟨hτ₀_neg.le, le_rfl⟩
          rw [phaseOrbit_zero hD hf hp₀] at hc; exact hε.1.ne' (congrArg Prod.fst hc)
        have hs_lt : (orb τ₀).2 < 1 := by
          have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Icc τ₀ 0)
            hτ₀_sub fun t ht ↦ by rw [interior_Icc] at ht; exact (h_oo t ht).1.1
          have hlt := hstrict ⟨le_rfl, hτ₀_neg.le⟩ ⟨hτ₀_neg.le, le_rfl⟩ hτ₀_neg
          dsimp only at hlt; rwa [phaseOrbit_zero hD hf hp₀] at hlt
        exact Or.inl ⟨hm0, hs_gt, hs_lt⟩
      · have hm_pos : 0 < (orb τ₀).1 := lt_of_le_of_ne hm_co.1 fun hm0 ↦ by
          have hc := phaseOrbit_eq_const_of_eq_eqm hD hf hreg hv hτ₀_neg.le hτ₀_sub (Or.inl rfl)
            ⟨le_rfl, hτ₀_neg.le⟩ (Prod.ext hm0.symm hs0) ⟨hτ₀_neg.le, le_rfl⟩
          rw [phaseOrbit_zero hD hf hp₀] at hc; exact hε.1.ne' (congrArg Prod.fst hc)
        exact Or.inr ⟨hs0, hm_pos, hm_co.2⟩
    have hmin := not_mem_dom_left_of_bdry hD hf hreg hv hε hτ₀_neg hτ₀_dom hτ₀_bd h_oo
    have hJ_eq : J = Icc τ₀ 0 := Set.Subset.antisymm (fun τ hτ ↦ ⟨hmin τ hτ, hJ_Iic hτ⟩) hτ₀_sub
    refine ⟨hJ_Iic, fun τ hτ ↦ ?_, horb0 ▸ hε.1, Or.inl ⟨τ₀, hτ₀_neg, hJ_eq, h_oo, hτ₀_bd_strict⟩⟩
    rw [hJ_eq, interior_Icc] at hτ; exact h_oo τ hτ
  · have hJ_eq : J = Iic 0 := Set.Subset.antisymm hJ_Iic hIic_sub
    have hm_pos : ∀ τ ≤ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 := fun τ hτ ↦ by
      refine ⟨lt_of_le_of_ne (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub hτ))).1.1
        fun h0 ↦ ?_, (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub hτ))).1.2⟩
      let A : Set ℝ := {t ∈ Icc τ 0 | (orb t).1 = 0}
      have hsubτ : Icc τ 0 ⊆ J := fun t ht ↦ hIic_sub ht.2
      have hcont : ContinuousOn (fun t ↦ (orb t).1) (Icc τ 0) := fun t ht ↦
        continuous_fst.continuousAt.comp_continuousWithinAt
          ((phaseOrbit_hasDerivWithinAt hD hf (hsubτ ht)).continuousWithinAt.mono hsubτ)
      let t₀ : ℝ := sSup A
      have ht₀ : t₀ ∈ A := (hcont.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton).csSup_mem ⟨τ, ⟨le_rfl, hτ⟩, h0.symm⟩ ⟨0, fun _ h ↦ h.1.2⟩
      have ht₀_lt : t₀ < 0 := lt_of_le_of_ne ht₀.1.2 fun h ↦ by linarith [h ▸ ht₀.2, horb0, hε.1]
      have hgt0 : ∀ t ∈ Ioo t₀ 0, 0 < (orb t).1 := fun t ht ↦
        lt_of_le_of_ne (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub ht.2.le))).1.1
          fun h ↦ by
            have hle := le_csSup (⟨0, fun _ h ↦ h.1.2⟩ : BddAbove A)
              ⟨⟨ht₀.1.1.trans ht.1.le, ht.2.le⟩, h.symm⟩
            exact hle.not_gt ht.1
      have hrect_t₀ := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub ht₀.1.2))
      have hs_gt : sMinusInf f lam < (orb t₀).2 := lt_of_le_of_ne hrect_t₀.2.1 fun hsi ↦ by
        have hc := phaseOrbit_eq_const_of_eq_eqm hD hf hreg hv ht₀_lt.le
          (fun t ht ↦ hIic_sub ht.2) (Or.inl rfl) ⟨le_rfl, ht₀_lt.le⟩
          (Prod.ext ht₀.2 hsi.symm) ⟨ht₀_lt.le, le_rfl⟩
        rw [phaseOrbit_zero hD hf hp₀] at hc; exact hε.1.ne' (congrArg Prod.fst hc)
      have hs_lt : (orb t₀).2 < 1 := by
        have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Icc t₀ 0)
          (fun t ht ↦ hIic_sub ht.2) fun t ht ↦ by rw [interior_Icc] at ht; exact hgt0 t ht
        have hlt := hstrict ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt
        dsimp only at hlt; rwa [phaseOrbit_zero hD hf hp₀] at hlt
      have hxt := phaseOrbit_hasDerivAt hD hf
        (show t₀ ∈ interior (phaseOrbitDom D f lam γ v (ε, 1)) from by
          change t₀ ∈ interior J; rw [hJ_eq, interior_Iic]; exact ht₀_lt)
      have hd1 : HasDerivAt (fun t ↦ (orb t).1) (v * ell f lam γ (orb t₀).2) t₀ := by
        refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hxt).congr_deriv ?_
        change (geField D f lam γ v (orb t₀)).1 = v * ell f lam γ (orb t₀).2
        rw [← Prod.eta (orb t₀), geField_apply, ellExt_eq_ell f lam γ hrect_t₀.2.2, ht₀.2,
          sub_zero]
      obtain ⟨u, hu_sl, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono t₀ fun _ (hu : _ ∈ Iio t₀) ↦ ne_of_lt hu)).eventually
          (Ioi_mem_nhds (mul_pos hv (hf.ell_pos_on_Ioo hγ _ ⟨hs_gt, hs_lt⟩))) |>.and
          self_mem_nhdsWithin).exists
      rw [slope_def_field, ht₀.2, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
      linarith [(mem_phaseRect_iff.mp
        (phaseOrbit_mem_phaseRect (hIic_sub (hu_lt.le.trans ht₀_lt.le)))).1.1,
        show (orb u).1 < 0 by nlinarith [sub_neg.mpr hu_lt]]
    have hstrict := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv (convex_Iic 0) hIic_sub
      fun t ht ↦ (hm_pos t (interior_subset ht)).1
    have hs_oo : ∀ τ < (0 : ℝ), (orb τ).2 ∈ Ioo (sMinusInf f lam) 1 := fun τ hτ ↦ by
      have h_le : sMinusInf f lam ≤ (orb (τ - 1)).2 :=
        le_of_tendsto_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
          tendsto_const_nhds ((eventually_le_atBot (τ - 1)).mono fun t ht ↦
            hstrict.monotoneOn (mem_Iic.mpr (ht.trans (by linarith)))
              (mem_Iic.mpr (by linarith)) ht)
      have h_lt1 : (orb τ).2 < 1 := by
        have h1 := hstrict hτ.le le_rfl hτ; dsimp only at h1
        rwa [phaseOrbit_zero hD hf hp₀] at h1
      exact ⟨h_le.trans_lt (hstrict (mem_Iic.mpr (by linarith)) (mem_Iic.mpr hτ.le)
        (by linarith)), h_lt1⟩
    refine ⟨hJ_Iic, fun τ hτ ↦ ?_, horb0 ▸ hε.1, Or.inr ⟨hJ_eq, hlim⟩⟩
    rw [hJ_eq, interior_Iic] at hτ; exact ⟨hm_pos τ hτ.le, hs_oo τ hτ⟩

/-- Strict monotonicity of the `S`-component along the `ε`-orbit through `(ε, 1)`. -/
lemma eps_orbit_snd_strictMonoOn {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun τ ↦ (phaseOrbit D f lam γ v (ε, 1) τ).2)
      (phaseOrbitDom D f lam γ v (ε, 1)) :=
  have hcls := eps_orbit_classification hD hf hreg hv hε
  phaseOrbit_snd_strictMono_of_m_pos hD hf (parameterRegime_iff.mp hreg).2.2.1 hv
    convex_phaseOrbitDom Subset.rfl fun τ hτ ↦ (hcls.2.1 τ hτ).1.1

private lemma epsMMap_eq_of_mem_dom {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ phaseOrbitDom D f lam γ v (ε, 1)) {s : ℝ}
    (hs : (phaseOrbit D f lam γ v (ε, 1) τ).2 = s) :
    epsMMap D f lam γ v ε s = (phaseOrbit D f lam γ v (ε, 1) τ).1 := by
  classical
  have hstrict := eps_orbit_snd_strictMonoOn hD hf hreg hv hε
  have hex : ∃ t ∈ phaseOrbitDom D f lam γ v (ε, 1),
      phaseOrbit D f lam γ v (ε, 1) t ∈ phaseRect (sMinusInf f lam) ∧
      (phaseOrbit D f lam γ v (ε, 1) t).2 = s :=
    ⟨τ, hτ, phaseOrbit_mem_phaseRect hτ, hs⟩
  rw [epsMMap_apply, orbitMMap_apply, mMap_def]; dsimp only
  simp only [hex, ↓reduceDIte]
  have hc := Classical.choose_spec hex
  rw [hstrict.injOn hc.1 hτ (hc.2.2.trans hs.symm)]

private lemma epsMMap_eq_zero_of_not_mem {D f : ℝ → ℝ} {lam γ v ε s : ℝ}
    (hnot : ¬ ∃ τ ∈ phaseOrbitDom D f lam γ v (ε, 1),
      (phaseOrbit D f lam γ v (ε, 1) τ).2 = s) :
    epsMMap D f lam γ v ε s = 0 := by
  classical
  rw [epsMMap_apply, orbitMMap_apply, mMap_def]; dsimp only
  split_ifs with h_ex
  · exfalso; obtain ⟨τ, hτ, _, hs⟩ := h_ex; exact hnot ⟨τ, hτ, hs⟩
  · rfl

private lemma eps_orbit_mem_range_iff {D f : ℝ → ℝ} {a b κ lam γ v ε s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 < epsMMap D f lam γ v ε s → ∃ τ ∈ phaseOrbitDom D f lam γ v (ε, 1),
      (phaseOrbit D f lam γ v (ε, 1) τ).2 = s ∧
      epsMMap D f lam γ v ε s = (phaseOrbit D f lam γ v (ε, 1) τ).1 ∧
      0 < (phaseOrbit D f lam γ v (ε, 1) τ).1 := by
  intro hpos
  by_contra hnot
  have hex : ¬ ∃ τ ∈ phaseOrbitDom D f lam γ v (ε, 1),
      (phaseOrbit D f lam γ v (ε, 1) τ).2 = s := by
    rintro ⟨τ, hτ, hsτ⟩
    have hm := epsMMap_eq_of_mem_dom hD hf hreg hv hε hτ hsτ
    exact hnot ⟨τ, hτ, hsτ, hm, hm ▸ hpos⟩
  linarith [epsMMap_eq_zero_of_not_mem (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
    (ε := ε) (s := s) hex]

/-- Value range $\mathfrak{M}^\varepsilon(s) \in [0, 1)$ for all $s \in \mathbb{R}$. -/
theorem epsMMap_mem_Ico {D f : ℝ → ℝ} {lam γ v ε s : ℝ} :
    epsMMap D f lam γ v ε s ∈ Ico 0 1 := by
  classical
  rw [epsMMap_apply, orbitMMap_apply, mMap_def]; dsimp only
  split_ifs with hex
  · exact (mem_phaseRect_iff.mp (Classical.choose_spec hex).2.1).1
  · exact ⟨le_rfl, zero_lt_one⟩

/-- Initial endpoint value $\mathfrak{M}^\varepsilon(1) = \varepsilon$. -/
theorem epsMMap_one {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    epsMMap D f lam γ v ε 1 = ε := by
  have hp₀ := eps_init_mem_phaseRect hf hε
  have h0 := phaseOrbit_zero (D := D) (f := f) (lam := lam) (γ := γ) (v := v) hD hf hp₀
  rw [epsMMap_eq_of_mem_dom hD hf hreg hv hε (zero_mem_phaseOrbitDom hp₀) (by rw [h0]), h0]

/-- Forward positivity interval: if $\mathfrak{M}^\varepsilon(s_1) > 0$, then
$\mathfrak{M}^\varepsilon(s) > 0$ for all $s \in [s_1, 1]$, realized by an orbit point in
`interior phaseOrbitDom` whenever $s \in (s_1, 1)$. -/
theorem epsMMap_pos_of_le {D f : ℝ → ℝ} {a b κ lam γ v ε s₁ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < epsMMap D f lam γ v ε s₁) (hs : s ∈ Icc s₁ 1) :
    0 < epsMMap D f lam γ v ε s ∧ ∃ τ ∈ phaseOrbitDom D f lam γ v (ε, 1),
      (phaseOrbit D f lam γ v (ε, 1) τ).2 = s ∧
      epsMMap D f lam γ v ε s = (phaseOrbit D f lam γ v (ε, 1) τ).1 ∧
      (s₁ < s → s < 1 → τ ∈ interior (phaseOrbitDom D f lam γ v (ε, 1))) := by
  obtain ⟨τ₁, hτ₁, hS₁, _, hpos₁⟩ := eps_orbit_mem_range_iff hD hf hreg hv hε hpos
  have hp₀ := eps_init_mem_phaseRect hf hε
  have h0_mem := zero_mem_phaseOrbitDom (D := D) (f := f) (lam := lam) (γ := γ) (v := v) hp₀
  have hτ₁_le : τ₁ ≤ 0 := (eps_orbit_classification hD hf hreg hv hε).1 hτ₁
  have hsub : Icc τ₁ 0 ⊆ phaseOrbitDom D f lam γ v (ε, 1) := by
    have h := convex_phaseOrbitDom.segment_subset hτ₁ h0_mem
    rwa [segment_eq_Icc hτ₁_le] at h
  have hc2 : ContinuousOn (fun t ↦ (phaseOrbit D f lam γ v (ε, 1) t).2) (Icc τ₁ 0) := fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((phaseOrbit_hasDerivWithinAt hD hf (hsub ht)).continuousWithinAt.mono hsub)
  obtain ⟨τ, hτ_cc, hSτ⟩ := intermediate_value_Icc hτ₁_le hc2
    ⟨hS₁ ▸ hs.1, (phaseOrbit_zero hD hf hp₀).symm ▸ hs.2⟩
  have hτ_dom : τ ∈ phaseOrbitDom D f lam γ v (ε, 1) := hsub hτ_cc
  have hcls := eps_orbit_classification hD hf hreg hv hε
  have hmτ_pos : 0 < (phaseOrbit D f lam γ v (ε, 1) τ).1 := by
    rcases eq_or_lt_of_le hτ_cc.1 with rfl | hgt
    · exact hpos₁
    · rcases eq_or_lt_of_le hτ_cc.2 with rfl | hlt
      · exact hcls.2.2.1
      · rcases hcls.2.2.2 with ⟨τ₀, _, hJ_eq, _, _⟩ | ⟨hJ_eq, _⟩
        · exact (hcls.2.1 τ (by rw [hJ_eq, interior_Icc]; exact ⟨(hJ_eq ▸ hτ₁).1.trans_lt hgt,
            hlt⟩)).1.1
        · exact (hcls.2.1 τ (by rw [hJ_eq, interior_Iic]; exact hlt)).1.1
  have hm_eq := epsMMap_eq_of_mem_dom hD hf hreg hv hε hτ_dom hSτ
  refine ⟨hm_eq ▸ hmτ_pos, τ, hτ_dom, hSτ, hm_eq, fun hs₁s hs1 ↦ ?_⟩
  have hτ_gt : τ₁ < τ := lt_of_le_of_ne hτ_cc.1 fun h ↦ hs₁s.ne (hS₁.symm.trans (h ▸ hSτ))
  have hτ_lt : τ < 0 := lt_of_le_of_ne hτ_cc.2 fun h ↦ hs1.ne <| by
    have hz := phaseOrbit_zero (D := D) (f := f) (lam := lam) (γ := γ) (v := v) hD hf hp₀
    rw [← hSτ, h]; dsimp only; rw [hz]
  rcases hcls.2.2.2 with ⟨_, _, hJ_eq, _, _⟩ | ⟨hJ_eq, _⟩
  · rw [hJ_eq, interior_Icc]; exact ⟨(hJ_eq ▸ hτ₁).1.trans_lt hτ_gt, hτ_lt⟩
  · rw [hJ_eq, interior_Iic]; exact hτ_lt

/-- Continuity of $\mathfrak{M}^\varepsilon$ on $[s_{-\infty}, 1]$. -/
theorem epsMMap_continuousOn {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (epsMMap D f lam γ v ε) (Icc (sMinusInf f lam) 1) := by
  classical
  have hcls := eps_orbit_classification hD hf hreg hv hε
  have hp₀ := eps_init_mem_phaseRect hf hε
  let J := phaseOrbitDom D f lam γ v (ε, 1)
  let orb := phaseOrbit D f lam γ v (ε, 1)
  let S : ℝ → ℝ := fun τ ↦ (orb τ).2
  have hS_strict : StrictMonoOn S J := eps_orbit_snd_strictMonoOn hD hf hreg hv hε
  have h_orb_cont : ContinuousOn orb J := fun τ hτ ↦
    (phaseOrbit_hasDerivWithinAt hD hf hτ).continuousWithinAt
  have hS_cont : ContinuousOn S J := continuous_snd.continuousOn.comp h_orb_cont (mapsTo_image _ _)
  let τInv : ℝ → ℝ := fun s ↦ if h : ∃ τ ∈ J, S τ = s then Classical.choose h else 0
  have hτInv_mem : ∀ s ∈ S '' J, τInv s ∈ J ∧ S (τInv s) = s := fun s ⟨τ, hτ, hs⟩ ↦ by
    dsimp [τInv]; split_ifs with h'
    · exact Classical.choose_spec h'
    · exfalso; exact h' ⟨τ, hτ, hs⟩
  have hM_eq : ∀ {s}, s ∈ S '' J → epsMMap D f lam γ v ε s = (orb (τInv s)).1 := fun {s} hs ↦
    epsMMap_eq_of_mem_dom hD hf hreg hv hε (hτInv_mem s hs).1 (hτInv_mem s hs).2
  rcases hcls.2.2.2 with ⟨τ₀, hτ₀_neg, hJ_eq, _, hbd⟩ | ⟨hJ_eq, hlim⟩
  · let s₀ := S τ₀
    have hs₀_mem : s₀ ∈ Ico (sMinusInf f lam) 1 := by
      rcases hbd with ⟨_, hs⟩ | ⟨hs, _⟩
      · exact ⟨hs.1.le, hs.2⟩
      · refine ⟨?_, ?_⟩
        · dsimp only [s₀, S]; rw [hs]
        · dsimp only [s₀, S]; rw [hs]; exact hf.sMinusInf_mem_Ioo_one.2
    have hSJ : S '' J = Icc s₀ 1 := by
      have h_im := intermediate_value_Icc hτ₀_neg.le
        (hS_cont.mono fun t ht ↦ by dsimp only [J]; rw [hJ_eq]; exact ht)
      rw [show S 0 = 1 by dsimp only [S, orb]; rw [phaseOrbit_zero hD hf hp₀]] at h_im
      refine Subset.antisymm ?_ (fun s hs ↦ by
        obtain ⟨τ, hτ, hτs⟩ := h_im hs
        exact ⟨τ, by dsimp only [J]; rw [hJ_eq]; exact hτ, hτs⟩)
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_cc : τ ∈ Icc τ₀ 0 := by dsimp only [J] at hτ; rw [← hJ_eq]; exact hτ
      have hτ₀_J : τ₀ ∈ J := by dsimp only [J]; rw [hJ_eq]; exact ⟨le_rfl, hτ₀_neg.le⟩
      have h0_J : (0 : ℝ) ∈ J := by dsimp only [J]; rw [hJ_eq]; exact ⟨hτ₀_neg.le, le_rfl⟩
      exact ⟨hS_strict.monotoneOn hτ₀_J hτ hτ_cc.1,
        (hS_strict.monotoneOn hτ h0_J hτ_cc.2).trans
          (by dsimp only [S, orb]; rw [phaseOrbit_zero hD hf hp₀])⟩
    have hτInv_cont : ContinuousOn τInv (Icc s₀ 1) := ODE.strictMono_inv_continuousOn
      hS_strict (fun s hs ↦ (hτInv_mem s (hSJ ▸ hs)).1) (fun s hs ↦ (hτInv_mem s (hSJ ▸ hs)).2)
      convex_phaseOrbitDom
    have hc_right : ContinuousOn (epsMMap D f lam γ v ε) (Icc s₀ 1) :=
      (continuous_fst.continuousOn.comp (h_orb_cont.comp hτInv_cont fun s hs ↦
        (hτInv_mem s (hSJ ▸ hs)).1) (mapsTo_image _ _)).congr fun _ hs ↦ hM_eq (hSJ ▸ hs)
    rcases eq_or_lt_of_le hs₀_mem.1 with hs₀_eq | hs₀_gt
    · rwa [← hs₀_eq] at hc_right
    · have hzero_left : EqOn (epsMMap D f lam γ v ε) 0 (Icc (sMinusInf f lam) s₀) := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hM_eq (hSJ ▸ ⟨le_rfl, hs₀_mem.2.le⟩)]
          have hτ₀_J : τ₀ ∈ J := by dsimp only [J]; rw [hJ_eq]; exact ⟨le_rfl, hτ₀_neg.le⟩
          have hinj : τInv s₀ = τ₀ := hS_strict.injOn
            (hτInv_mem s₀ (hSJ ▸ ⟨le_rfl, hs₀_mem.2.le⟩)).1
            hτ₀_J (hτInv_mem s₀ (hSJ ▸ ⟨le_rfl, hs₀_mem.2.le⟩)).2
          rw [hinj]
          rcases hbd with ⟨hm0, _⟩ | ⟨hs_inf, _⟩
          · exact hm0
          · exfalso; exact hs₀_gt.ne' hs_inf
        · exact epsMMap_eq_zero_of_not_mem fun ⟨τ, hτ, hSτ⟩ ↦ by
            have := hSJ ▸ mem_image_of_mem S hτ; exact hlt.not_ge (hSτ ▸ this.1)
      have hc_left : ContinuousOn (epsMMap D f lam γ v ε) (Icc (sMinusInf f lam) s₀) :=
        continuousOn_const.congr hzero_left
      rw [show Icc (sMinusInf f lam) 1 = Icc (sMinusInf f lam) s₀ ∪ Icc s₀ 1 from
        (Icc_union_Icc_eq_Icc hs₀_mem.1 hs₀_mem.2.le).symm]
      exact hc_left.union_of_isClosed hc_right isClosed_Icc isClosed_Icc
  · have hSJ : S '' J = Ioc (sMinusInf f lam) 1 := by
      refine Subset.antisymm ?_ fun s hs ↦ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        have hτ_le : τ ≤ 0 := show τ ∈ Iic 0 from hJ_eq ▸ hτ
        rcases eq_or_lt_of_le hτ_le with rfl | hlt
        · refine ⟨?_, ?_⟩
          · dsimp only [S, orb]; rw [phaseOrbit_zero hD hf hp₀]; exact hf.sMinusInf_mem_Ioo_one.2
          · dsimp only [S, orb]; rw [phaseOrbit_zero hD hf hp₀]
        · have h_oo := (hcls.2.1 τ (by rw [hJ_eq, interior_Iic]; exact hlt)).2
          exact ⟨h_oo.1, h_oo.2.le⟩
      · obtain ⟨R, hR⟩ := eventually_atBot.mp ((continuous_snd.continuousAt.tendsto.comp
          hlim).eventually (Iio_mem_nhds hs.1))
        let τ₁ := min R (-1); have hτ₁_le : τ₁ ≤ 0 := (min_le_right R (-1)).trans (by norm_num)
        have hS₁ : S τ₁ < s := hR τ₁ (min_le_left _ _)
        have hc_sub : ContinuousOn S (Icc τ₁ 0) :=
          hS_cont.mono fun t ht ↦ by dsimp only [J]; rw [hJ_eq]; exact ht.2
        obtain ⟨τ, hτ, hSτ⟩ := intermediate_value_Icc hτ₁_le hc_sub
          ⟨hS₁.le, show s ≤ S 0 by dsimp only [S, orb]; rw [phaseOrbit_zero hD hf hp₀]; exact hs.2⟩
        exact ⟨τ, by dsimp only [J]; rw [hJ_eq]; exact hτ.2, hSτ⟩
    have hτInv_cont : ContinuousOn τInv (Ioc (sMinusInf f lam) 1) := ODE.strictMono_inv_continuousOn
      hS_strict (fun s hs ↦ (hτInv_mem s (hSJ ▸ hs)).1) (fun s hs ↦ (hτInv_mem s (hSJ ▸ hs)).2)
      convex_phaseOrbitDom
    have hc_oc : ContinuousOn (epsMMap D f lam γ v ε) (Ioc (sMinusInf f lam) 1) :=
      (continuous_fst.continuousOn.comp (h_orb_cont.comp hτInv_cont fun s hs ↦
        (hτInv_mem s (hSJ ▸ hs)).1) (mapsTo_image _ _)).congr fun _ hs ↦ hM_eq (hSJ ▸ hs)
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · have hzero : epsMMap D f lam γ v ε (sMinusInf f lam) = 0 :=
        epsMMap_eq_zero_of_not_mem fun ⟨τ, hτ, hSτ⟩ ↦ by
          have := hSJ ▸ mem_image_of_mem S hτ; exact (hSτ ▸ this.1).ne' rfl
      rw [ContinuousWithinAt, hzero, Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      obtain ⟨R, hR⟩ := eventually_atBot.mp ((continuous_fst.continuousAt.tendsto.comp
        hlim).eventually (Metric.ball_mem_nhds (0 : ℝ) hδ))
      let τR := min R (-1); have hτR_lt : τR < 0 := (min_le_right R (-1)).trans_lt (by norm_num)
      have hτR_J : τR ∈ J := by dsimp only [J]; rw [hJ_eq]; exact hτR_lt.le
      have hSR_mem : S τR ∈ Ioc (sMinusInf f lam) 1 := hSJ ▸ mem_image_of_mem S hτR_J
      refine ⟨S τR - sMinusInf f lam, sub_pos.mpr hSR_mem.1, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
      · rwa [hzero, Real.dist_eq, sub_zero, abs_zero]
      · have hr_lt : r < S τR := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)] at hdist; linarith
        have hr_mem : r ∈ S '' J := hSJ ▸ ⟨hr_gt, hr.2⟩
        have hτr_lt : τInv r < τR := (hS_strict.lt_iff_lt (hτInv_mem r hr_mem).1 hτR_J).mp
          (by rwa [(hτInv_mem r hr_mem).2])
        rw [hM_eq hr_mem, Real.dist_eq]
        simpa [Real.dist_eq] using hR (τInv r) (hτr_lt.le.trans (min_le_left _ _))
    · exact (hc_oc s ⟨hs_gt, hs.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem_nhdsWithin (Icc (sMinusInf f lam) 1) (Ioi_mem_nhds hs_gt))
        fun _ hx ↦ ⟨hx.2, hx.1.2⟩)

end MMapDef

/-! ## 2. Differential Equations `(3.10a)`--`(3.10b)` and Integral Form -/

section MMapODE

private lemma hasDerivAt_tau_of_mem_interior {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} {τ s : ℝ} (hτ_int : τ ∈ interior (phaseOrbitDom D f lam γ v p₀))
    (hSτ : (phaseOrbit D f lam γ v p₀ τ).2 = s)
    (hm_pos : 0 < (phaseOrbit D f lam γ v p₀ τ).1) :
    let m := (phaseOrbit D f lam γ v p₀ τ).1
    ∃ δ > (0 : ℝ), ∃ g : ℝ → ℝ, g s = τ ∧ ContinuousAt g s ∧
      (∀ r ∈ Ioo (s - δ) (s + δ), g r ∈ phaseOrbitDom D f lam γ v p₀ ∧
        (phaseOrbit D f lam γ v p₀ (g r)).2 = r) ∧
      HasDerivAt g (((γ / v) * f s * m * D m)⁻¹) s ∧
      HasDerivAt (fun r ↦ (phaseOrbit D f lam γ v p₀ (g r)).1)
        ((v ^ 2 / γ) * (ell f lam γ s - m) / (f s * m * D m)) s := by
  intro m
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let orb := phaseOrbit D f lam γ v p₀
  let J := phaseOrbitDom D f lam γ v p₀
  let S : ℝ → ℝ := fun t ↦ (orb t).2
  have hτ_mem := interior_subset hτ_int
  have hrect := phaseOrbit_mem_phaseRect hτ_mem
  have hs_oo : s ∈ Ioc 0 1 :=
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hSτ ▸ (mem_phaseRect_iff.mp hrect).2.1),
     hSτ ▸ (mem_phaseRect_iff.mp hrect).2.2⟩
  have hxt := phaseOrbit_hasDerivAt hD hf hτ_int
  have hS_der : HasDerivAt S ((γ / v) * f s * m * D m) τ := by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt).congr_deriv ?_
    change (geField D f lam γ v (orb τ)).2 = _
    rw [← Prod.eta (orb τ), geField_apply, hSτ, fExt_of_le_one f hs_oo.2, dExt_of_pos D hm_pos]
  have hS_der_pos : 0 < (γ / v) * f s * m * D m := by
    have := geField_snd_pos hD hf hγ hv hrect hm_pos
    change (geField D f lam γ v (orb τ)).2 > 0 at this
    rwa [← Prod.eta (orb τ), geField_apply, hSτ, fExt_of_le_one f hs_oo.2, dExt_of_pos D hm_pos]
      at this
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hτ_int)
  have hm_cont : ContinuousAt (fun t ↦ (orb t).1) τ :=
    continuous_fst.continuousAt.comp hxt.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_pos_m⟩ := Metric.mem_nhds_iff.mp (hm_cont.tendsto (Ioi_mem_nhds hm_pos))
  let r := min r₀ r₁; have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  let K : Set ℝ := Icc (τ - r / 2) (τ + r / 2)
  have hK_sub : K ⊆ interior J := fun t ht ↦ hr₀_sub (Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left r₀ r₁])
  have hK_mpos : ∀ t ∈ K, 0 < (orb t).1 := fun t ht ↦ hr₁_pos_m (Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right r₀ r₁])
  have hS_strict : StrictMonoOn S K := phaseOrbit_snd_strictMono_of_m_pos hD hf hγ hv
    (convex_Icc _ _) (hK_sub.trans interior_subset) fun t ht ↦ hK_mpos t (interior_subset ht)
  have hS_cont : ContinuousOn S K := fun t ht ↦
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((phaseOrbit_hasDerivWithinAt hD hf (interior_subset (hK_sub ht))).continuousWithinAt.mono
        (hK_sub.trans interior_subset))
  let s_lo := S (τ - r / 2); let s_hi := S (τ + r / 2)
  have hs_lo : s_lo < s := hSτ ▸ hS_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)
  have hs_hi : s < s_hi := hSτ ▸ hS_strict ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith)
  classical
  let g : ℝ → ℝ := fun u ↦ if h : ∃ t ∈ K, S t = u then Classical.choose h else τ
  have hg_mem : ∀ u ∈ Icc s_lo s_hi, g u ∈ K ∧ S (g u) = u := fun u hu ↦ by
    have h_iv : ∃ t ∈ K, S t = u :=
      intermediate_value_Icc (by linarith : τ - r / 2 ≤ τ + r / 2) hS_cont hu
    change (if h : ∃ t ∈ K, S t = u then Classical.choose h else τ) ∈ K ∧
      S (if h : ∃ t ∈ K, S t = u then Classical.choose h else τ) = u
    simp only [h_iv, ↓reduceDIte]
    exact Classical.choose_spec h_iv
  have hg_τ : g s = τ := hS_strict.injOn (hg_mem s ⟨hs_lo.le, hs_hi.le⟩).1
    ⟨by linarith, by linarith⟩ ((hg_mem s ⟨hs_lo.le, hs_hi.le⟩).2.trans hSτ.symm)
  have hg_cont : ContinuousOn g (Icc s_lo s_hi) := ODE.strictMono_inv_continuousOn hS_strict
    (fun u hu ↦ (hg_mem u hu).1) (fun u hu ↦ (hg_mem u hu).2) (convex_Icc _ _)
  let δ := min (s - s_lo) (s_hi - s)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hs_lo) (sub_pos.mpr hs_hi)
  have hIoo_sub : Ioo (s - δ) (s + δ) ⊆ Icc s_lo s_hi := fun u hu ↦
    ⟨by linarith [hu.1, min_le_left (s - s_lo) (s_hi - s)],
     by linarith [hu.2, min_le_right (s - s_lo) (s_hi - s)]⟩
  have hg_der : HasDerivAt g (((γ / v) * f s * m * D m)⁻¹) s :=
    HasDerivAt.of_local_left_inverse (hg_cont.continuousAt (Icc_mem_nhds hs_lo hs_hi))
      (hg_τ ▸ hS_der) hS_der_pos.ne' (Filter.eventually_of_mem (Ioo_mem_nhds hs_lo hs_hi)
        fun u hu ↦ (hg_mem u (Ioo_subset_Icc_self hu)).2)
  have hM_der : HasDerivAt (fun t ↦ (orb t).1) (v * (ell f lam γ s - m)) τ := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt).congr_deriv ?_
    change (geField D f lam γ v (orb τ)).1 = _
    rw [← Prod.eta (orb τ), geField_apply, hSτ, ellExt_eq_ell f lam γ hs_oo.2]
  have hcomp := (hg_τ ▸ hM_der).comp s hg_der
  refine ⟨δ, hδ_pos, g, hg_τ, hg_cont.continuousAt (Icc_mem_nhds hs_lo hs_hi),
    fun u hu ↦ ⟨interior_subset (hK_sub (hg_mem u (hIoo_sub hu)).1), (hg_mem u (hIoo_sub hu)).2⟩,
    hg_der, hcomp.congr_deriv ?_⟩
  field_simp [hv.ne', hγ.ne', (hf.base.pos s hs_oo).ne', hm_pos.ne',
    (hD.pos m ⟨hm_pos, (mem_phaseRect_iff.mp hrect).1.2⟩).ne']

/-- Local ODE `(3.10a)` for a general phase-plane `orbitMMap` around an
interior point `τ ∈ interior phaseOrbitDom` when `S` is injective along the orbit. -/
theorem orbitMMap_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} {τ s : ℝ} (hτ_int : τ ∈ interior (phaseOrbitDom D f lam γ v p₀))
    (hSτ : (phaseOrbit D f lam γ v p₀ τ).2 = s)
    (hm_pos : 0 < (phaseOrbit D f lam γ v p₀ τ).1)
    (hS_inj : InjOn (fun t ↦ (phaseOrbit D f lam γ v p₀ t).2) (phaseOrbitDom D f lam γ v p₀)) :
    HasDerivAt (orbitMMap D f lam γ v p₀)
      ((v ^ 2 / γ) * (ell f lam γ s - (phaseOrbit D f lam γ v p₀ τ).1) /
        (f s * (phaseOrbit D f lam γ v p₀ τ).1 * D (phaseOrbit D f lam γ v p₀ τ).1)) s := by
  classical
  have hex_tau := hasDerivAt_tau_of_mem_interior hD hf hreg hv hτ_int hSτ hm_pos
  obtain ⟨δ, hδ, g, _, _, hg_dom, _, hcomp⟩ := hex_tau
  refine hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ)
    fun r hr ↦ ?_)
  have hr_oo : r ∈ Ioo (s - δ) (s + δ) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; exact ⟨by linarith, by linarith⟩
  have hr_spec := hg_dom r hr_oo
  have hex : ∃ t ∈ phaseOrbitDom D f lam γ v p₀,
      phaseOrbit D f lam γ v p₀ t ∈ phaseRect (sMinusInf f lam) ∧
      (phaseOrbit D f lam γ v p₀ t).2 = r :=
    ⟨g r, hr_spec.1, phaseOrbit_mem_phaseRect hr_spec.1, hr_spec.2⟩
  rw [orbitMMap_apply, mMap_def]; dsimp only
  simp only [hex, ↓reduceDIte]
  have hc := Classical.choose_spec hex
  rw [hS_inj hc.1 hr_spec.1 (hc.2.2.trans hr_spec.2.symm)]

/-- ODE `(3.10a)` for $\mathfrak{M}^\varepsilon$ at any
$s \in (s_{-\infty}, 1)$ with $\mathfrak{M}^\varepsilon(s) > 0$. -/
theorem epsMMap_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v ε s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (sMinusInf f lam) 1)
    (hm_pos : 0 < epsMMap D f lam γ v ε s) :
    HasDerivAt (epsMMap D f lam γ v ε)
      ((v ^ 2 / γ) * (ell f lam γ s - epsMMap D f lam γ v ε s) /
        (f s * epsMMap D f lam γ v ε s * D (epsMMap D f lam γ v ε s))) s := by
  obtain ⟨τ, hτ_dom, hSτ, hm_eq, hmτ_pos⟩ := eps_orbit_mem_range_iff hD hf hreg hv hε hm_pos
  have hp₀ := eps_init_mem_phaseRect hf hε
  have hcls := eps_orbit_classification hD hf hreg hv hε
  have hτ_lt0 : τ < 0 := lt_of_le_of_ne (hcls.1 hτ_dom) fun h0 ↦
    hs.2.ne <| by rw [← hSτ, h0, phaseOrbit_zero hD hf hp₀]
  have hτ_int : τ ∈ interior (phaseOrbitDom D f lam γ v (ε, 1)) := by
    rcases hcls.2.2.2 with ⟨τ₀, _, hJ_eq, _, hbd⟩ | ⟨hJ_eq, _⟩
    · rw [hJ_eq, interior_Icc]
      refine ⟨lt_of_le_of_ne (hJ_eq ▸ hτ_dom).1 fun h0 ↦ ?_, hτ_lt0⟩
      rcases hbd with ⟨hm0, _⟩ | ⟨hs_inf, _⟩
      · exact hmτ_pos.ne' (h0 ▸ hm0)
      · exact hs.1.ne' (hSτ.symm.trans (h0 ▸ hs_inf))
    · rw [hJ_eq, interior_Iic]; exact hτ_lt0
  have hder := orbitMMap_hasDerivAt hD hf hreg hv hτ_int hSτ hmτ_pos
    (eps_orbit_snd_strictMonoOn hD hf hreg hv hε).injOn
  simpa only [epsMMap_def, hm_eq] using hder

/-- ODE `(3.10b)` for $\Phi(\mathfrak{M}^\varepsilon)$ at any
$s \in (s_{-\infty}, 1)$ with $\mathfrak{M}^\varepsilon(s) > 0$. -/
theorem epsMMap_phi_hasDerivAt {D f : ℝ → ℝ} {a b κ lam γ v ε s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (sMinusInf f lam) 1)
    (hm_pos : 0 < epsMMap D f lam γ v ε s) :
    HasDerivAt (fun r ↦ phiFunc D (epsMMap D f lam γ v ε r))
      ((v ^ 2 / (γ * f s)) * (ell f lam γ s - epsMMap D f lam γ v ε s)) s := by
  have hm_oo : epsMMap D f lam γ v ε s ∈ Ioo 0 1 := ⟨hm_pos, epsMMap_mem_Ico.2⟩
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans hs.1, hs.2.le⟩
  have hcomp := (hD.hasDerivAt_phiFunc hm_oo).comp s (epsMMap_hasDerivAt hD hf hreg hv hε hs hm_pos)
  refine hcomp.congr_deriv ?_
  have hD_ne : D (epsMMap D f lam γ v ε s) ≠ 0 := (hD.pos _ hm_oo).ne'
  field_simp [(hf.base.pos s hs_oc).ne', hm_pos.ne', hD_ne, hγ.ne']

/-- Integral formulation of `(3.10b)` on `[s, 1]` whenever $\mathfrak{M}^\varepsilon > 0$ on
`(s, 1]` (including at the boundary point where $\mathfrak{M}^\varepsilon$ reaches `0`). -/
theorem epsMMap_integral_eq {D f : ℝ → ℝ} {a b κ lam γ v ε s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (sMinusInf f lam) 1)
    (hpos : ∀ r ∈ Ioo s 1, 0 < epsMMap D f lam γ v ε r) :
    phiFunc D (epsMMap D f lam γ v ε s) = phiFunc D ε +
      (v ^ 2 / γ) * ∫ ρ in s..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hsub : Icc s 1 ⊆ Icc (sMinusInf f lam) 1 := fun _ hρ ↦ ⟨hs.1.trans hρ.1, hρ.2⟩
  have hsub_oc : Icc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs.1.trans hρ.1), hρ.2⟩
  have hM_cont : ContinuousOn (epsMMap D f lam γ v ε) (Icc s 1) :=
    (epsMMap_continuousOn hD hf hreg hv hε).mono hsub
  have hΦ_cont : ContinuousOn (fun ρ ↦ phiFunc D (epsMMap D f lam γ v ε ρ)) (Icc s 1) :=
    hD.continuousOn_phiFunc.comp hM_cont fun _ _ ↦ epsMMap_mem_Ico
  have hInt : IntervalIntegrable (fun ρ ↦ (v ^ 2 / (γ * f ρ)) *
      (ell f lam γ ρ - epsMMap D f lam γ v ε ρ)) volume s 1 :=
    ((uIcc_of_le hs.2).symm ▸ ((continuousOn_const.div (continuousOn_const.mul
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))) fun ρ hρ ↦
        (mul_pos hγ (hf.base.pos ρ (hsub_oc hρ))).ne').mul
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc |>.sub hM_cont))).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hΦ_cont
    (fun ρ hρ ↦ epsMMap_phi_hasDerivAt hD hf hreg hv hε ⟨hs.1.trans_lt hρ.1, hρ.2⟩ (hpos ρ hρ))
    hInt
  have hneg : ∫ ρ in s..1, (v ^ 2 / (γ * f ρ)) * (ell f lam γ ρ - epsMMap D f lam γ v ε ρ) =
      -((v ^ 2 / γ) * ∫ ρ in s..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
  rw [epsMMap_one hD hf hreg hv hε, hneg] at hFTC; linarith

/-- Boundary derivative of $\Phi(\mathfrak{M}^\varepsilon)$ at $s = 1$ within
$(s_{-\infty}, 1]$. -/
theorem epsMMap_phi_hasDerivWithinAt {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ phiFunc D (epsMMap D f lam γ v ε r))
      (-(v ^ 2 / (γ * f 1)) * ε) (Ioc (sMinusInf f lam) 1) 1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hm_cont := epsMMap_continuousOn hD hf hreg hv hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hm_cont 1 ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩).tendsto
      (Ioi_mem_nhds ((epsMMap_one hD hf hreg hv hε).symm ▸ hε.1)))
  let s₀ := max (sMinusInf f lam) (1 - δ / 2)
  have hs₀_lt : s₀ < 1 := max_lt hf.sMinusInf_mem_Ioo_one.2 (by linarith)
  have hM_pos : ∀ r ∈ Icc s₀ 1, 0 < epsMMap D f lam γ v ε r := fun r hr ↦ hball
    ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
                             linarith [hr.1, le_max_right (sMinusInf f lam) (1 - δ / 2), hδ_pos]),
     ⟨(le_max_left _ _).trans hr.1, hr.2⟩⟩
  have heq : (fun r ↦ phiFunc D (epsMMap D f lam γ v ε r)) =ᶠ[𝓝[Ioc (sMinusInf f lam) 1] 1]
      fun r ↦ phiFunc D ε + (v ^ 2 / γ) *
        ∫ ρ in r..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ := by
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin (Ioc (sMinusInf f lam) 1)
      (Ici_mem_nhds hs₀_lt)) fun r hr ↦ epsMMap_integral_eq hD hf hreg hv hε
        ⟨hr.1.1.le, hr.1.2⟩ fun ρ hρ ↦ hM_pos ρ ⟨hr.2.trans hρ.1.le, hρ.2.le⟩
  let g : ℝ → ℝ := fun ρ ↦ (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ
  have hg_cont : ContinuousOn g (Ioc (sMinusInf f lam) 1) :=
    ((hm_cont.mono Ioc_subset_Icc_self).sub ((hf.base.continuousOn_ell lam γ).mono
      fun _ hρ ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans hρ.1, hρ.2⟩)).div
      (hf.base.continuousOn.mono fun _ hρ ↦ ⟨(hf.sMinusInf_mem_Ioo.1.trans hρ.1).le, hρ.2⟩)
      fun ρ hρ ↦ (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans hρ.1, hρ.2⟩).ne'
  have h1_mem : (1 : ℝ) ∈ Ioc (sMinusInf f lam) 1 := ⟨hf.sMinusInf_mem_Ioo_one.2, le_rfl⟩
  have hInt : IntervalIntegrable g volume 1 1 :=
    (hg_cont.mono (by simpa using hf.sMinusInf_mem_Ioo_one.2)).intervalIntegrable
  have hle : 𝓝[≤] (1 : ℝ) ≤ 𝓝[Ioc (sMinusInf f lam) 1] 1 :=
    nhdsWithin_le_iff.mpr (Ioc_mem_nhdsLE hf.sMinusInf_mem_Ioo_one.2)
  have h_left : HasDerivWithinAt (fun r ↦ ∫ ρ in r..1, g ρ) (-g 1) (Ioc (sMinusInf f lam) 1) 1 :=
    (intervalIntegral.integral_hasDerivWithinAt_left hInt
      ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc 1).filter_mono hle)
      ((hg_cont 1 h1_mem).mono_left hle)).mono Ioc_subset_Iic_self
  have h_phi_der : HasDerivWithinAt (fun r ↦ phiFunc D ε + (v ^ 2 / γ) * ∫ ρ in r..1, g ρ)
      ((v ^ 2 / γ) * (-g 1)) (Ioc (sMinusInf f lam) 1) 1 :=
    (h_left.const_mul (v ^ 2 / γ)).const_add (phiFunc D ε)
  refine (h_phi_der.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin h1_mem)).congr_deriv ?_
  simp only [g, epsMMap_one hD hf hreg hv hε, ell_one, sub_zero]
  ring

/-- Boundary derivative of $\mathfrak{M}^\varepsilon$ at $s = 1$ within
$(s_{-\infty}, 1]$. -/
theorem epsMMap_hasDerivWithinAt {D f : ℝ → ℝ} {a b κ lam γ v ε : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (epsMMap D f lam γ v ε) (-(v ^ 2 / γ) / (f 1 * D ε))
      (Ioc (sMinusInf f lam) 1) 1 := by
  have hΦ_pos : 0 < phiFunc D ε :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ ⟨hε.1.le, hε.2⟩ hε.1
  have hinv := ((epsMMap_one hD hf hreg hv hε).symm ▸
    hD.hasDerivAt_phiInv hΦ_pos).comp_hasDerivWithinAt 1
      (epsMMap_phi_hasDerivWithinAt hD hf hreg hv hε)
  have heq : ∀ r ∈ Ioc (sMinusInf f lam) 1,
      epsMMap D f lam γ v ε r = phiInv D (phiFunc D (epsMMap D f lam γ v ε r)) := fun r _ ↦
    (hD.phiInv_phiFunc epsMMap_mem_Ico).symm
  refine (hinv.congr heq (heq 1 ⟨hf.sMinusInf_mem_Ioo_one.2, le_rfl⟩)).congr_deriv ?_
  rw [epsMMap_one hD hf hreg hv hε, hD.phiInv_phiFunc ⟨hε.1.le, hε.2⟩]
  field_simp [(hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩).ne',
    (parameterRegime_iff.mp hreg).2.2.1.ne', hε.1.ne', (hD.pos ε hε).ne']

end MMapODE

/-! ## 3. Monotonicity, Strict Ordering in $\varepsilon$, and Uniform Upper Bound -/

section MMapOrder

/-- Strict ordering in $\varepsilon$: if
$0 < \varepsilon_1 < \varepsilon_2 < 1$ and $s \in [s_{-\infty}, 1]$ satisfies
$\mathfrak{M}^{\varepsilon_2}(s) > 0$, then
$\mathfrak{M}^{\varepsilon_1}(s) < \mathfrak{M}^{\varepsilon_2}(s)$. -/
theorem epsMMap_strictMono_eps {D f : ℝ → ℝ} {a b κ lam γ v ε₁ ε₂ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε₁ : ε₁ ∈ Ioo (0 : ℝ) 1) (hε₂ : ε₂ ∈ Ioo (0 : ℝ) 1) (h12 : ε₁ < ε₂)
    (hs : s ∈ Icc (sMinusInf f lam) 1) (hpos₂ : 0 < epsMMap D f lam γ v ε₂ s) :
    epsMMap D f lam γ v ε₁ s < epsMMap D f lam γ v ε₂ s := by
  by_contra hle; push Not at hle
  have hpos₁ : 0 < epsMMap D f lam γ v ε₁ s := hpos₂.trans_le hle
  have hcont₁ := (epsMMap_continuousOn hD hf hreg hv hε₁).mono (Icc_subset_Icc_left hs.1)
  have hcont₂ := (epsMMap_continuousOn hD hf hreg hv hε₂).mono (Icc_subset_Icc_left hs.1)
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc hs.2 (hcont₂.sub hcont₁)
    ⟨show epsMMap D f lam γ v ε₂ s - epsMMap D f lam γ v ε₁ s ≤ 0 by linarith,
     show (0 : ℝ) ≤ epsMMap D f lam γ v ε₂ 1 - epsMMap D f lam γ v ε₁ 1 by
        rw [epsMMap_one hD hf hreg hv hε₁, epsMMap_one hD hf hreg hv hε₂]; linarith⟩
  change epsMMap D f lam γ v ε₂ s₁ - epsMMap D f lam γ v ε₁ s₁ = 0 at hs₁_eq
  have hm_eq : epsMMap D f lam γ v ε₁ s₁ = epsMMap D f lam γ v ε₂ s₁ := by linarith
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_ne hs₁.2 fun h1 ↦ by
    rw [h1, epsMMap_one hD hf hreg hv hε₁, epsMMap_one hD hf hreg hv hε₂] at hm_eq
    exact h12.ne hm_eq
  obtain ⟨_, τ₁, hτ₁_dom, hS₁, hm₁, _⟩ :=
    epsMMap_pos_of_le hD hf hreg hv hε₁ hpos₁ hs₁
  obtain ⟨_, τ₂, hτ₂_dom, hS₂, hm₂, _⟩ :=
    epsMMap_pos_of_le hD hf hreg hv hε₂ hpos₂ hs₁
  have hp₁ := eps_init_mem_phaseRect hf hε₁
  have hp₂ := eps_init_mem_phaseRect hf hε₂
  have hτ₁_le : τ₁ ≤ 0 := (eps_orbit_classification hD hf hreg hv hε₁).1 hτ₁_dom
  have hτ₂_le : τ₂ ≤ 0 := (eps_orbit_classification hD hf hreg hv hε₂).1 hτ₂_dom
  have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_le fun h0 ↦
    hs₁_lt1.ne (by rw [← hS₁, h0, phaseOrbit_zero hD hf hp₁])
  have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_le fun h0 ↦
    hs₁_lt1.ne (by rw [← hS₂, h0, phaseOrbit_zero hD hf hp₂])
  have hpt_eq : phaseOrbit D f lam γ v (ε₁, 1) τ₁ = phaseOrbit D f lam γ v (ε₂, 1) τ₂ :=
    Prod.ext (by rw [← hm₁, ← hm₂, hm_eq]) (hS₁.trans hS₂.symm)
  let T := min (-τ₁) (-τ₂)
  have hT_pos : 0 < T := lt_min (neg_pos.mpr hτ₁_neg) (neg_pos.mpr hτ₂_neg)
  have hdom : ∀ p ∈ phaseRect (sMinusInf f lam), p ∈ Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p hp ↦
    ⟨(mem_phaseRect_iff.mp hp).1.2, hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hp).2.1⟩
  have hsol_shift : ∀ (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) {τ : ℝ},
      τ ∈ phaseOrbitDom D f lam γ v (ε, 1) → τ + T ≤ 0 →
      ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) 0 T
        (fun t ↦ phaseOrbit D f lam γ v (ε, 1) (τ + t)) := fun ε hε {τ} hτ hle0 ↦ by
    have hpε := eps_init_mem_phaseRect hf hε
    have hsub : Icc τ (τ + T) ⊆ phaseOrbitDom D f lam γ v (ε, 1) := by
      have h0 := convex_phaseOrbitDom.segment_subset hτ (zero_mem_phaseOrbitDom hpε)
      rw [segment_eq_Icc ((eps_orbit_classification hD hf hreg hv hε).1 hτ)] at h0
      exact fun t ht ↦ h0 ⟨ht.1, ht.2.trans hle0⟩
    refine ⟨hT_pos.le, fun t ht ↦ hdom _ (phaseOrbit_mem_phaseRect (hsub ⟨by linarith [ht.1],
      by linarith [ht.2]⟩)), fun t ht ↦ ?_⟩
    have hm : MapsTo (fun u : ℝ ↦ τ + u) (Icc 0 T) (phaseOrbitDom D f lam γ v (ε, 1)) :=
      fun u hu ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa only [Function.comp_def, one_smul] using
      (phaseOrbit_hasDerivWithinAt hD hf (hm ht)).scomp t
        ((hasDerivAt_id t).const_add τ).hasDerivWithinAt hm
  have huniq := ODE.eqOn_Icc_of_locallyLipschitzOn_mem
    (locallyLipschitzOn_geField hD hf.base lam γ v)
    (hsol_shift ε₁ hε₁ hτ₁_dom (by linarith [min_le_left (-τ₁) (-τ₂)]))
    (hsol_shift ε₂ hε₂ hτ₂_dom (by linarith [min_le_right (-τ₁) (-τ₂)]))
    ⟨le_rfl, hT_pos.le⟩ (by simpa using hpt_eq) ⟨hT_pos.le, le_rfl⟩
  dsimp only [T] at huniq
  rcases le_total (-τ₁) (-τ₂) with hleT | hleT
  · rw [min_eq_left hleT, add_neg_cancel, phaseOrbit_zero hD hf hp₁] at huniq
    have h_dom2 : τ₂ + -τ₁ ∈ phaseOrbitDom D f lam γ v (ε₂, 1) := by
      have h0 := convex_phaseOrbitDom.segment_subset hτ₂_dom (zero_mem_phaseOrbitDom hp₂)
      rw [segment_eq_Icc hτ₂_le] at h0; exact h0 ⟨by linarith, by linarith⟩
    have hS_inj := (eps_orbit_snd_strictMonoOn hD hf hreg hv hε₂).injOn
      h_dom2 (zero_mem_phaseOrbitDom hp₂)
      (by rw [← huniq, phaseOrbit_zero hD hf hp₂])
    rw [hS_inj, phaseOrbit_zero hD hf hp₂] at huniq
    exact h12.ne (congrArg Prod.fst huniq)
  · rw [min_eq_right hleT, add_neg_cancel, phaseOrbit_zero hD hf hp₂] at huniq
    have h_dom1 : τ₁ + -τ₂ ∈ phaseOrbitDom D f lam γ v (ε₁, 1) := by
      have h0 := convex_phaseOrbitDom.segment_subset hτ₁_dom (zero_mem_phaseOrbitDom hp₁)
      rw [segment_eq_Icc hτ₁_le] at h0; exact h0 ⟨by linarith, by linarith⟩
    have hS_inj := (eps_orbit_snd_strictMonoOn hD hf hreg hv hε₁).injOn
      h_dom1 (zero_mem_phaseOrbitDom hp₁)
      (by rw [huniq, phaseOrbit_zero hD hf hp₁])
    rw [hS_inj, phaseOrbit_zero hD hf hp₁] at huniq
    exact h12.ne (congrArg Prod.fst huniq)

/-- Weak monotonicity in $\varepsilon$: if
$0 < \varepsilon_1 \le \varepsilon_2 < 1$ and $s \in [s_{-\infty}, 1]$, then
$\mathfrak{M}^{\varepsilon_1}(s) \le \mathfrak{M}^{\varepsilon_2}(s)$. -/
theorem epsMMap_mono_eps {D f : ℝ → ℝ} {a b κ lam γ v ε₁ ε₂ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε₁ : ε₁ ∈ Ioo (0 : ℝ) 1) (hε₂ : ε₂ ∈ Ioo (0 : ℝ) 1) (h12 : ε₁ ≤ ε₂)
    (hs : s ∈ Icc (sMinusInf f lam) 1) :
    epsMMap D f lam γ v ε₁ s ≤ epsMMap D f lam γ v ε₂ s := by
  rcases eq_or_lt_of_le h12 with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le (epsMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
    (ε := ε₂) (s := s)).1 with h0 | hpos
  · by_contra hgt; push Not at hgt
    have hpos₁ : 0 < epsMMap D f lam γ v ε₁ s :=
      (epsMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
        (ε := ε₂) (s := s)).1.trans_lt hgt
    let Z : Set ℝ := {r ∈ Icc s 1 | epsMMap D f lam γ v ε₂ r = 0}
    have hc₂ : ContinuousOn (epsMMap D f lam γ v ε₂) (Icc s 1) :=
      (epsMMap_continuousOn hD hf hreg hv hε₂).mono (Icc_subset_Icc_left hs.1)
    let s₀ : ℝ := sSup Z
    have hs₀ : s₀ ∈ Z := (hc₂.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton).csSup_mem ⟨s, ⟨le_rfl, hs.2⟩, h0.symm⟩ ⟨1, fun _ hr ↦ hr.1.2⟩
    have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.1.2 fun h1 ↦ by
      have := hs₀.2; rw [h1, epsMMap_one hD hf hreg hv hε₂] at this; exact hε₂.1.ne' this
    have hpos₁_s₀ : 0 < epsMMap D f lam γ v ε₁ s₀ :=
      (epsMMap_pos_of_le hD hf hreg hv hε₁ hpos₁ hs₀.1).1
    have hc₁' : ContinuousOn (epsMMap D f lam γ v ε₁) (Icc s₀ 1) :=
      (epsMMap_continuousOn hD hf hreg hv hε₁).mono
        (fun r hr ↦ ⟨hs.1.trans (hs₀.1.1.trans hr.1), hr.2⟩)
    have hc₂' : ContinuousOn (epsMMap D f lam γ v ε₂) (Icc s₀ 1) :=
      hc₂.mono (fun r hr ↦ ⟨hs₀.1.1.trans hr.1, hr.2⟩)
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc hs₀_lt.le (hc₂'.sub hc₁')
      ⟨show epsMMap D f lam γ v ε₂ s₀ - epsMMap D f lam γ v ε₁ s₀ ≤ 0 by linarith [hs₀.2],
       show (0 : ℝ) ≤ epsMMap D f lam γ v ε₂ 1 - epsMMap D f lam γ v ε₁ 1 by
          rw [epsMMap_one hD hf hreg hv hε₁, epsMMap_one hD hf hreg hv hε₂]; linarith⟩
    change epsMMap D f lam γ v ε₂ s₁ - epsMMap D f lam γ v ε₁ s₁ = 0 at hs₁_eq
    have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne hs₁.1 fun h ↦ by
      rw [← h, hs₀.2] at hs₁_eq; linarith
    have hpos₂_s₁ : 0 < epsMMap D f lam γ v ε₂ s₁ :=
      lt_of_le_of_ne (epsMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
        (ε := ε₂) (s := s₁)).1 fun h ↦
        (le_csSup (⟨1, fun _ hr ↦ hr.1.2⟩ : BddAbove Z)
          ⟨⟨hs₀.1.1.trans hs₁.1, hs₁.2⟩, h.symm⟩).not_gt hs₀_lt_s₁
    have hlt₂ := epsMMap_strictMono_eps hD hf hreg hv hε₁ hε₂ hlt
      ⟨hs.1.trans (hs₀.1.1.trans hs₁.1), hs₁.2⟩ hpos₂_s₁
    linarith
  · exact (epsMMap_strictMono_eps hD hf hreg hv hε₁ hε₂ hlt hs hpos).le

/-- Uniform upper bound away from `m = 1`: for any `ε₀ ∈ (0, 1)`, there exists
`η ∈ (0, 1)` such that `epsMMap D f lam γ v ε s ≤ 1 - η` for all `ε ∈ (0, ε₀]` and all
`s ∈ [s_{-∞}, 1]`. -/
theorem epsMMap_exists_uniform_upper_bound {D f : ℝ → ℝ} {a b κ lam γ v ε₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₀, ∀ s ∈ Icc (sMinusInf f lam) 1,
      epsMMap D f lam γ v ε s ≤ 1 - η := by
  obtain ⟨η, hη, hbar⟩ := m_upper_barrier_of_backward hD hf hreg hv hε₀.2
  have hp₀ := eps_init_mem_phaseRect hf hε₀
  have hcls := eps_orbit_classification hD hf hreg hv hε₀
  let J := phaseOrbitDom D f lam γ v (ε₀, 1)
  let orb := phaseOrbit D f lam γ v (ε₀, 1)
  have horb_le : ∀ τ ∈ J, (orb τ).1 ≤ 1 - η := by
    have hT : ∃ T > (0 : ℝ), Icc (-T) 0 ⊆ J := by
      rcases hcls.2.2.2 with ⟨τ₀, hτ₀_neg, hJ_eq, _, _⟩ | ⟨hJ_eq, _⟩
      · exact ⟨-τ₀, neg_pos.mpr hτ₀_neg, fun t ht ↦ by
          dsimp only [J]; rw [hJ_eq]; exact ⟨by linarith [ht.1], ht.2⟩⟩
      · exact ⟨1, zero_lt_one, fun t ht ↦ by dsimp only [J]; rw [hJ_eq]; exact ht.2⟩
    obtain ⟨T, hT_pos, hT_sub⟩ := hT
    have h_bar_loc : ∀ {T₁ : ℝ}, 0 < T₁ → Icc (-T₁) 0 ⊆ J →
        ∀ t ∈ Ico 0 T₁, (orb (-t)).1 ≤ 1 - η := fun {T₁} hT₁ hsub₁ t ht ↦ by
      let y : ℝ → ℝ × ℝ := fun u ↦ orb (-u)
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Ico 0 T₁) J := fun u hu ↦
        hsub₁ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact hbar hT₁ (fun u hu ↦ phaseOrbit_mem_phaseRect (hmaps hu))
        (by dsimp [y]; rw [neg_zero, phaseOrbit_zero hD hf hp₀]) (fun u hu ↦ by
          simpa only [Function.comp_def, mul_neg, mul_one, neg_one_smul, Pi.neg_apply,
            neg_smul, one_smul] using
            (phaseOrbit_hasDerivWithinAt hD hf (hmaps hu)).scomp u
              (hasDerivAt_neg u).hasDerivWithinAt hmaps) t ht
    intro τ hτ
    rcases eq_or_lt_of_le (hcls.1 hτ) with rfl | hτ_neg
    · simpa only [neg_zero] using h_bar_loc hT_pos hT_sub 0 ⟨le_rfl, hT_pos⟩
    · have hsub₁ : Icc τ 0 ⊆ J := by
        have h0 := convex_phaseOrbitDom.segment_subset hτ (zero_mem_phaseOrbitDom hp₀)
        rwa [segment_eq_Icc hτ_neg.le] at h0
      have hc : ContinuousOn (fun u ↦ (orb u).1) (Icc τ 0) := fun u hu ↦
        continuous_fst.continuousAt.comp_continuousWithinAt
          ((phaseOrbit_hasDerivWithinAt hD hf (hsub₁ hu)).continuousWithinAt.mono hsub₁)
      have h_le : ∀ u ∈ Ioo τ 0, (orb u).1 ≤ 1 - η := fun u hu ↦ by
        simpa using h_bar_loc (neg_pos.mpr hτ_neg) (by simpa only [neg_neg] using hsub₁)
          (-u) ⟨neg_nonneg.mpr hu.2.le, by linarith [hu.1]⟩
      exact le_of_tendsto ((hc τ ⟨le_rfl, hτ_neg.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hτ_neg)
          Ioo_subset_Icc_self)))
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hτ_neg) h_le)
  refine ⟨η, hη, fun ε hε s hs ↦ ?_⟩
  exact (epsMMap_mono_eps hD hf hreg hv ⟨hε.1, hε.2.trans_lt hε₀.2⟩ hε₀ hε.2 hs).trans <| by
    rcases eq_or_lt_of_le (epsMMap_mem_Ico (D := D) (f := f) (lam := lam) (γ := γ) (v := v)
      (ε := ε₀) (s := s)).1 with h0 | hpos
    · rw [← h0]; exact (sub_pos.mpr hη.2).le
    · obtain ⟨τ, hτ_dom, _, hm_eq, _⟩ := eps_orbit_mem_range_iff hD hf hreg hv hε₀ hpos
      rw [hm_eq]; exact horb_le τ hτ_dom

end MMapOrder

end Papers.arxiv_2202_07748
