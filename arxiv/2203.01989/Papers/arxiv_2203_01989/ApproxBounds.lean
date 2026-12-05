module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.KernelBounds

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Universal `L^p(T2)` Approximation Error Bounds and Rectangle `MemLp` Infrastructure

This module establishes the `L^p(T2)` approximation error bound `lpNorm2D_evenApproxErr_le` for
the double even-type delayed arithmetic means (`evenApproxErr f m (2 * a) n (2 * b)`), together
with reusable 2D rectangle `MemLp`, `Fin 6 × Fin 6` triangle inequality, and segment ratio
helpers shared with the shifted-difference estimates.

## Main declarations

* `evenApproxConst`, `evenApproxConst_def`, `evenApproxConst_pos`: universal positive constant
  `(1152 / π ^ 2) * evenSegConst ^ 2` independent of `a, b, m, n, f`.
* `memLp_rect`: `MemLp` criterion for 2D interval integrals over rectangles
  `Ioc a₁ b₁ ×ˢ Ioc a₂ b₂`.
* `lpNorm2D_sum_fin6_sq`: `L^p` triangle inequality over `Fin 6 × Fin 6`.
* `segArg_mem_Ioc`, `segArg_ge_h_of_ne_five`, `ratio_segArg_le_segRatioArg`,
  `ratio_h_le_segRatioArg`: segment argument and modulus-ratio monotonicity helpers.
* `lpNorm2D_evenApproxErr_le`: `‖D_{m, 2am; n, 2bn}(f)‖_p ≤ C A(f; ω₁, ω₂) (ω₁(π/m) + ω₂(π/n))`.

## Source correspondence

Corresponds to the unweighted error step `‖D_{m, n}‖_p = O(ω(h₁) + ω(h₂))` (Section 4,
lines 1843–1847) and its even-type generalization (Section 5, lines 1938–1955) of
`arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Universal Constant and Reusable Segment Helpers -/

/-- Universal positive constant `C = (1152 / π^2) * evenSegConst^2` in the `L^p` error bound
for double even-type delayed arithmetic means, independent of `a, b, m, n, f`. -/
def evenApproxConst : ℝ := (1152 / Real.pi ^ 2) * evenSegConst ^ 2

theorem evenApproxConst_def :
    evenApproxConst = (1152 / Real.pi ^ 2) * evenSegConst ^ 2 := by
  unfold evenApproxConst; rfl

theorem evenApproxConst_pos : 0 < evenApproxConst := by
  have hC := evenSegConst_pos
  have hpi := Real.pi_pos
  rw [evenApproxConst_def]
  positivity

theorem segArg_mem_Ioc {m : ℕ} (hm : 0 < m) (i : Fin 6) {t : ℝ}
    (ht : t ∈ Ioo (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    segArg (Real.pi / m) i t ∈ Ioc 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0] at ht
    simp only [segArg_0]; exact ⟨hh_pos.trans ht.1, by linarith [ht.2]⟩
  · simp only [segArg_1]; exact ⟨hh_pos, by linarith⟩
  · simp only [fullSegA_2, fullSegB_2] at ht
    simp only [segArg_2]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [fullSegA_3, fullSegB_3] at ht
    simp only [segArg_3]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [fullSegA_4, fullSegB_4] at ht
    simp only [segArg_4]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [fullSegA_5, fullSegB_5] at ht
    simp only [segArg_5]; exact ⟨ht.1, by linarith [ht.2]⟩

theorem segArg_ge_h_of_ne_five {m : ℕ} (hm : 0 < m) {i : Fin 6} (hi : i ≠ 5) {t : ℝ}
    (ht : t ∈ Ioo (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    Real.pi / m ≤ segArg (Real.pi / m) i t := by
  set h := Real.pi / m
  obtain ⟨hh_pos, _⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0] at ht; simp only [segArg_0]; exact ht.1.le
  · simp only [segArg_1]; exact le_rfl
  · simp only [fullSegA_2] at ht; simp only [segArg_2]; linarith [ht.1]
  · simp only [fullSegA_3] at ht; simp only [segArg_3]; linarith [ht.1]
  · simp only [fullSegA_4] at ht; simp only [segArg_4]; linarith [ht.1]
  · exact absurd rfl hi

theorem ratio_segArg_le_segRatioArg {m : ℕ} (hm : 0 < m) {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi))) (i : Fin 6) {t : ℝ}
    (ht : t ∈ Ioo (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    ω (segArg (Real.pi / m) i t) / v (segArg (Real.pi / m) i t) ≤
      segRatioArg ω v (Real.pi / m) i t := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [segArg_0, segRatioArg_0]; exact le_rfl
  · simp only [segArg_1, segRatioArg_1]; exact le_rfl
  · simp only [segArg_2, segRatioArg_2]; exact le_rfl
  · simp only [segArg_3, segRatioArg_3]; exact le_rfl
  · simp only [segArg_4, segRatioArg_4]; exact le_rfl
  · simp only [fullSegA_5, fullSegB_5] at ht
    simp only [segArg_5, segRatioArg_5]
    exact hmono ⟨ht.1, by linarith [ht.2]⟩ ⟨hh_pos, by linarith⟩ ht.2.le

theorem ratio_h_le_segRatioArg {m : ℕ} (hm : 0 < m) {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi))) (i : Fin 6) {t : ℝ}
    (ht : t ∈ Ioo (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    ω (Real.pi / m) / v (Real.pi / m) ≤ segRatioArg ω v (Real.pi / m) i t := by
  have hpi := Real.pi_pos
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  by_cases hi5 : i = 5
  · subst hi5; simp only [segRatioArg_5]; exact le_rfl
  · have hmem := segArg_mem_Ioc hm i ht
    have hge := segArg_ge_h_of_ne_five hm hi5 ht
    exact (hmono ⟨hh_pos, by linarith⟩ hmem hge).trans
      (ratio_segArg_le_segRatioArg hm hmono i ht)

/-! ### 2. `Fin 6 × Fin 6` Triangle Inequality and 2D Rectangle `MemLp` -/

private lemma lpNorm2D_sum_fin6 {u : Fin 6 → T2 → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hu : ∀ i : Fin 6, MemLp (u i) p haarT2) :
    lpNorm2D (fun z ↦ ∑ i : Fin 6, u i z) p ≤ ∑ i : Fin 6, lpNorm2D (u i) p := by
  simp_rw [Fin.sum_univ_six]
  have h01 := lpNorm2D_add_le hp (hu 0) (hu 1)
  have h012 := lpNorm2D_add_le hp ((hu 0).add (hu 1)) (hu 2)
  have h0123 := lpNorm2D_add_le hp (((hu 0).add (hu 1)).add (hu 2)) (hu 3)
  have h01234 := lpNorm2D_add_le hp ((((hu 0).add (hu 1)).add (hu 2)).add (hu 3)) (hu 4)
  have h012345 := lpNorm2D_add_le hp
    (((((hu 0).add (hu 1)).add (hu 2)).add (hu 3)).add (hu 4)) (hu 5)
  have heq : (fun z ↦ u 0 z + u 1 z + u 2 z + u 3 z + u 4 z + u 5 z) =
      (((((u 0 + u 1) + u 2) + u 3) + u 4) + u 5) := by
    ext z; simp only [Pi.add_apply]
  rw [heq]
  linarith

theorem lpNorm2D_sum_fin6_sq {g : Fin 6 → Fin 6 → T2 → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : ∀ i j : Fin 6, MemLp (g i j) p haarT2) :
    lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, g i j z) p ≤
      ∑ i : Fin 6, ∑ j : Fin 6, lpNorm2D (g i j) p := by
  have hrow (i : Fin 6) : MemLp (fun z ↦ ∑ j : Fin 6, g i j z) p haarT2 := by
    simp_rw [Fin.sum_univ_six]
    exact (((((hg i 0).add (hg i 1)).add (hg i 2)).add (hg i 3)).add (hg i 4)).add (hg i 5)
  have hcol := lpNorm2D_sum_fin6 hp hrow
  exact hcol.trans (Finset.sum_le_sum fun i _ ↦ lpNorm2D_sum_fin6 hp (hg i))

/-- Direct `MemLp` criterion for 2D interval integrals dominated in `L^p(T2)` by an
integrable function on `Ioc a₁ b₁ ×ˢ Ioc a₂ b₂`. -/
theorem memLp_rect {g : T2 → ℝ → ℝ → ℝ} {hdom : ℝ → ℝ → ℝ} {p : ℝ≥0∞}
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod volume))
    (hg_memLp : ∀ t₁ t₂ : ℝ, MemLp (fun z ↦ g z t₁ t₂) p haarT2)
    (hbound : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo a₁ b₁ → t₂ ∈ Ioo a₂ b₂ →
      lpNorm2D (fun z ↦ g z t₁ t₂) p ≤ hdom t₁ t₂)
    (hdom_int : IntegrableOn (fun q : ℝ × ℝ ↦ hdom q.1 q.2) (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)) :
    MemLp (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) p haarT2 := by
  let ν₁ := volume.restrict (Ioc a₁ b₁)
  let ν₂ := volume.restrict (Ioc a₂ b₂)
  let ν := ν₁.prod ν₂
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) = ν := by
    rw [hvol2, ← Measure.prod_restrict]
  have hg_meas' : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod ν) :=
    hg_meas.mono_measure
      (Measure.prod_mono le_rfl (by rw [← hprod_eq]; exact Measure.restrict_le_self))
  have hLHS_meas :
      AEStronglyMeasurable (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) haarT2 := by
    have hassoc : AEStronglyMeasurable (fun r : (T2 × ℝ) × ℝ ↦ g r.1.1 r.1.2 r.2)
        ((haarT2.prod ν₁).prod ν₂) :=
      hg_meas'.comp_measurePreserving (measurePreserving_prodAssoc haarT2 ν₁ ν₂)
    have hinner : AEStronglyMeasurable (fun q : T2 × ℝ ↦ ∫ t₂, g q.1 q.2 t₂ ∂ν₂)
        (haarT2.prod ν₁) :=
      hassoc.integral_prod_right'
    have heq : (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) =
        fun z ↦ ∫ t₁, (∫ t₂, g z t₁ t₂ ∂ν₂) ∂ν₁ := by
      ext z
      rw [intervalIntegral.integral_of_le ha₁]
      simp_rw [intervalIntegral.integral_of_le ha₂]
      rfl
    rw [heq]
    exact hinner.integral_prod_right'
  have hnorm_meas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) ν := by
    have hswap : AEStronglyMeasurable (fun r : (ℝ × ℝ) × T2 ↦ g r.2 r.1.1 r.1.2)
        (ν.prod haarT2) :=
      hg_meas'.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := haarT2))
    obtain ⟨ψ, hψ_meas, hψ_ae⟩ :=
      AEStronglyMeasurable.eLpNorm_prod_right (μ := ν) (ν := haarT2) hswap (p := p)
    refine hψ_meas.measurable.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hψ_ae] with q hq
    rw [lpNorm2D_def, hq]
  have hae_ioo : ∀ᵐ q ∂ν, q.1 ∈ Ioo a₁ b₁ ∧ q.2 ∈ Ioo a₂ b₂ := by
    have h1 : ∀ᵐ t ∂ν₁, t ∈ Ioo a₁ b₁ := by
      dsimp only [ν₁]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun _ ht ↦ ht
    have h2 : ∀ᵐ t ∂ν₂, t ∈ Ioo a₂ b₂ := by
      dsimp only [ν₂]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun _ ht ↦ ht
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))).mpr ?_
    filter_upwards [h1] with t₁ ht₁; filter_upwards [h2] with t₂ ht₂; exact ⟨ht₁, ht₂⟩
  have hnorm_int_prod :
      Integrable (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) ν := by
    have hdom_prod : Integrable (fun q : ℝ × ℝ ↦ hdom q.1 q.2) ν := by
      rw [IntegrableOn, hprod_eq] at hdom_int; exact hdom_int
    refine hdom_prod.mono' hnorm_meas ?_
    filter_upwards [hae_ioo] with q ⟨hq1, hq2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)]
    exact hbound q.1 q.2 hq1 hq2
  have hnorm_intOn : IntegrableOn (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p)
      (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) := by
    rw [IntegrableOn, hprod_eq]; exact hnorm_int_prod
  have hR_fin : ∫⁻ q, ENNReal.ofReal (lpNorm2D (fun z ↦ g z q.1 q.2) p) ∂ν < ⊤ := by
    have h2 := hnorm_int_prod.2
    rw [HasFiniteIntegral] at h2
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)] using h2
  have hae_int := ae_intervalIntegrable_T2 hp hg_meas'
    (Eventually.of_forall fun q ↦ hg_memLp q.1 q.2) hnorm_intOn
  have hae_eq : (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) =ᵐ[haarT2]
      fun z ↦ ∫ q : ℝ × ℝ, g z q.1 q.2 ∂ν := by
    filter_upwards [hae_int] with z hz
    rw [IntegrableOn, hprod_eq] at hz
    rw [intervalIntegral.integral_of_le ha₁]
    simp_rw [intervalIntegral.integral_of_le ha₂]
    exact (integral_prod (fun q : ℝ × ℝ ↦ g z q.1 q.2) hz).symm
  have heLp_lt : eLpNorm (fun z ↦ ∫ q : ℝ × ℝ, g z q.1 q.2 ∂ν) p haarT2 < ⊤ := by
    have hflat_meas : AEStronglyMeasurable (fun z ↦ ∫ q : ℝ × ℝ, g z q.1 q.2 ∂ν) haarT2 :=
      hLHS_meas.congr hae_eq
    have hL1_le : ∀ q : ℝ × ℝ,
        ∫⁻ z, ‖g z q.1 q.2‖ₑ ∂haarT2 ≤ ENNReal.ofReal (lpNorm2D (fun z ↦ g z q.1 q.2) p) := by
      intro q
      have hq := hg_memLp q.1 q.2
      have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := fun z ↦ g z q.1 q.2) (μ := haarT2) hp
      rw [eLpNorm_one_eq_lintegral_eNorm hq.aestronglyMeasurable] at h1
      rw [lpNorm2D_def, ENNReal.ofReal_toReal hq.eLpNorm_ne_top]
      exact h1
    by_cases hp_top : p = ⊤
    · subst hp_top
      rw [eLpNorm_exponent_top hflat_meas]
      refine lt_of_le_of_lt ?_ hR_fin
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hjoint : Integrable (fun r : T2 × ℝ × ℝ ↦ g r.1 r.2.1 r.2.2) (haarT2.prod ν) := by
        refine ⟨hg_meas', ?_⟩
        rw [HasFiniteIntegral, lintegral_prod _ hg_meas'.eNorm,
          lintegral_lintegral_swap hg_meas'.eNorm]
        exact lt_of_le_of_lt (lintegral_mono fun q ↦ hL1_le q) hR_fin
      have hswap : AEStronglyMeasurable (fun r : (ℝ × ℝ) × T2 ↦ g r.2 r.1.1 r.1.2)
          (ν.prod haarT2) :=
        hg_meas'.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := haarT2))
      obtain ⟨φ, hφ_meas, hφ_ae⟩ := hswap.eLpNorm_prod_right (p := ⊤)
      let gm : T2 × ℝ × ℝ → ℝ≥0∞ := hg_meas'.eNorm.mk _
      have hgm_meas : Measurable gm := hg_meas'.eNorm.measurable_mk
      have hgm_ae : (fun r : T2 × ℝ × ℝ ↦ ‖g r.1 r.2.1 r.2.2‖ₑ) =ᵐ[haarT2.prod ν] gm :=
        hg_meas'.eNorm.ae_eq_mk
      have hgm_swap : (fun r : (ℝ × ℝ) × T2 ↦ gm (r.2, r.1)) =ᵐ[ν.prod haarT2]
          fun r : (ℝ × ℝ) × T2 ↦ ‖g r.2 r.1.1 r.1.2‖ₑ :=
        (Measure.measurePreserving_swap (μ := ν) (ν := haarT2)).quasiMeasurePreserving.ae
          hgm_ae.symm
      have hae_swap : ∀ᵐ r ∂ν.prod haarT2, gm (r.2, r.1) ≤ φ r.1 := by
        refine (Measure.ae_prod_iff_ae_ae
          (measurableSet_le (hgm_meas.comp measurable_swap)
            (hφ_meas.measurable.comp measurable_fst))).mpr ?_
        filter_upwards [hφ_ae, Measure.ae_ae_of_ae_prod hgm_swap] with q hφq hgmq
        have hq := hg_memLp q.1 q.2
        filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ g z q.1 q.2) (μ := haarT2), hgmq]
          with z hzq hgmz
        simp only [Function.comp_apply, Prod.swap_prod_mk]
        rw [hgmz, ← hφq, eLpNorm_exponent_top hq.aestronglyMeasurable]
        exact hzq
      have hae_prod : ∀ᵐ r ∂haarT2.prod ν, gm r ≤ φ r.2 :=
        (Measure.measurePreserving_swap (μ := haarT2) (ν := ν)).quasiMeasurePreserving.ae hae_swap
      filter_upwards [hjoint.prod_right_ae,
        (Measure.ae_prod_iff_ae_ae
          (measurableSet_le hgm_meas (hφ_meas.measurable.comp measurable_snd))).mp hae_prod,
        Measure.ae_ae_of_ae_prod hgm_ae] with z _ hle_z hgm_z
      calc
        ‖∫ q, g z q.1 q.2 ∂ν‖ₑ ≤ ∫⁻ q, ‖g z q.1 q.2‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ q, φ q ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle_z, hgm_z] with q hq1 hq2
          rw [hq2]; exact hq1
        _ = ∫⁻ q, ENNReal.ofReal (lpNorm2D (fun z' ↦ g z' q.1 q.2) ⊤) ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hφ_ae] with q hφq
          rw [← hφq, lpNorm2D_def, ENNReal.ofReal_toReal (hg_memLp q.1 q.2).eLpNorm_ne_top]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hr1 : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp
      have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hflat_meas]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      have hstep1 : ∫⁻ z, ‖∫ q, g z q.1 q.2 ∂ν‖ₑ ^ p.toReal ∂haarT2 ≤
          ∫⁻ z, (∫⁻ q, ‖g z q.1 q.2‖ₑ ∂ν) ^ p.toReal ∂haarT2 :=
        lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hr0.le
      have hstep2 : (∫⁻ z, (∫⁻ q, ‖g z q.1 q.2‖ₑ ∂ν) ^ p.toReal ∂haarT2) ^ (1 / p.toReal) ≤
          ∫⁻ q, ENNReal.ofReal (lpNorm2D (fun z ↦ g z q.1 q.2) p) ∂ν := by
        refine (TauCeti.lintegral_Lp_lintegral_le hg_meas'.eNorm hr1).trans_eq ?_
        refine lintegral_congr fun q ↦ ?_
        have hq := hg_memLp q.1 q.2
        rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hq.aestronglyMeasurable,
          lpNorm2D_def, ENNReal.ofReal_toReal hq.eLpNorm_ne_top]
      have hstep3 := ENNReal.rpow_le_rpow hstep2 hr0.le
      rw [one_div, ENNReal.rpow_inv_rpow hr0.ne'] at hstep3
      exact lt_of_le_of_lt (hstep1.trans hstep3) (ENNReal.rpow_lt_top_of_nonneg hr0.le hR_fin.ne)
  rw [MeasureTheory.MemLp, eLpNorm_congr_ae hae_eq]
  exact heLp_lt

/-! ### 3. Unweighted `L^p(T2)` Approximation Error Bound -/

private lemma segComb2D_phiDiff_aemeas {f : T2 → ℝ} (hf : AEStronglyMeasurable f haarT2)
    (h₁ h₂ : ℝ) (i j : Fin 6) :
    AEStronglyMeasurable
      (fun q : T2 × ℝ × ℝ ↦ segComb2D h₁ h₂ (phiDiff f) i j q.1 q.2.1 q.2.2)
      (haarT2.prod volume) :=
  segComb2D_aemeas (aemeas_phiDiff hf) h₁ h₂ i j

private lemma segComb2D_phiDiff_memLp {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2)
    (h₁ h₂ : ℝ) (i j : Fin 6) (t₁ t₂ : ℝ) :
    MemLp (fun z ↦ segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂) p haarT2 :=
  segComb2D_memLp (fun s₁ s₂ ↦ memLp_phiDiff hf s₁ s₂) h₁ h₂ i j t₁ t₂

/-- `L^p(T2)` approximation error bound for double even-type delayed arithmetic means:
`‖D_{m, 2am; n, 2bn}(f)‖_p ≤ C A(f; ω₁, ω₂) (ω₁(π/m) + ω₂(π/n))` with `C = evenApproxConst`
independent of `a, b, m, n, f`. -/
theorem lpNorm2D_evenApproxErr_le {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b) :
    lpNorm2D (evenApproxErr f m (2 * a) n (2 * b)) p ≤
      evenApproxConst * holderModulusSeminorm f p ω₁ ω₂ *
        (ω₁ (Real.pi / m) + ω₂ (Real.pi / n)) := by
  have hpi := Real.pi_pos
  have hfLp := (memGeneralizedHolder_def _ _ _ _).mp hf |>.1
  have hfInt : Integrable f haarT2 := hfLp.integrable hp
  set h₁ := Real.pi / m
  set h₂ := Real.pi / n
  set A := holderModulusSeminorm f p ω₁ ω₂
  have hA : 0 ≤ A := holderModulusSeminorm_nonneg f p ω₁ ω₂
  obtain ⟨hh₁_pos, hh₁_le⟩ := seg_step_facts hm
  obtain ⟨hh₂_pos, hh₂_le⟩ := seg_step_facts hn
  have h2a : 0 < 2 * a := by omega
  have h2b : 0 < 2 * b := by omega
  let piece (i j : Fin 6) (z : T2) : ℝ :=
    ∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
      ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
        segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂ *
          measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂
  have h_ae_eq : evenApproxErr f m (2 * a) n (2 * b) =ᵐ[haarT2]
      fun z ↦ (4 / ((m : ℝ) * n * Real.pi ^ 2)) * ∑ i : Fin 6, ∑ j : Fin 6, piece i j z := by
    filter_upwards [ae_integrable_phiDiff_box hfInt] with z hz
    rw [evenApproxErr_eq_integral hfInt hm hn h2a h2b z]
    simp_rw [evenDelayedKernel_eq_K1D m a n b]
    rw [double_kernel_integral_eq hm ha hn hb hz]
    simp_rw [← segComb2D_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have ha₁b₁ : fullSegA h₁ i ≤ fullSegB h₁ i := fullSegA_le_fullSegB hm i
    have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
    dsimp only [h₁, h₂, piece]
    rw [intervalIntegral.integral_of_le ha₁b₁, intervalIntegral.integral_of_le ha₁b₁]
    refine integral_congr_ae ?_
    filter_upwards [fullSegW_ae_eq_measSegW hm ha i] with t₁ ht₁
    rw [intervalIntegral.integral_of_le ha₂b₂, intervalIntegral.integral_of_le ha₂b₂]
    refine integral_congr_ae ?_
    filter_upwards [fullSegW_ae_eq_measSegW hn hb j] with t₂ ht₂
    rw [ht₁, ht₂]
  have h_ptwise (i j : Fin 6) {t₁ t₂ : ℝ}
      (ht₁ : t₁ ∈ Ioo (fullSegA h₁ i) (fullSegB h₁ i))
      (ht₂ : t₂ ∈ Ioo (fullSegA h₂ j) (fullSegB h₂ j)) :
      lpNorm2D (fun z ↦ segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂) p ≤
        4 * A * (ω₁ (segArg h₁ i t₁) + ω₂ (segArg h₂ j t₂)) := by
    have hs₁ := segArg_mem_Ioc hm i ht₁
    have hs₂ := segArg_mem_Ioc hn j ht₂
    have hω₁_nn : 0 ≤ ω₁ (segArg h₁ i t₁) := ω₁.nonneg hs₁.1.le
    have hω₂_nn : 0 ≤ ω₂ (segArg h₂ j t₂) := ω₂.nonneg hs₂.1.le
    by_cases hi1 : i = 1
    · subst hi1
      by_cases hj1 : j = 1
      · subst hj1
        have heq : (fun z ↦ segComb2D h₁ h₂ (phiDiff f) 1 1 z t₁ t₂) =
            (fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) -
            (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z (t₁ + h₁) (t₂ + h₂)) := by
          ext z; simp only [segComb2D_def, fullSegOp_1, Pi.sub_apply]; ring
        have h1 := lpNorm2D_phiDiff_sub_fst_le hp hf t₁ t₂ h₁
        have h2 := lpNorm2D_phiDiff_sub_fst_le hp hf t₁ (t₂ + h₂) h₁
        rw [abs_of_pos hh₁_pos] at h1 h2
        dsimp only [A, h₁] at h1 h2
        rw [heq]
        calc
          lpNorm2D ((fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) -
              (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z (t₁ + h₁) (t₂ + h₂))) p ≤
              lpNorm2D (fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) p +
                lpNorm2D (fun z ↦ phiDiff f z t₁ (t₂ + h₂) -
                  phiDiff f z (t₁ + h₁) (t₂ + h₂)) p := by
            have hd1 : MemLp (fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) p haarT2 :=
              (memLp_phiDiff hfLp t₁ t₂).sub (memLp_phiDiff hfLp (t₁ + h₁) t₂)
            have hd2 : MemLp (fun z ↦ phiDiff f z t₁ (t₂ + h₂) -
                phiDiff f z (t₁ + h₁) (t₂ + h₂)) p haarT2 :=
              (memLp_phiDiff hfLp t₁ (t₂ + h₂)).sub (memLp_phiDiff hfLp (t₁ + h₁) (t₂ + h₂))
            exact lpNorm2D_sub_le hp hd1 hd2
          _ ≤ A * ω₁ h₁ + A * ω₁ h₁ := by
            have h1' : lpNorm2D (fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) p ≤
                A * ω₁ h₁ := by
              have hneg : (fun z ↦ phiDiff f z t₁ t₂ - phiDiff f z (t₁ + h₁) t₂) =
                  -(fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂) := by
                ext z; simp only [Pi.neg_apply]; ring
              rw [hneg, lpNorm2D_neg]; exact h1
            have h2' : lpNorm2D (fun z ↦ phiDiff f z t₁ (t₂ + h₂) -
                phiDiff f z (t₁ + h₁) (t₂ + h₂)) p ≤ A * ω₁ h₁ := by
              have hneg : (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z (t₁ + h₁) (t₂ + h₂)) =
                  -(fun z ↦ phiDiff f z (t₁ + h₁) (t₂ + h₂) - phiDiff f z t₁ (t₂ + h₂)) := by
                ext z; simp only [Pi.neg_apply]; ring
              rw [hneg, lpNorm2D_neg]; exact h2
            exact add_le_add h1' h2'
          _ ≤ 4 * A * (ω₁ (segArg h₁ 1 t₁) + ω₂ (segArg h₂ 1 t₂)) := by
            simp only [segArg_1]
            have hA_nn : 0 ≤ A := holderModulusSeminorm_nonneg f p ω₁ ω₂
            have hω₁h : 0 ≤ ω₁ h₁ := ω₁.nonneg hh₁_pos.le
            have hω₂h : 0 ≤ ω₂ h₂ := ω₂.nonneg hh₂_pos.le
            nlinarith
      · have heq : (fun z ↦ segComb2D h₁ h₂ (phiDiff f) 1 j z t₁ t₂) =
            fun z ↦ phiDiff f z t₁ (segArg h₂ j t₂) -
              phiDiff f z (t₁ + h₁) (segArg h₂ j t₂) := by
          rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hj1 | (ext z; simp [segComb2D_def])
        have h1 := lpNorm2D_phiDiff_sub_fst_le hp hf t₁ (segArg h₂ j t₂) h₁
        rw [abs_of_pos hh₁_pos] at h1
        dsimp only [A, h₁] at h1
        have hneg : (fun z ↦ phiDiff f z t₁ (segArg h₂ j t₂) -
            phiDiff f z (t₁ + h₁) (segArg h₂ j t₂)) =
            -(fun z ↦ phiDiff f z (t₁ + h₁) (segArg h₂ j t₂) -
              phiDiff f z t₁ (segArg h₂ j t₂)) := by
          ext z; simp only [Pi.neg_apply]; ring
        rw [heq, hneg, lpNorm2D_neg]
        simp only [segArg_1]
        have hω₁h : 0 ≤ ω₁ h₁ := ω₁.nonneg hh₁_pos.le
        nlinarith
    · by_cases hj1 : j = 1
      · subst hj1
        have heq : (fun z ↦ segComb2D h₁ h₂ (phiDiff f) i 1 z t₁ t₂) =
            fun z ↦ phiDiff f z (segArg h₁ i t₁) t₂ -
              phiDiff f z (segArg h₁ i t₁) (t₂ + h₂) := by
          rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hi1 | (ext z; simp [segComb2D_def])
        have h1 := lpNorm2D_phiDiff_sub_snd_le hp hf (segArg h₁ i t₁) t₂ h₂
        rw [abs_of_pos hh₂_pos] at h1
        dsimp only [A, h₂] at h1
        have hneg : (fun z ↦ phiDiff f z (segArg h₁ i t₁) t₂ -
            phiDiff f z (segArg h₁ i t₁) (t₂ + h₂)) =
            -(fun z ↦ phiDiff f z (segArg h₁ i t₁) (t₂ + h₂) -
              phiDiff f z (segArg h₁ i t₁) t₂) := by
          ext z; simp only [Pi.neg_apply]; ring
        rw [heq, hneg, lpNorm2D_neg]
        simp only [segArg_1]
        have hω₂h : 0 ≤ ω₂ h₂ := ω₂.nonneg hh₂_pos.le
        nlinarith
      · have heq : (fun z ↦ segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂) =
            fun z ↦ phiDiff f z (segArg h₁ i t₁) (segArg h₂ j t₂) := by
          rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hi1 | exact absurd rfl hj1 | (ext z; simp [segComb2D_def])
        rw [heq]
        have h1 := le2_i hp hf (segArg h₁ i t₁) (segArg h₂ j t₂)
        rw [abs_of_pos hs₁.1, abs_of_pos hs₂.1] at h1
        dsimp only [A]
        nlinarith
  have hC_pos := evenSegConst_pos
  have h_piece_bound_mem (i j : Fin 6) :
      MemLp (piece i j) p haarT2 ∧
      lpNorm2D (piece i j) p ≤
        8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂) := by
    have ha₁b₁ : fullSegA h₁ i ≤ fullSegB h₁ i := fullSegA_le_fullSegB hm i
    have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
    let g : T2 → ℝ → ℝ → ℝ := fun z t₁ t₂ ↦
      segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂ *
        measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂
    let hdom : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) * segMeasBound n b j t₂ +
      segMeasBound m a i t₁ * (4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂)
    have hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
        (haarT2.prod volume) := by
      have h1 := segComb2D_phiDiff_aemeas hfLp.aestronglyMeasurable h₁ h₂ i j
      have h2 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ measSegW (a := a) hm i q.2.1)
          (haarT2.prod volume) :=
        ((measurable_measSegW (a := a) hm i).comp
          (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ measSegW (a := b) hn j q.2.2)
          (haarT2.prod volume) :=
        ((measurable_measSegW (a := b) hn j).comp
          (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    have hg_memLp : ∀ t₁ t₂ : ℝ, MemLp (fun z ↦ g z t₁ t₂) p haarT2 := by
      intro t₁ t₂
      have h1 := segComb2D_phiDiff_memLp hfLp h₁ h₂ i j t₁ t₂
      have heq : (fun z ↦ g z t₁ t₂) =
          (measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂) •
            fun z ↦ segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂ := by
        ext z; simp only [g, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact h1.const_smul _
    have hbound : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (fullSegA h₁ i) (fullSegB h₁ i) →
        t₂ ∈ Ioo (fullSegA h₂ j) (fullSegB h₂ j) →
        lpNorm2D (fun z ↦ g z t₁ t₂) p ≤ hdom t₁ t₂ := by
      intro t₁ t₂ ht₁ ht₂
      have heq : (fun z ↦ g z t₁ t₂) =
          fun z ↦ (measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂) *
            segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂ := by
        ext z; dsimp only [g]; ring
      rw [heq, lpNorm2D_const_mul, abs_mul]
      have hw₁ := abs_measSegW_le (a := a) hm i t₁
      have hw₂ := abs_measSegW_le (a := b) hn j t₂
      have hcomb := h_ptwise i j ht₁ ht₂
      have hw_nn : 0 ≤ |measSegW (a := a) hm i t₁| * |measSegW (a := b) hn j t₂| := by positivity
      have hb₁_nn : 0 ≤ segMeasBound m a i t₁ := segMeasBound_nonneg m a i t₁
      have hb₂_nn : 0 ≤ segMeasBound n b j t₂ := segMeasBound_nonneg n b j t₂
      calc
        |measSegW (a := a) hm i t₁| * |measSegW (a := b) hn j t₂| *
            lpNorm2D (fun z ↦ segComb2D h₁ h₂ (phiDiff f) i j z t₁ t₂) p ≤
            (segMeasBound m a i t₁ * segMeasBound n b j t₂) *
              (4 * A * (ω₁ (segArg h₁ i t₁) + ω₂ (segArg h₂ j t₂))) := by
          gcongr
          exact lpNorm2D_nonneg _ p
        _ = hdom t₁ t₂ := by dsimp only [hdom]; ring
    have hint_ω₁ : IntegrableOn
        (fun t₁ ↦ 4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁)
        (Ioc (fullSegA h₁ i) (fullSegB h₁ i)) := by
      have hbdd : ∀ᵐ t₁ ∂volume.restrict (Ioc (fullSegA h₁ i) (fullSegB h₁ i)),
          ‖4 * A * ω₁ (segArg h₁ i t₁)‖ ≤ 4 * A * ω₁ (2 * Real.pi) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun t₁ ht₁ ↦ ?_
        have hs₁ : segArg h₁ i t₁ ∈ Ioc 0 (2 * Real.pi) := by
          rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [fullSegA_0, fullSegB_0] at ht₁
            simp only [segArg_0]; exact ⟨hh₁_pos.trans ht₁.1, by linarith [ht₁.2]⟩
          · simp only [segArg_1]; exact ⟨hh₁_pos, by linarith⟩
          · simp only [fullSegA_2, fullSegB_2] at ht₁
            simp only [segArg_2]; exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
          · simp only [fullSegA_3, fullSegB_3] at ht₁
            simp only [segArg_3]; exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
          · simp only [fullSegA_4, fullSegB_4] at ht₁
            simp only [segArg_4]; exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
          · simp only [fullSegA_5, fullSegB_5] at ht₁
            simp only [segArg_5]; exact ⟨ht₁.1, by linarith [ht₁.2]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (ω₁.nonneg hs₁.1.le))]
        have h1 := ω₁.le_of_le hs₁.1.le hs₁.2
        gcongr
      have hmeas : AEStronglyMeasurable (fun t₁ ↦ 4 * A * ω₁ (segArg h₁ i t₁))
          (volume.restrict (Ioc (fullSegA h₁ i) (fullSegB h₁ i))) := by
        have hcont_ω : ContinuousOn ω₁ (Ici 0) := ω₁.continuousOn
        rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [fullSegA_0, fullSegB_0, segArg_0]
          exact (continuousOn_const.mul
            (hcont_ω.mono fun t (ht : t ∈ Icc h₁ Real.pi) ↦
              hh₁_pos.le.trans ht.1)).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [segArg_1]; exact aestronglyMeasurable_const
        · simp only [fullSegA_2, fullSegB_2, segArg_2]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₁_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_3, fullSegB_3, segArg_3]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₁_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_4, fullSegB_4, segArg_4]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₁_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_5, fullSegB_5, segArg_5]
          exact (continuousOn_const.mul
            (hcont_ω.mono fun t (ht : t ∈ Icc 0 h₁) ↦ ht.1)).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      exact (segMeasBound_integrableOn hm ha i).bdd_mul hmeas hbdd
    have hint_ω₂ : IntegrableOn
        (fun t₂ ↦ 4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂)
        (Ioc (fullSegA h₂ j) (fullSegB h₂ j)) := by
      have hbdd : ∀ᵐ t₂ ∂volume.restrict (Ioc (fullSegA h₂ j) (fullSegB h₂ j)),
          ‖4 * A * ω₂ (segArg h₂ j t₂)‖ ≤ 4 * A * ω₂ (2 * Real.pi) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun t₂ ht₂ ↦ ?_
        have hs₂ : segArg h₂ j t₂ ∈ Ioc 0 (2 * Real.pi) := by
          rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [fullSegA_0, fullSegB_0] at ht₂
            simp only [segArg_0]; exact ⟨hh₂_pos.trans ht₂.1, by linarith [ht₂.2]⟩
          · simp only [segArg_1]; exact ⟨hh₂_pos, by linarith⟩
          · simp only [fullSegA_2, fullSegB_2] at ht₂
            simp only [segArg_2]; exact ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
          · simp only [fullSegA_3, fullSegB_3] at ht₂
            simp only [segArg_3]; exact ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
          · simp only [fullSegA_4, fullSegB_4] at ht₂
            simp only [segArg_4]; exact ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
          · simp only [fullSegA_5, fullSegB_5] at ht₂
            simp only [segArg_5]; exact ⟨ht₂.1, by linarith [ht₂.2]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (ω₂.nonneg hs₂.1.le))]
        have h1 := ω₂.le_of_le hs₂.1.le hs₂.2
        gcongr
      have hmeas : AEStronglyMeasurable (fun t₂ ↦ 4 * A * ω₂ (segArg h₂ j t₂))
          (volume.restrict (Ioc (fullSegA h₂ j) (fullSegB h₂ j))) := by
        have hcont_ω : ContinuousOn ω₂ (Ici 0) := ω₂.continuousOn
        rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [fullSegA_0, fullSegB_0, segArg_0]
          exact (continuousOn_const.mul
            (hcont_ω.mono fun t (ht : t ∈ Icc h₂ Real.pi) ↦
              hh₂_pos.le.trans ht.1)).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [segArg_1]; exact aestronglyMeasurable_const
        · simp only [fullSegA_2, fullSegB_2, segArg_2]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₂_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_3, fullSegB_3, segArg_3]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₂_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_4, fullSegB_4, segArg_4]
          exact (continuousOn_const.mul
            (hcont_ω.comp (continuous_id.add continuous_const).continuousOn
              fun _ ht ↦ by
                simp only [Pi.add_apply, id_eq, mem_Ici]
                linarith [ht.1, hh₂_pos])).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        · simp only [fullSegA_5, fullSegB_5, segArg_5]
          exact (continuousOn_const.mul
            (hcont_ω.mono fun t (ht : t ∈ Icc 0 h₂) ↦ ht.1)).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      exact (segMeasBound_integrableOn hn hb j).bdd_mul hmeas hbdd
    have hdom_int : IntegrableOn (fun q : ℝ × ℝ ↦ hdom q.1 q.2)
        (Ioc (fullSegA h₁ i) (fullSegB h₁ i) ×ˢ Ioc (fullSegA h₂ j) (fullSegB h₂ j)) := by
      have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [IntegrableOn, hvol2, ← Measure.prod_restrict]
      exact (hint_ω₁.mul_prod (segMeasBound_integrableOn hn hb j)).add
        ((segMeasBound_integrableOn hm ha i).mul_prod hint_ω₂)
    have hmem := memLp_rect ha₁b₁ ha₂b₂ hp hg_meas hg_memLp hbound hdom_int
    have hmink := minkowski_rect ha₁b₁ ha₂b₂ hp hg_meas hg_memLp hbound hdom_int
    have hdom_eval : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
          ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, hdom t₁ t₂) ≤
        8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂) := by
      have hinner_eval (t₁ : ℝ) :
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, hdom t₁ t₂) =
          (4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) *
            (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) +
          segMeasBound m a i t₁ *
            (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂) := by
        dsimp only [hdom]
        have h1 : IntervalIntegrable
            (fun t₂ ↦ (4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) *
              segMeasBound n b j t₂) volume (fullSegA h₂ j) (fullSegB h₂ j) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂b₂).mpr
            (segMeasBound_integrableOn hn hb j)).const_mul _
        have h2 : IntervalIntegrable
            (fun t₂ ↦ segMeasBound m a i t₁ *
              (4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂))
            volume (fullSegA h₂ j) (fullSegB h₂ j) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂b₂).mpr hint_ω₂).const_mul _
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      simp_rw [hinner_eval]
      have houter1 : IntervalIntegrable
          (fun t₁ ↦ (4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) *
            ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂)
          volume (fullSegA h₁ i) (fullSegB h₁ i) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mpr hint_ω₁).mul_const _
      have houter2 : IntervalIntegrable
          (fun t₁ ↦ segMeasBound m a i t₁ *
            ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂)
          volume (fullSegA h₁ i) (fullSegB h₁ i) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mpr
          (segMeasBound_integrableOn hm ha i)).mul_const _
      rw [intervalIntegral.integral_add houter1 houter2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      have hI1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
            4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) ≤
          4 * A * (2 * evenSegConst * (m : ℝ) * ω₁ h₁) := by
        have hpull : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
              4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) =
            (4 * A) * ∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
              ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₁ _ ↦ by ring)
        rw [hpull]
        gcongr
        exact integral_modulus_segMeasBound_le hm ha ω₁ i
      have hI2 : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
            4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂) ≤
          4 * A * (2 * evenSegConst * (n : ℝ) * ω₂ h₂) := by
        have hpull : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂) =
            (4 * A) * ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
        rw [hpull]
        gcongr
        exact integral_modulus_segMeasBound_le hn hb ω₂ j
      have hJ1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i, segMeasBound m a i t₁) ≤
          evenSegConst * (m : ℝ) := integral_segMeasBound_le hm ha i
      have hJ2 : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) ≤
          evenSegConst * (n : ℝ) := integral_segMeasBound_le hn hb j
      have hJ2_nn : 0 ≤ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂ := by
        rw [intervalIntegral.integral_of_le ha₂b₂]
        exact setIntegral_nonneg measurableSet_Ioc fun t₂ _ ↦ segMeasBound_nonneg n b j t₂
      have hI2_nn : 0 ≤ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂ := by
        rw [intervalIntegral.integral_of_le ha₂b₂]
        refine setIntegral_nonneg measurableSet_Ioc fun t₂ ht₂ ↦ ?_
        have hs₂_nn : 0 ≤ segArg h₂ j t₂ := by
          rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [fullSegA_0, fullSegA_2, fullSegA_3, fullSegA_4, fullSegA_5,
              segArg_0, segArg_1, segArg_2, segArg_3, segArg_4, segArg_5] at ht₂ ⊢ <;>
            linarith [ht₂.1, hh₂_pos]
        exact mul_nonneg (mul_nonneg (by positivity) (ω₂.nonneg hs₂_nn))
          (segMeasBound_nonneg n b j t₂)
      have hω₁h : 0 ≤ ω₁ h₁ := ω₁.nonneg hh₁_pos.le
      have hω₂h : 0 ≤ ω₂ h₂ := ω₂.nonneg hh₂_pos.le
      have hprod1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
            4 * A * ω₁ (segArg h₁ i t₁) * segMeasBound m a i t₁) *
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) ≤
          (4 * A * (2 * evenSegConst * (m : ℝ) * ω₁ h₁)) * (evenSegConst * (n : ℝ)) :=
        mul_le_mul hI1 hJ2 hJ2_nn (by positivity)
      have hprod2 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i, segMeasBound m a i t₁) *
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
            4 * A * ω₂ (segArg h₂ j t₂) * segMeasBound n b j t₂) ≤
          (evenSegConst * (m : ℝ)) * (4 * A * (2 * evenSegConst * (n : ℝ) * ω₂ h₂)) :=
        mul_le_mul hJ1 hI2 hI2_nn (by positivity)
      nlinarith
    exact ⟨hmem, hmink.trans hdom_eval⟩
  have h_piece_memLp (i j : Fin 6) : MemLp (piece i j) p haarT2 := (h_piece_bound_mem i j).1
  have h_piece_bound (i j : Fin 6) :
      lpNorm2D (piece i j) p ≤
        8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂) :=
    (h_piece_bound_mem i j).2
  have hcongr : lpNorm2D (evenApproxErr f m (2 * a) n (2 * b)) p =
      lpNorm2D (fun z ↦ (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p := by
    rw [lpNorm2D_def, lpNorm2D_def, eLpNorm_congr_ae h_ae_eq]
  rw [hcongr, lpNorm2D_const_mul, abs_of_nonneg (by positivity)]
  have hsum_le : lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
      36 * (8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂)) := by
    calc
      lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
          ∑ i : Fin 6, ∑ j : Fin 6, lpNorm2D (piece i j) p :=
        lpNorm2D_sum_fin6_sq hp h_piece_memLp
      _ ≤ ∑ _ : Fin 6, ∑ _ : Fin 6,
            (8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_piece_bound i j
      _ = 36 * (8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂)) := by
        simp [Finset.sum_const, Finset.card_univ]; ring
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
        (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
          (36 * (8 * A * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω₁ h₁ + ω₂ h₂))) := by
      gcongr
    _ = evenApproxConst * A * (ω₁ h₁ + ω₂ h₂) := by
      rw [evenApproxConst_def]
      field_simp [hm0, hn0, hpi0]
      ring

end Papers.arxiv_2203_01989
