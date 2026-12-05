module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.ParallelogramIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Section-5 Planar Calculus, Parametric Integrals, Piecewise Gluing, and Series Helpers

This module provides paper-local analytical infrastructure used across Section 5 applications
(`WaveGoursat`, `WaveMixed`, `DarbouxGeometry`, `DarbouxNonlinear`, and `GoursatLinear`):

* Unit-interval and unit-square parametric integration regularity
  (`contDiffOn_unitInterval_integral`, `hasFDerivWithinAt_unitInterval_integral`,
  `contDiffOn_unitSquare_integral`) via `Convex.contDiffOn_integral_smul_of_contDiffOn`.
* Fréchet and `ContDiffOn` reconstruction from coordinate slice derivatives
  (`hasFDerivAt_of_slice_derivs`, `contDiffOn_one_of_slice_derivs`,
  `contDiffOn_two_of_slice_partials`, `hasFDerivWithinAt_of_slice_derivWithin_rect`,
  `contDiffOn_one_of_slice_derivWithin_rect`, `contDiffOn_two_of_fderivWithin_partials`,
  `partialX₁_eq_of_hasFDerivWithinAt`, `partialX₂_eq_of_hasFDerivWithinAt`).
* Regularity and Leibniz differentiation of moving-boundary and rectangle double integrals
  (`intervalIntegral_hasDerivWithinAt_of_convex`, `contDiffOn_moving_integral`,
  `continuousOn_rectIntegral_fst_partial`, `continuousOn_rectIntegral_snd_partial`,
  `hasFDerivWithinAt_rectIntegral`, `contDiffOn_one_rectIntegral`, `contDiffOn_two_rectIntegral`,
  `hasDerivWithinAt_moving_rectIntegral`, `hasDerivAt_moving_rectIntegral`).
* Piecewise `C¹` and `C²` gluing across the characteristic interface `{y | y.1 = 0}`
  (`hasFDerivAt_piecewise_fst_zero`, `contDiffOn_one_piecewise_fst_zero`,
  `contDiffOn_two_piecewise_fst_zero`).
* Uniform-convergence and M-test series differentiation on convex domains
  (`convex_hasFDerivWithinAt_of_tendstoUniformlyOn`, `convex_hasFDerivWithinAt_tsum`,
  `convex_contDiffOn_one_tsum`, `convex_contDiffOn_two_tsum`).

## Source correspondence

* Supports Sections 5.1–5.3 of `char_pal_gen.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Unit-interval and unit-square parametric integrals -/

section UnitIntervalIntegrals

private def unitMeasure : Measure (Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume

private lemma unitMeasure_univ_lt_top : unitMeasure (univ : Set (Icc (0 : ℝ) 1)) < ⊤ := by
  have himg : Subtype.val '' (univ : Set (Icc (0 : ℝ) 1)) = Icc (0 : ℝ) 1 := by
    ext t; simp
  rw [unitMeasure, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, himg, Real.volume_Icc]
  norm_num

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨unitMeasure_univ_lt_top⟩

private lemma intervalIntegral_zero_one_eq_unitMeasure {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : ℝ → G) :
    ∫ t in (0 : ℝ)..1, g t = ∫ t : Icc (0 : ℝ) 1, g t.1 ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    unitMeasure, MeasureTheory.integral_subtype_comap measurableSet_Icc g]

/-- Smoothness (`C^n`) of `x ↦ ∫ t in (0:ℝ)..1, F (x, t)` on a convex set `s` with unique
derivatives when `F` is `C^n` on `W` (`UniqueDiffOn ℝ W`) and `s ×ˢ [0, 1] ⊆ W`. -/
theorem contDiffOn_unitInterval_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {F : E × ℝ → ℝ} {s : Set E} {W : Set (E × ℝ)}
    (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hW : UniqueDiffOn ℝ W)
    (hF : ContDiffOn ℝ n F W) (hsW : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) :
    ContDiffOn ℝ n (fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t)) s := by
  have hconv := Convex.contDiffOn_integral_smul_of_contDiffOn
    (μ := unitMeasure) (g := fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtype_val hs hsu hW hF
    fun x hx t ↦ hsW x hx t.1 t.2
  refine hconv.congr fun x _ ↦ ?_
  simpa [one_smul] using intervalIntegral_zero_one_eq_unitMeasure fun t ↦ F (x, t)

/-- Differentiability within a convex set `s` for `x ↦ ∫ t in (0:ℝ)..1, F (x, t)` when `F` is
`C¹` on `W` (`UniqueDiffOn ℝ W`) and `s ×ˢ [0, 1] ⊆ W`. -/
theorem hasFDerivWithinAt_unitInterval_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E × ℝ → ℝ} {s : Set E} {W : Set (E × ℝ)}
    (hs : Convex ℝ s) (hW : UniqueDiffOn ℝ W) (hF : ContDiffOn ℝ 1 F W)
    (hsW : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hsu : UniqueDiffWithinAt ℝ s x₀) :
    HasFDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t))
      (∫ t in (0 : ℝ)..1, fderivWithin ℝ (fun y ↦ F (y, t)) s x₀) s x₀ := by
  have h := Convex.hasFDerivWithinAt_integral_smul_of_contDiffOn
    (μ := unitMeasure) (g := fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtype_val hs hW hF
    (fun x hx t ↦ hsW x hx t.1 t.2) hx₀ hsu
  simp only [one_smul] at h
  have hder : (∫ t in (0 : ℝ)..1, fderivWithin ℝ (fun y ↦ F (y, t)) s x₀) =
      ∫ t : Icc (0 : ℝ) 1, fderivWithin ℝ (fun y ↦ F (y, t.1)) s x₀ ∂unitMeasure :=
    intervalIntegral_zero_one_eq_unitMeasure fun t ↦ fderivWithin ℝ (fun y ↦ F (y, t)) s x₀
  rw [hder]
  exact h.congr (fun x _ ↦ intervalIntegral_zero_one_eq_unitMeasure fun t ↦ F (x, t))
    (intervalIntegral_zero_one_eq_unitMeasure fun t ↦ F (x₀, t))

/-- Smoothness (`C^n`) of `x ↦ ∫ s' in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F (x, (s', t))` on a convex set
`s` with unique derivatives. -/
theorem contDiffOn_unitSquare_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {F : E × ℝ × ℝ → ℝ} {s : Set E} {W : Set (E × ℝ × ℝ)}
    (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hW : UniqueDiffOn ℝ W)
    (hF : ContDiffOn ℝ n F W)
    (hsW : ∀ x ∈ s, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (x, (s', t)) ∈ W) :
    ContDiffOn ℝ n (fun x ↦ ∫ s' in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (x, (s', t))) s := by
  set G : (E × ℝ) × ℝ → ℝ := fun q ↦ F (q.1.1, (q.1.2, q.2))
  set W₀ : Set ((E × ℝ) × ℝ) := {q | (q.1.1, (q.1.2, q.2)) ∈ W}
  set s₀ : Set (E × ℝ) := s ×ˢ Icc (0 : ℝ) 1
  have hs₀_conv : Convex ℝ s₀ := hs.prod (convex_Icc 0 1)
  have hs₀_uniq : UniqueDiffOn ℝ s₀ :=
    hsu.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ))
  let e : ((E × ℝ) × ℝ) ≃L[ℝ] (E × ℝ × ℝ) := ContinuousLinearEquiv.prodAssoc ℝ E ℝ ℝ
  have hW₀_uniq : UniqueDiffOn ℝ W₀ := by
    have he_pre : W₀ = e ⁻¹' W := rfl
    rw [he_pre]
    exact e.uniqueDiffOn_preimage_iff.mpr hW
  have hG : ContDiffOn ℝ n G W₀ :=
    hF.comp e.contDiff.contDiffOn (fun _ hq ↦ hq)
  have hinner : ContDiffOn ℝ n (fun p : E × ℝ ↦ ∫ t in (0 : ℝ)..1, G (p, t)) s₀ :=
    contDiffOn_unitInterval_integral hs₀_conv hs₀_uniq hW₀_uniq hG
      fun p hp t ht ↦ hsW p.1 hp.1 p.2 hp.2 t ht
  exact contDiffOn_unitInterval_integral hs hsu hs₀_uniq hinner fun x hx s' hs' ↦ ⟨hx, hs'⟩

/-- Affine reparametrization of an interval integral onto `[0, 1]`. -/
theorem intervalIntegral_eq_sub_mul_unit (g : ℝ → ℝ) (a b : ℝ) :
    ∫ z in a..b, g z = (b - a) * ∫ t in (0 : ℝ)..1, g (a + t * (b - a)) := by
  rcases eq_or_ne (b - a) 0 with h0 | hne
  · have hba : b = a := sub_eq_zero.mp h0
    subst hba
    simp
  · have hc : ∫ t in (0 : ℝ)..1, g (a + t * (b - a)) =
        (b - a)⁻¹ * ∫ z in a..b, g z := by
      have hm := intervalIntegral.integral_comp_mul_right (fun z ↦ g (a + z)) hne (a := 0) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hm
      rw [hm]
      congr 1
      have ha := intervalIntegral.integral_comp_add_left g a (a := 0) (b := b - a)
      simp
    rw [hc]
    field_simp [hne]

end UnitIntervalIntegrals

/-! ### Fréchet derivatives and `ContDiffOn` from coordinate slices -/

section SliceDerivatives

/-- If `u` has horizontal derivative `g₁ q` and vertical derivative `g₂ q` on a ball around `p`,
and `g₁, g₂` are continuous at `p`, then `u` is Fréchet differentiable at `p` with derivative
`g₁ p • fst + g₂ p • snd`. -/
theorem hasFDerivAt_of_slice_derivs {u g₁ g₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ q ∈ Metric.ball p δ, HasDerivAt (fun t ↦ u (t, q.2)) (g₁ q) q.1)
    (h2 : ∀ q ∈ Metric.ball p δ, HasDerivAt (fun s ↦ u (q.1, s)) (g₂ q) q.2)
    (hg₁ : ContinuousAt g₁ p) (hg₂ : ContinuousAt g₂ p) :
    HasFDerivAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hg₁ (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hg₂ (c / 2) (half_pos hc)
  set ρ := min δ (min δ₁ δ₂)
  have hρ : 0 < ρ := lt_min hδ (lt_min hδ₁ hδ₂)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with v hv
  have hv_norm : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv1_lt : |v.1| < ρ := lt_of_le_of_lt (norm_fst_le v) hv_norm
  have hv2_lt : |v.2| < ρ := lt_of_le_of_lt (norm_snd_le v) hv_norm
  have hpx_mem : ∀ t ∈ uIcc p.1 (p.1 + v.1), (t, p.2) ∈ Metric.ball p ρ := by
    intro t ht
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    refine max_lt ?_ hρ
    have hle : |t - p.1| ≤ |v.1| := by
      rcases le_total p.1 (p.1 + v.1) with hle | hle
      · rw [uIcc_of_le hle] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (by linarith)]
        linarith [ht.2]
      · rw [uIcc_of_ge hle] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (by linarith)]
        linarith [ht.1]
    exact lt_of_le_of_lt hle hv1_lt
  have hxy_mem : ∀ s ∈ uIcc p.2 (p.2 + v.2), (p.1 + v.1, s) ∈ Metric.ball p ρ := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    refine max_lt hv1_lt ?_
    have hle : |s - p.2| ≤ |v.2| := by
      rcases le_total p.2 (p.2 + v.2) with hle | hle
      · rw [uIcc_of_le hle] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    exact lt_of_le_of_lt hle hv2_lt
  have hd_horiz : ‖(u (p.1 + v.1, p.2) - g₁ p * (p.1 + v.1)) -
      (u (p.1, p.2) - g₁ p * p.1)‖ ≤ (c / 2) * |v.1| := by
    have hconv : Convex ℝ (uIcc p.1 (p.1 + v.1)) := convex_uIcc _ _
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ u (t, p.2) - g₁ p * t) (f' := fun t ↦ g₁ (t, p.2) - g₁ p)
      (fun t ht ↦ ((h1 (t, p.2) (Metric.ball_subset_ball (min_le_left _ _)
        (hpx_mem t ht))).fun_sub (((hasDerivAt_id' t).const_mul (g₁ p)).congr_deriv
          (mul_one _))).hasDerivWithinAt)
      (fun t ht ↦ by
        have hlt := hb₁ (Metric.ball_subset_ball
          ((min_le_right _ _).trans (min_le_left _ _)) (hpx_mem t ht))
        simpa [Real.norm_eq_abs, Real.dist_eq] using hlt.le)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using h
  have hd_vert : ‖(u (p.1 + v.1, p.2 + v.2) - g₂ p * (p.2 + v.2)) -
      (u (p.1 + v.1, p.2) - g₂ p * p.2)‖ ≤ (c / 2) * |v.2| := by
    have hconv : Convex ℝ (uIcc p.2 (p.2 + v.2)) := convex_uIcc _ _
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ u (p.1 + v.1, s) - g₂ p * s) (f' := fun s ↦ g₂ (p.1 + v.1, s) - g₂ p)
      (fun s hs ↦ ((h2 (p.1 + v.1, s) (Metric.ball_subset_ball (min_le_left _ _)
        (hxy_mem s hs))).fun_sub (((hasDerivAt_id' s).const_mul (g₂ p)).congr_deriv
          (mul_one _))).hasDerivWithinAt)
      (fun s hs ↦ by
        have hlt := hb₂ (Metric.ball_subset_ball
          ((min_le_right _ _).trans (min_le_right _ _)) (hxy_mem s hs))
        simpa [Real.norm_eq_abs, Real.dist_eq] using hlt.le)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using h
  have hpv : p + v = (p.1 + v.1, p.2 + v.2) := rfl
  have heq : u (p + v) - u p -
        (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) v =
      ((u (p.1 + v.1, p.2) - g₁ p * (p.1 + v.1)) - (u (p.1, p.2) - g₁ p * p.1)) +
      ((u (p.1 + v.1, p.2 + v.2) - g₂ p * (p.2 + v.2)) - (u (p.1 + v.1, p.2) - g₂ p * p.2)) := by
    rw [hpv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [Real.norm_eq_abs] at hd_horiz hd_vert ⊢
  rw [heq]
  calc |((u (p.1 + v.1, p.2) - g₁ p * (p.1 + v.1)) - (u (p.1, p.2) - g₁ p * p.1)) +
        ((u (p.1 + v.1, p.2 + v.2) - g₂ p * (p.2 + v.2)) - (u (p.1 + v.1, p.2) - g₂ p * p.2))|
      ≤ |(u (p.1 + v.1, p.2) - g₁ p * (p.1 + v.1)) - (u (p.1, p.2) - g₁ p * p.1)| +
          |(u (p.1 + v.1, p.2 + v.2) - g₂ p * (p.2 + v.2)) -
            (u (p.1 + v.1, p.2) - g₂ p * p.2)| := abs_add_le _ _
    _ ≤ (c / 2) * |v.1| + (c / 2) * |v.2| := add_le_add hd_horiz hd_vert
    _ ≤ (c / 2) * ‖v‖ + (c / 2) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le v) (half_pos hc).le)
    _ = c * ‖v‖ := by ring

/-- On an open set `Ω`, continuous slice derivatives `g₁, g₂` imply `ContDiffOn ℝ 1 u Ω`. -/
theorem contDiffOn_one_of_slice_derivs {u g₁ g₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω)
    (h1 : ∀ q ∈ Ω, HasDerivAt (fun t ↦ u (t, q.2)) (g₁ q) q.1)
    (h2 : ∀ q ∈ Ω, HasDerivAt (fun s ↦ u (q.1, s)) (g₂ q) q.2)
    (hg₁ : ContinuousOn g₁ Ω) (hg₂ : ContinuousOn g₂ Ω) :
    ContDiffOn ℝ 1 u Ω := by
  have hfd : ∀ p ∈ Ω, HasFDerivAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
    exact hasFDerivAt_of_slice_derivs hδ
      (fun q hq ↦ h1 q (hball hq)) (fun q hq ↦ h2 q (hball hq))
      (hg₁.continuousAt (hΩ.mem_nhds hp)) (hg₂.continuousAt (hΩ.mem_nhds hp))
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω :=
    (hg₁.smul continuousOn_const).add (hg₂.smul continuousOn_const)
  exact hcont.congr fun p hp ↦ (hfd p hp).fderiv

/-- On an open set `Ω`, if `u` is `C¹` and both `partialX₁ u` and `partialX₂ u` are `C¹` on `Ω`,
then `u` is `C²` on `Ω`. -/
theorem contDiffOn_two_of_slice_partials {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hu₁ : ContDiffOn ℝ 1 (partialX₁ u) Ω) (hu₂ : ContDiffOn ℝ 1 (partialX₂ u) Ω) :
    ContDiffOn ℝ 2 u Ω := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨hu.differentiableOn one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_one]
  have hcont : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      partialX₁ u p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialX₂ u p • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω :=
    (hu₁.smul contDiffOn_const).add (hu₂.smul contDiffOn_const)
  refine hcont.congr fun p hp ↦ ?_
  ext <;> simp [partialX₁_apply, partialX₂_apply]

/-- On a Cartesian product `I ×ˢ J` of convex real sets, continuous slice derivatives along `I`
and `J` yield `HasFDerivWithinAt` on `I ×ˢ J`. -/
theorem hasFDerivWithinAt_of_slice_derivWithin_rect {u g₁ g₂ : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hJc : Convex ℝ J)
    (h1 : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun t ↦ u (t, q.2)) (g₁ q) I q.1)
    (h2 : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun s ↦ u (q.1, s)) (g₂ q) J q.2)
    (hg₁ : ContinuousOn g₁ (I ×ˢ J)) (hg₂ : ContinuousOn g₂ (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasFDerivWithinAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I ×ˢ J) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hg₁ p hp) (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂ p hp) (c / 2) (half_pos hc)
  set ρ := min δ₁ δ₂
  have hρ : 0 < ρ := lt_min hδ₁ hδ₂
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hρ)] with x hx hx_ball
  have hx_dist : dist x p < ρ := hx_ball
  have h1_lt : dist x.1 p.1 < ρ := lt_of_le_of_lt (by simp [Prod.dist_eq]) hx_dist
  have h2_lt : dist x.2 p.2 < ρ := lt_of_le_of_lt (by simp [Prod.dist_eq]) hx_dist
  have hpx_sub : uIcc p.1 x.1 ⊆ I := hIc.ordConnected.uIcc_subset hp.1 hx.1
  have hxy_sub : uIcc p.2 x.2 ⊆ J := hJc.ordConnected.uIcc_subset hp.2 hx.2
  have hpx_ball : ∀ t ∈ uIcc p.1 x.1, (t, p.2) ∈ I ×ˢ J ∧ dist (t, p.2) p < ρ := by
    intro t ht
    refine ⟨⟨hpx_sub ht, hp.2⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    refine max_lt ?_ hρ
    have hle : |t - p.1| ≤ |x.1 - p.1| := by
      rcases le_total p.1 x.1 with hle | hle
      · rw [uIcc_of_le hle] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [ht.2]
      · rw [uIcc_of_ge hle] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [ht.1]
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hle) h1_lt
  have hxy_ball : ∀ s ∈ uIcc p.2 x.2, (x.1, s) ∈ I ×ˢ J ∧ dist (x.1, s) p < ρ := by
    intro s hs
    refine ⟨⟨hx.1, hxy_sub hs⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt h1_lt ?_
    have hle : |s - p.2| ≤ |x.2 - p.2| := by
      rcases le_total p.2 x.2 with hle | hle
      · rw [uIcc_of_le hle] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs.2]
      · rw [uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hs.1]
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hle) h2_lt
  have hd_horiz : ‖(u (x.1, p.2) - g₁ p * x.1) - (u (p.1, p.2) - g₁ p * p.1)‖ ≤
      (c / 2) * |x.1 - p.1| := by
    have h := (convex_uIcc p.1 x.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ u (t, p.2) - g₁ p * t) (f' := fun t ↦ g₁ (t, p.2) - g₁ p)
      (fun t ht ↦ ((h1 (t, p.2) (hpx_ball t ht).1).mono hpx_sub).fun_sub
        (((hasDerivAt_id' t).const_mul (g₁ p)).congr_deriv (mul_one _)).hasDerivWithinAt)
      (fun t ht ↦ by
        have hm := hpx_ball t ht
        have hlt := hb₁ hm.1 (lt_of_lt_of_le hm.2 (min_le_left _ _))
        simpa [Real.norm_eq_abs, Real.dist_eq] using hlt.le)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using h
  have hd_vert : ‖(u (x.1, x.2) - g₂ p * x.2) - (u (x.1, p.2) - g₂ p * p.2)‖ ≤
      (c / 2) * |x.2 - p.2| := by
    have h := (convex_uIcc p.2 x.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ u (x.1, s) - g₂ p * s) (f' := fun s ↦ g₂ (x.1, s) - g₂ p)
      (fun s hs ↦ ((h2 (x.1, s) (hxy_ball s hs).1).mono hxy_sub).fun_sub
        (((hasDerivAt_id' s).const_mul (g₂ p)).congr_deriv (mul_one _)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hm := hxy_ball s hs
        have hlt := hb₂ hm.1 (lt_of_lt_of_le hm.2 (min_le_right _ _))
        simpa [Real.norm_eq_abs, Real.dist_eq] using hlt.le)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using h
  have heq : u x - u p -
        (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (x - p) =
      ((u (x.1, p.2) - g₁ p * x.1) - (u (p.1, p.2) - g₁ p * p.1)) +
      ((u (x.1, x.2) - g₂ p * x.2) - (u (x.1, p.2) - g₂ p * p.2)) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs] at hd_horiz hd_vert ⊢
  rw [heq]
  calc |((u (x.1, p.2) - g₁ p * x.1) - (u (p.1, p.2) - g₁ p * p.1)) +
        ((u (x.1, x.2) - g₂ p * x.2) - (u (x.1, p.2) - g₂ p * p.2))|
      ≤ |(u (x.1, p.2) - g₁ p * x.1) - (u (p.1, p.2) - g₁ p * p.1)| +
          |(u (x.1, x.2) - g₂ p * x.2) - (u (x.1, p.2) - g₂ p * p.2)| := abs_add_le _ _
    _ ≤ (c / 2) * |x.1 - p.1| + (c / 2) * |x.2 - p.2| := add_le_add hd_horiz hd_vert
    _ ≤ (c / 2) * ‖x - p‖ + (c / 2) * ‖x - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (x - p)) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le (x - p)) (half_pos hc).le)
    _ = c * ‖x - p‖ := by ring

/-- On a Cartesian product `I ×ˢ J` of convex sets with nonempty interior, continuous slice
derivatives along `I` and `J` yield `ContDiffOn ℝ 1 u (I ×ˢ J)`. -/
theorem contDiffOn_one_of_slice_derivWithin_rect {u g₁ g₂ : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    (h1 : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun t ↦ u (t, q.2)) (g₁ q) I q.1)
    (h2 : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun s ↦ u (q.1, s)) (g₂ q) J q.2)
    (hg₁ : ContinuousOn g₁ (I ×ˢ J)) (hg₂ : ContinuousOn g₂ (I ×ˢ J)) :
    ContDiffOn ℝ 1 u (I ×ˢ J) := by
  have huniq : UniqueDiffOn ℝ (I ×ˢ J) :=
    (uniqueDiffOn_convex hIc hIi).prod (uniqueDiffOn_convex hJc hJi)
  have hfd : ∀ p ∈ I ×ˢ J, HasFDerivWithinAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I ×ˢ J) p := fun p hp ↦
    hasFDerivWithinAt_of_slice_derivWithin_rect hIc hJc h1 h2 hg₁ hg₂ hp
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin huniq]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) (I ×ˢ J) :=
    (hg₁.smul continuousOn_const).add (hg₂.smul continuousOn_const)
  exact hcont.congr fun p hp ↦ (hfd p hp).fderivWithin (huniq p hp)

/-- On any set `S` with `UniqueDiffOn ℝ S`, if `u` has `HasFDerivWithinAt` given by
`g₁ p • fst + g₂ p • snd` with `g₁, g₂` `C¹` on `S`, then `u` is `C²` on `S`. -/
theorem contDiffOn_two_of_fderivWithin_partials {u g₁ g₂ : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S)
    (hfd : ∀ p ∈ S, HasFDerivWithinAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p)
    (hg₁ : ContDiffOn ℝ 1 g₁ S) (hg₂ : ContDiffOn ℝ 1 g₂ S) :
    ContDiffOn ℝ 2 u S := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hS]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_one]
  exact ((hg₁.smul contDiffOn_const).add (hg₂.smul contDiffOn_const)).congr
    fun p hp ↦ (hfd p hp).fderivWithin (hS p hp)

/-- Extracting `partialX₁` at an interior point from `HasFDerivWithinAt`. -/
theorem partialX₁_eq_of_hasFDerivWithinAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {g₁ g₂ : ℝ} (hp : p ∈ interior S)
    (hfd : HasFDerivWithinAt u
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) S p) :
    partialX₁ u p = g₁ := by
  have hat := hfd.hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [partialX₁_apply, hat.fderiv]
  simp

/-- Extracting `partialX₂` at an interior point from `HasFDerivWithinAt`. -/
theorem partialX₂_eq_of_hasFDerivWithinAt {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {g₁ g₂ : ℝ} (hp : p ∈ interior S)
    (hfd : HasFDerivWithinAt u
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) S p) :
    partialX₂ u p = g₂ := by
  have hat := hfd.hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [partialX₂_apply, hat.fderiv]
  simp

end SliceDerivatives

/-! ### Rectangle integrals and moving-boundary integrals -/

section RectIntegrals

private lemma exists_compact_mem_nhdsWithin_of_convex {I : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty) {a₀ x₀ : ℝ}
    (ha₀ : a₀ ∈ I) (hx₀ : x₀ ∈ I) :
    ∃ A B : ℝ, a₀ ∈ Icc A B ∧ x₀ ∈ Icc A B ∧ Icc A B ⊆ I ∧ Icc A B ∈ 𝓝[I] x₀ := by
  by_cases hxt : x₀ ∈ interior I
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hxt
    have hm : x₀ - δ / 2 ∈ I := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩))
    have hp : x₀ + δ / 2 ∈ I := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩))
    let A := min a₀ (x₀ - δ / 2)
    let B := max a₀ (x₀ + δ / 2)
    have hA : A ∈ I := by
      rcases min_cases a₀ (x₀ - δ / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [A] <;> rw [h] <;>
        assumption
    have hB : B ∈ I := by
      rcases max_cases a₀ (x₀ + δ / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [B] <;> rw [h] <;>
        assumption
    have hAB : A ≤ B := (min_le_right _ _).trans (by linarith [le_max_right a₀ (x₀ + δ / 2)])
    refine ⟨A, B, ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨(min_le_right _ _).trans (by linarith), (by linarith : x₀ ≤ x₀ + δ / 2).trans
        (le_max_right _ _)⟩,
      fun z hz ↦ hIc.ordConnected.uIcc_subset hA hB (uIcc_of_le hAB ▸ hz), ?_⟩
    refine mem_nhdsWithin_of_mem_nhds ?_
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : x₀ - δ / 2 < x₀)
      (by linarith : x₀ < x₀ + δ / 2)) ?_
    intro z hz
    exact ⟨(min_le_right _ _).trans hz.1.le, hz.2.le.trans (le_max_right _ _)⟩
  · obtain ⟨c, hc⟩ := hIi
    have hne : c ≠ x₀ := by rintro rfl; exact hxt hc
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle_all : ∀ y ∈ I, y ≤ x₀ := by
        intro y hy
        by_contra! hy_gt
        have hsub₁ : uIcc c y ⊆ I := hIc.ordConnected.uIcc_subset (interior_subset hc) hy
        rw [uIcc_of_le (hlt.trans hy_gt).le] at hsub₁
        exact hxt ((IsOpen.subset_interior_iff isOpen_Ioo).mpr
          (Ioo_subset_Icc_self.trans hsub₁) ⟨hlt, hy_gt⟩)
      let A := min a₀ c
      let B := x₀
      have hA : A ∈ I := by
        rcases min_cases a₀ c with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [A] <;> rw [h]
        · exact ha₀
        · exact interior_subset hc
      have hAB : A ≤ B := (min_le_right _ _).trans hlt.le
      refine ⟨A, B, ⟨min_le_left _ _, hle_all a₀ ha₀⟩, ⟨(min_le_right _ _).trans hlt.le, le_rfl⟩,
        fun z hz ↦ hIc.ordConnected.uIcc_subset hA hx₀ (uIcc_of_le hAB ▸ hz), ?_⟩
      refine mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, hlt, fun z hz ↦ ?_⟩
      exact ⟨(min_le_right _ _).trans hz.1.le, hle_all z hz.2⟩
    · have hge_all : ∀ y ∈ I, x₀ ≤ y := by
        intro y hy
        by_contra! hy_lt
        have hsub₁ : uIcc y c ⊆ I := hIc.ordConnected.uIcc_subset hy (interior_subset hc)
        rw [uIcc_of_le (hy_lt.trans hlt).le] at hsub₁
        exact hxt ((IsOpen.subset_interior_iff isOpen_Ioo).mpr
          (Ioo_subset_Icc_self.trans hsub₁) ⟨hy_lt, hlt⟩)
      let A := x₀
      let B := max a₀ c
      have hB : B ∈ I := by
        rcases max_cases a₀ c with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [B] <;> rw [h]
        · exact ha₀
        · exact interior_subset hc
      have hAB : A ≤ B := hlt.le.trans (le_max_right _ _)
      refine ⟨A, B, ⟨hge_all a₀ ha₀, le_max_left _ _⟩, ⟨le_rfl, hlt.le.trans (le_max_right _ _)⟩,
        fun z hz ↦ hIc.ordConnected.uIcc_subset hx₀ hB (uIcc_of_le hAB ▸ hz), ?_⟩
      refine mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hlt, fun z hz ↦ ?_⟩
      exact ⟨hge_all z hz.2, hz.1.le.trans (le_max_right _ _)⟩

/-- One-dimensional Fundamental Theorem of Calculus within a convex set `I` with nonempty
interior for any continuous integrand on `I`. -/
theorem intervalIntegral_hasDerivWithinAt_of_convex {g : ℝ → ℝ} {I : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty) {a₀ x₀ : ℝ}
    (ha₀ : a₀ ∈ I) (hx₀ : x₀ ∈ I) (hg : ContinuousOn g I) :
    HasDerivWithinAt (fun t ↦ ∫ s in a₀..t, g s) (g x₀) I x₀ := by
  obtain ⟨A, B, ha₀_AB, hx₀_AB, hAB_sub, hAB_nhds⟩ :=
    exists_compact_mem_nhdsWithin_of_convex hIc hIi ha₀ hx₀
  have hF : ContinuousOn (Function.uncurry fun x _ : ℝ ↦ g x) (Icc A B ×ˢ Icc A B) :=
    (hg.mono hAB_sub).comp continuousOn_fst fun p hp ↦ hp.1
  have hder := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun x _ : ℝ ↦ g x) (Ft := fun _ _ : ℝ ↦ (0 : ℝ)) (s := id)
    hF continuousOn_const (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
    ha₀_AB hx₀_AB eventually_mem_nhdsWithin (hasDerivWithinAt_id x₀ (Icc A B))
  simp only [id_eq, intervalIntegral.integral_zero, add_zero] at hder
  simpa only [mul_one] using hder.mono_of_mem_nhdsWithin hAB_nhds

/-- Moving-boundary smoothness (`C^n`) on any convex set `s₀` with unique derivatives: if `r, s`
are `C^n` on `s₀` mapping into a convex set `J` and `F` is `C^n` on `s₀ ×ˢ J`, then
`x ↦ ∫ z in r x..s x, F (x, z)` is `C^n` on `s₀`. -/
theorem contDiffOn_moving_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {F : E × ℝ → ℝ} {r s : E → ℝ} {s₀ : Set E} {J : Set ℝ}
    (hs₀ : Convex ℝ s₀) (hs₀u : UniqueDiffOn ℝ s₀) (hJc : Convex ℝ J)
    (hr : ContDiffOn ℝ n r s₀) (hs : ContDiffOn ℝ n s s₀)
    (hrJ : MapsTo r s₀ J) (hsJ : MapsTo s s₀ J) (hF : ContDiffOn ℝ n F (s₀ ×ˢ J)) :
    ContDiffOn ℝ n (fun x ↦ ∫ z in r x..s x, F (x, z)) s₀ := by
  set W : Set (E × ℝ) := s₀ ×ˢ Icc (0 : ℝ) 1
  have hW : UniqueDiffOn ℝ W := hs₀u.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ))
  have hr_w : ContDiffOn ℝ n (fun q : E × ℝ ↦ r q.1) W :=
    hr.comp contDiffOn_fst fun _ hq ↦ hq.1
  have hs_w : ContDiffOn ℝ n (fun q : E × ℝ ↦ s q.1) W :=
    hs.comp contDiffOn_fst fun _ hq ↦ hq.1
  have hΦ : ContDiffOn ℝ n (fun q : E × ℝ ↦ (q.1, r q.1 + q.2 * (s q.1 - r q.1))) W :=
    contDiffOn_fst.prodMk (hr_w.add (contDiffOn_snd.mul (hs_w.sub hr_w)))
  have hΦ_maps : MapsTo (fun q : E × ℝ ↦ (q.1, r q.1 + q.2 * (s q.1 - r q.1))) W (s₀ ×ˢ J) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    simpa [smul_eq_mul] using hJc.add_smul_sub_mem (hrJ hx) (hsJ hx) ht
  have hcomp : ContDiffOn ℝ n (fun q : E × ℝ ↦ F (q.1, r q.1 + q.2 * (s q.1 - r q.1))) W :=
    hF.comp hΦ hΦ_maps
  have hint := contDiffOn_unitInterval_integral hs₀ hs₀u hW hcomp fun x hx t ht ↦ ⟨hx, ht⟩
  exact ((hs.sub hr).mul hint).congr fun x _ ↦ by
    simpa using intervalIntegral_eq_sub_mul_unit (fun z ↦ F (x, z)) (r x) (s x)

/-- Joint continuity of `p ↦ ∫ z₂ in b₀..p.2, F (p.1, z₂)` on `I ×ˢ J` for convex sets `I, J` with
nonempty interior. -/
theorem continuousOn_rectIntegral_fst_partial {F : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    {b₀ : ℝ} (hb₀ : b₀ ∈ J) (hF : ContinuousOn F (I ×ˢ J)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z₂ in b₀..p.2, F (p.1, z₂)) (I ×ˢ J) := by
  rw [← contDiffOn_zero (𝕜 := ℝ)] at hF ⊢
  set s₀ : Set (ℝ × ℝ) := I ×ˢ J
  have hs₀ : Convex ℝ s₀ := hIc.prod hJc
  have hs₀u : UniqueDiffOn ℝ s₀ :=
    (uniqueDiffOn_convex hIc hIi).prod (uniqueDiffOn_convex hJc hJi)
  have hF_ext : ContDiffOn ℝ (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, q.2)) (s₀ ×ˢ J) :=
    hF.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) fun q hq ↦ ⟨hq.1.1, hq.2⟩
  exact contDiffOn_moving_integral hs₀ hs₀u hJc contDiffOn_const contDiffOn_snd
    (fun _ _ ↦ hb₀) (fun _ hp ↦ hp.2) hF_ext

/-- Joint continuity of `p ↦ ∫ z₁ in a₀..p.1, F (z₁, p.2)` on `I ×ˢ J` for convex sets `I, J` with
nonempty interior. -/
theorem continuousOn_rectIntegral_snd_partial {F : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    {a₀ : ℝ} (ha₀ : a₀ ∈ I) (hF : ContinuousOn F (I ×ˢ J)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z₁ in a₀..p.1, F (z₁, p.2)) (I ×ˢ J) := by
  rw [← contDiffOn_zero (𝕜 := ℝ)] at hF ⊢
  set s₀ : Set (ℝ × ℝ) := I ×ˢ J
  have hs₀ : Convex ℝ s₀ := hIc.prod hJc
  have hs₀u : UniqueDiffOn ℝ s₀ :=
    (uniqueDiffOn_convex hIc hIi).prod (uniqueDiffOn_convex hJc hJi)
  have hF_ext : ContDiffOn ℝ (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ F (q.2, q.1.2)) (s₀ ×ˢ I) :=
    hF.comp (contDiffOn_snd.prodMk contDiffOn_fst.snd) fun q hq ↦ ⟨hq.2, hq.1.2⟩
  exact contDiffOn_moving_integral hs₀ hs₀u hIc contDiffOn_const contDiffOn_fst
    (fun _ _ ↦ ha₀) (fun _ hp ↦ hp.1) hF_ext

/-- Fréchet differentiability of `p ↦ ∫ z₁ in a₀..p.1, ∫ z₂ in b₀..p.2, F (z₁, z₂)` on
`I ×ˢ J`, together with its exact partial derivatives. -/
theorem hasFDerivWithinAt_rectIntegral {F : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ I) (hb₀ : b₀ ∈ J) (hF : ContinuousOn F (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, ∫ z₂ in b₀..q.2, F (z₁, z₂))
      ((∫ z₂ in b₀..p.2, F (p.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z₁ in a₀..p.1, F (z₁, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I ×ˢ J) p := by
  have hg₁ : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z₂ in b₀..q.2, F (q.1, z₂)) (I ×ˢ J) :=
    continuousOn_rectIntegral_fst_partial hIc hIi hJc hJi hb₀ hF
  have hg₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, F (z₁, q.2)) (I ×ˢ J) :=
    continuousOn_rectIntegral_snd_partial hIc hIi hJc hJi ha₀ hF
  refine hasFDerivWithinAt_of_slice_derivWithin_rect hIc hJc (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    hg₁ hg₂ hp
  · have hslice : ContinuousOn (fun z₁ ↦ ∫ z₂ in b₀..q.2, F (z₁, z₂)) I :=
      hg₁.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hq.2⟩
    exact intervalIntegral_hasDerivWithinAt_of_convex hIc hIi ha₀ hq.1 hslice
  · have hslice : ContinuousOn (fun z₂ ↦ ∫ z₁ in a₀..q.1, F (z₁, z₂)) J :=
      hg₂.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hq.1, hs⟩
    have hftc := intervalIntegral_hasDerivWithinAt_of_convex hJc hJi hb₀ hq.2 hslice
    refine hftc.congr (fun s hs ↦ ?_) ?_
    · have hint_on : IntegrableOn F (uIoc a₀ q.1 ×ˢ uIoc b₀ s) :=
        ((hF.mono (Set.prod_mono (hIc.ordConnected.uIcc_subset ha₀ hq.1)
          (hJc.ordConnected.uIcc_subset hb₀ hs))).integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint_on
    · have hint_on : IntegrableOn F (uIoc a₀ q.1 ×ˢ uIoc b₀ q.2) :=
        ((hF.mono (Set.prod_mono (hIc.ordConnected.uIcc_subset ha₀ hq.1)
          (hJc.ordConnected.uIcc_subset hb₀ hq.2))).integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint_on

/-- `C¹` regularity of `p ↦ ∫ z₁ in a₀..p.1, ∫ z₂ in b₀..p.2, F (z₁, z₂)` on `I ×ˢ J` for any
continuous `F` on `I ×ˢ J`. -/
theorem contDiffOn_one_rectIntegral {F : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ I) (hb₀ : b₀ ∈ J) (hF : ContinuousOn F (I ×ˢ J)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, ∫ z₂ in b₀..q.2, F (z₁, z₂)) (I ×ˢ J) := by
  have huniq : UniqueDiffOn ℝ (I ×ˢ J) :=
    (uniqueDiffOn_convex hIc hIi).prod (uniqueDiffOn_convex hJc hJi)
  have hg₁ : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z₂ in b₀..q.2, F (q.1, z₂)) (I ×ˢ J) :=
    continuousOn_rectIntegral_fst_partial hIc hIi hJc hJi hb₀ hF
  have hg₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, F (z₁, q.2)) (I ×ˢ J) :=
    continuousOn_rectIntegral_snd_partial hIc hIi hJc hJi ha₀ hF
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin huniq]
  refine ⟨fun p hp ↦
      (hasFDerivWithinAt_rectIntegral hIc hIi hJc hJi ha₀ hb₀ hF hp).differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (∫ z₂ in b₀..p.2, F (p.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z₁ in a₀..p.1, F (z₁, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (I ×ˢ J) :=
    (hg₁.smul continuousOn_const).add (hg₂.smul continuousOn_const)
  exact hcont.congr fun p hp ↦
    (hasFDerivWithinAt_rectIntegral hIc hIi hJc hJi ha₀ hb₀ hF hp).fderivWithin (huniq p hp)

/-- `C²` regularity of `p ↦ ∫ z₁ in a₀..p.1, ∫ z₂ in b₀..p.2, F (z₁, z₂)` on `I ×ˢ J` whenever
`F` is `C¹` on `I ×ˢ J`. -/
theorem contDiffOn_two_rectIntegral {F : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ I) (hb₀ : b₀ ∈ J) (hF : ContDiffOn ℝ 1 F (I ×ˢ J)) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, ∫ z₂ in b₀..q.2, F (z₁, z₂)) (I ×ˢ J) := by
  set s₀ : Set (ℝ × ℝ) := I ×ˢ J
  have hs₀ : Convex ℝ s₀ := hIc.prod hJc
  have hs₀u : UniqueDiffOn ℝ s₀ :=
    (uniqueDiffOn_convex hIc hIi).prod (uniqueDiffOn_convex hJc hJi)
  have hg₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ z₂ in b₀..q.2, F (q.1, z₂)) s₀ := by
    have hF_ext : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, q.2)) (s₀ ×ˢ J) :=
      hF.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) fun q hq ↦ ⟨hq.1.1, hq.2⟩
    exact contDiffOn_moving_integral hs₀ hs₀u hJc contDiffOn_const contDiffOn_snd
      (fun _ _ ↦ hb₀) (fun _ hp ↦ hp.2) hF_ext
  have hg₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ∫ z₁ in a₀..q.1, F (z₁, q.2)) s₀ := by
    have hF_ext : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ F (q.2, q.1.2)) (s₀ ×ˢ I) :=
      hF.comp (contDiffOn_snd.prodMk contDiffOn_fst.snd) fun q hq ↦ ⟨hq.2, hq.1.2⟩
    exact contDiffOn_moving_integral hs₀ hs₀u hIc contDiffOn_const contDiffOn_fst
      (fun _ _ ↦ ha₀) (fun _ hp ↦ hp.1) hF_ext
  exact contDiffOn_two_of_fderivWithin_partials hs₀u
    (fun p hp ↦ hasFDerivWithinAt_rectIntegral hIc hIi hJc hJi ha₀ hb₀ hF.continuousOn hp)
    hg₁ hg₂

/-- Within-set Leibniz rule for `t ↦ ∫ z in r t..s t, F (t, z)` on a convex set `I` with nonempty
interior when `r` and `s` map locally near `t₀` within `I` into a convex set `J`. -/
theorem hasDerivWithinAt_moving_rectIntegral {F Ft : ℝ × ℝ → ℝ} {r s : ℝ → ℝ}
    {I J : Set ℝ} {t₀ r' s' : ℝ}
    (hIc : Convex ℝ I) (hIi : (interior I).Nonempty)
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    (ht₀ : t₀ ∈ I) (hrJ : r t₀ ∈ J) (hsJ : s t₀ ∈ J)
    (hF : ContinuousOn F (I ×ˢ J)) (hFt : ContinuousOn Ft (I ×ˢ J))
    (hderiv : ∀ z ∈ J, ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ F (τ, z)) (Ft (t, z)) I t)
    (hr_near : ∀ᶠ t in 𝓝[I] t₀, r t ∈ J) (hs_near : ∀ᶠ t in 𝓝[I] t₀, s t ∈ J)
    (hr : HasDerivWithinAt r r' I t₀) (hs : HasDerivWithinAt s s' I t₀) :
    HasDerivWithinAt (fun t ↦ ∫ z in r t..s t, F (t, z))
      (F (t₀, s t₀) * s' - F (t₀, r t₀) * r' + ∫ z in r t₀..s t₀, Ft (t₀, z)) I t₀ := by
  obtain ⟨t₁, t₂, _, ht₀_AB, ht_sub, ht_nhds⟩ :=
    exists_compact_mem_nhdsWithin_of_convex hIc hIi ht₀ ht₀
  obtain ⟨A₁, B₁, _, hr_AB₁, h1_sub, h1_nhds⟩ :=
    exists_compact_mem_nhdsWithin_of_convex hJc hJi hrJ hrJ
  obtain ⟨A₂, B₂, _, hs_AB₂, h2_sub, h2_nhds⟩ :=
    exists_compact_mem_nhdsWithin_of_convex hJc hJi hsJ hsJ
  let A' := min A₁ A₂
  let B' := max B₁ B₂
  have hA' : A' ∈ J := by
    rcases min_cases A₁ A₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [A'] <;> rw [h]
    · exact h1_sub ⟨le_rfl, hr_AB₁.1.trans hr_AB₁.2⟩
    · exact h2_sub ⟨le_rfl, hs_AB₂.1.trans hs_AB₂.2⟩
  have hB' : B' ∈ J := by
    rcases max_cases B₁ B₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [B'] <;> rw [h]
    · exact h1_sub ⟨hr_AB₁.1.trans hr_AB₁.2, le_rfl⟩
    · exact h2_sub ⟨hs_AB₂.1.trans hs_AB₂.2, le_rfl⟩
  have hAB'_le : A' ≤ B' :=
    (min_le_left _ _).trans (hr_AB₁.1.trans (hr_AB₁.2.trans (le_max_left _ _)))
  have hAB'_sub : Icc A' B' ⊆ J := fun z hz ↦
    hJc.ordConnected.uIcc_subset hA' hB' (uIcc_of_le hAB'_le ▸ hz)
  have hAB'_mem1 : Icc A' B' ∈ 𝓝[J] (r t₀) := Filter.mem_of_superset h1_nhds fun z hz ↦
    ⟨(min_le_left _ _).trans hz.1, hz.2.trans (le_max_left _ _)⟩
  have hAB'_mem2 : Icc A' B' ∈ 𝓝[J] (s t₀) := Filter.mem_of_superset h2_nhds fun z hz ↦
    ⟨(min_le_right _ _).trans hz.1, hz.2.trans (le_max_right _ _)⟩
  have hnhds_eq : 𝓝[Icc t₁ t₂] t₀ = 𝓝[I] t₀ :=
    le_antisymm (nhdsWithin_mono t₀ ht_sub) (nhdsWithin_le_of_mem ht_nhds)
  have hr_tend : Tendsto r (𝓝[I] t₀) (𝓝[J] (r t₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.continuousWithinAt, hr_near⟩
  have hs_tend : Tendsto s (𝓝[I] t₀) (𝓝[J] (s t₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs.continuousWithinAt, hs_near⟩
  have hr_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, r t ∈ Icc A' B' := hnhds_eq ▸ hr_tend hAB'_mem1
  have hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc A' B' := hnhds_eq ▸ hs_tend hAB'_mem2
  have hF' : ContinuousOn (Function.uncurry fun z t ↦ F (t, z)) (Icc A' B' ×ˢ Icc t₁ t₂) :=
    hF.comp (continuousOn_snd.prodMk continuousOn_fst) fun q hq ↦ ⟨ht_sub hq.2, hAB'_sub hq.1⟩
  have hFt' : ContinuousOn (Function.uncurry fun z t ↦ Ft (t, z)) (Icc A' B' ×ˢ Icc t₁ t₂) :=
    hFt.comp (continuousOn_snd.prodMk continuousOn_fst) fun q hq ↦ ⟨ht_sub hq.2, hAB'_sub hq.1⟩
  have hder := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
    (F := fun z t ↦ F (t, z)) (Ft := fun z t ↦ Ft (t, z)) hF' hFt'
    (fun z hz t ht ↦ (hderiv z (hAB'_sub hz) t (ht_sub ht)).mono ht_sub)
    ht₀_AB hr_mem hs_mem (hr.mono ht_sub) (hs.mono ht_sub)
  exact hder.mono_of_mem_nhdsWithin ht_nhds

/-- Interior Leibniz rule for `t ↦ ∫ z in r t..s t, F (t, z)`. -/
theorem hasDerivAt_moving_rectIntegral {F Ft : ℝ × ℝ → ℝ} {r s : ℝ → ℝ}
    {I J : Set ℝ} {t₀ r' s' : ℝ}
    (hIc : Convex ℝ I) (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    (ht₀ : t₀ ∈ interior I) (hrJ : r t₀ ∈ J) (hsJ : s t₀ ∈ J)
    (hF : ContinuousOn F (I ×ˢ J)) (hFt : ContinuousOn Ft (I ×ˢ J))
    (hderiv : ∀ z ∈ J, ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ F (τ, z)) (Ft (t, z)) I t)
    (hr_near : ∀ᶠ t in 𝓝 t₀, r t ∈ J) (hs_near : ∀ᶠ t in 𝓝 t₀, s t ∈ J)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ z in r t..s t, F (t, z))
      (F (t₀, s t₀) * s' - F (t₀, r t₀) * r' + ∫ z in r t₀..s t₀, Ft (t₀, z)) t₀ := by
  have hder := hasDerivWithinAt_moving_rectIntegral hIc ⟨t₀, ht₀⟩ hJc hJi
    (interior_subset ht₀) hrJ hsJ hF hFt hderiv
    (nhdsWithin_le_nhds hr_near) (nhdsWithin_le_nhds hs_near)
    hr.hasDerivWithinAt hs.hasDerivWithinAt
  exact hder.hasDerivAt (mem_interior_iff_mem_nhds.mp ht₀)

end RectIntegrals

/-! ### Piecewise `C¹` and `C²` gluing across `y.1 = 0` -/

section PiecewiseGluing

/-- If `u` agrees with `uPlus` on `{y | 0 ≤ y.1}` and with `uMinus` on `{y | y.1 ≤ 0}`, and
both have the same Fréchet derivative `L` within their respective half-planes at `p` (`p.1 = 0`),
then `u` has Fréchet derivative `L` at `p`. -/
theorem hasFDerivAt_piecewise_fst_zero {u uPlus uMinus : ℝ × ℝ → ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ} (hp0 : p.1 = 0)
    (hu_plus : ∀ᶠ q in 𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] p, u q = uPlus q)
    (hu_minus : ∀ᶠ q in 𝓝[{q : ℝ × ℝ | q.1 ≤ 0}] p, u q = uMinus q)
    (hd_plus : HasFDerivWithinAt uPlus L {q : ℝ × ℝ | 0 ≤ q.1} p)
    (hd_minus : HasFDerivWithinAt uMinus L {q : ℝ × ℝ | q.1 ≤ 0} p) :
    HasFDerivAt u L p := by
  have hp_in_plus : p ∈ {q : ℝ × ℝ | 0 ≤ q.1} := hp0.ge
  have hp_in_minus : p ∈ {q : ℝ × ℝ | q.1 ≤ 0} := hp0.le
  have h1 : HasFDerivWithinAt u L {q : ℝ × ℝ | 0 ≤ q.1} p :=
    hd_plus.congr_of_eventuallyEq hu_plus (hu_plus.self_of_nhdsWithin hp_in_plus)
  have h2 : HasFDerivWithinAt u L {q : ℝ × ℝ | q.1 ≤ 0} p :=
    hd_minus.congr_of_eventuallyEq hu_minus (hu_minus.self_of_nhdsWithin hp_in_minus)
  have hunion : {q : ℝ × ℝ | 0 ≤ q.1} ∪ {q : ℝ × ℝ | q.1 ≤ 0} = (univ : Set (ℝ × ℝ)) := by
    ext q
    simp [le_total]
  rw [← hasFDerivWithinAt_univ, ← hunion]
  exact h1.union h2

/-- Piecewise `C¹` gluing across `{y | y.1 = 0}` on an open set `Ω`: if `u` agrees with `uPlus` on
`Ω ∩ {y | 0 ≤ y.1}` and with `uMinus` on `Ω ∩ {y | y.1 ≤ 0}`, both pieces have continuous slice
derivatives `(g₁Plus, g₂Plus)` and `(g₁Minus, g₂Minus)` that match on `{y ∈ Ω | y.1 = 0}`, then
`u ∈ C¹(Ω)` and its partials agree with the corresponding piece on each closed half-domain. -/
theorem contDiffOn_one_piecewise_fst_zero
    {u uPlus uMinus g₁Plus g₂Plus g₁Minus g₂Minus : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω)
    (hu_plus : ∀ q ∈ Ω, 0 ≤ q.1 → u q = uPlus q)
    (hu_minus : ∀ q ∈ Ω, q.1 ≤ 0 → u q = uMinus q)
    (hd_plus : ∀ q ∈ Ω, 0 ≤ q.1 → HasFDerivWithinAt uPlus
      (g₁Plus q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂Plus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) q)
    (hd_minus : ∀ q ∈ Ω, q.1 ≤ 0 → HasFDerivWithinAt uMinus
      (g₁Minus q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂Minus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) q)
    (hg₁_plus : ContinuousOn g₁Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hg₂_plus : ContinuousOn g₂Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hg₁_minus : ContinuousOn g₁Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hg₂_minus : ContinuousOn g₂Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hmatch₁ : ∀ q ∈ Ω, q.1 = 0 → g₁Plus q = g₁Minus q)
    (hmatch₂ : ∀ q ∈ Ω, q.1 = 0 → g₂Plus q = g₂Minus q) :
    ContDiffOn ℝ 1 u Ω ∧
      (∀ p ∈ Ω, 0 ≤ p.1 → partialX₁ u p = g₁Plus p ∧ partialX₂ u p = g₂Plus p) ∧
      (∀ p ∈ Ω, p.1 ≤ 0 → partialX₁ u p = g₁Minus p ∧ partialX₂ u p = g₂Minus p) := by
  classical
  let g₁ : ℝ × ℝ → ℝ := fun q ↦ if 0 ≤ q.1 then g₁Plus q else g₁Minus q
  let g₂ : ℝ × ℝ → ℝ := fun q ↦ if 0 ≤ q.1 then g₂Plus q else g₂Minus q
  have hg₁_eq_plus : EqOn g₁ g₁Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) := fun q hq ↦ by
    simp [g₁, Set.mem_ofPred_eq.mp hq.2]
  have hg₂_eq_plus : EqOn g₂ g₂Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) := fun q hq ↦ by
    simp [g₂, Set.mem_ofPred_eq.mp hq.2]
  have hg₁_eq_minus : EqOn g₁ g₁Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) := fun q hq ↦ by
    by_cases h0 : 0 ≤ q.1
    · have hq0 : q.1 = 0 := le_antisymm (Set.mem_ofPred_eq.mp hq.2) h0
      simp [g₁, h0, hmatch₁ q hq.1 hq0]
    · simp [g₁, h0]
  have hg₂_eq_minus : EqOn g₂ g₂Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) := fun q hq ↦ by
    by_cases h0 : 0 ≤ q.1
    · have hq0 : q.1 = 0 := le_antisymm (Set.mem_ofPred_eq.mp hq.2) h0
      simp [g₂, h0, hmatch₂ q hq.1 hq0]
    · simp [g₂, h0]
  have hΩ_union : Ω = (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) ∪ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) := by
    ext q
    simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hq ↦ (le_total 0 q.1).imp (fun h ↦ ⟨hq, h⟩) (fun h ↦ ⟨hq, h⟩),
      Or.rec And.left And.left⟩
  have hg₁_cont : ContinuousOn g₁ Ω := by
    rw [hΩ_union]
    intro p hp
    have hp_Ω : p ∈ Ω := by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rcases lt_trichotomy p.1 0 with hlt | h0 | hgt
    · have hmem : Ω ∩ {y : ℝ × ℝ | y.1 < 0} ∈
          𝓝[(Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) ∪ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0})] p := by
        rw [← hΩ_union]
        exact mem_nhdsWithin_of_mem_nhds
          ((hΩ.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
            ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt⟩)
      have hcw : ContinuousWithinAt g₁ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) p :=
        (hg₁_minus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt.le⟩).congr hg₁_eq_minus
          (hg₁_eq_minus ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt.le⟩)
      have hcw' : ContinuousWithinAt g₁ (Ω ∩ {y : ℝ × ℝ | y.1 < 0}) p :=
        hcw.mono fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      exact hcw'.mono_of_mem_nhdsWithin hmem
    · exact ((hg₁_plus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.ge⟩).congr hg₁_eq_plus
          (hg₁_eq_plus ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.ge⟩)).union
        ((hg₁_minus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.le⟩).congr hg₁_eq_minus
          (hg₁_eq_minus ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.le⟩))
    · have hmem : Ω ∩ {y : ℝ × ℝ | 0 < y.1} ∈
          𝓝[(Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) ∪ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0})] p := by
        rw [← hΩ_union]
        exact mem_nhdsWithin_of_mem_nhds
          ((hΩ.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds
            ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt⟩)
      have hcw : ContinuousWithinAt g₁ (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) p :=
        (hg₁_plus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt.le⟩).congr hg₁_eq_plus
          (hg₁_eq_plus ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt.le⟩)
      have hcw' : ContinuousWithinAt g₁ (Ω ∩ {y : ℝ × ℝ | 0 < y.1}) p :=
        hcw.mono fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      exact hcw'.mono_of_mem_nhdsWithin hmem
  have hg₂_cont : ContinuousOn g₂ Ω := by
    rw [hΩ_union]
    intro p hp
    have hp_Ω : p ∈ Ω := by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rcases lt_trichotomy p.1 0 with hlt | h0 | hgt
    · have hmem : Ω ∩ {y : ℝ × ℝ | y.1 < 0} ∈
          𝓝[(Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) ∪ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0})] p := by
        rw [← hΩ_union]
        exact mem_nhdsWithin_of_mem_nhds
          ((hΩ.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
            ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt⟩)
      have hcw : ContinuousWithinAt g₂ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) p :=
        (hg₂_minus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt.le⟩).congr hg₂_eq_minus
          (hg₂_eq_minus ⟨hp_Ω, Set.mem_ofPred_eq.mpr hlt.le⟩)
      have hcw' : ContinuousWithinAt g₂ (Ω ∩ {y : ℝ × ℝ | y.1 < 0}) p :=
        hcw.mono fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      exact hcw'.mono_of_mem_nhdsWithin hmem
    · exact ((hg₂_plus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.ge⟩).congr hg₂_eq_plus
          (hg₂_eq_plus ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.ge⟩)).union
        ((hg₂_minus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.le⟩).congr hg₂_eq_minus
          (hg₂_eq_minus ⟨hp_Ω, Set.mem_ofPred_eq.mpr h0.le⟩))
    · have hmem : Ω ∩ {y : ℝ × ℝ | 0 < y.1} ∈
          𝓝[(Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) ∪ (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0})] p := by
        rw [← hΩ_union]
        exact mem_nhdsWithin_of_mem_nhds
          ((hΩ.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds
            ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt⟩)
      have hcw : ContinuousWithinAt g₂ (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) p :=
        (hg₂_plus p ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt.le⟩).congr hg₂_eq_plus
          (hg₂_eq_plus ⟨hp_Ω, Set.mem_ofPred_eq.mpr hgt.le⟩)
      have hcw' : ContinuousWithinAt g₂ (Ω ∩ {y : ℝ × ℝ | 0 < y.1}) p :=
        hcw.mono fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      exact hcw'.mono_of_mem_nhdsWithin hmem
  have hfd : ∀ p ∈ Ω, HasFDerivAt u
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    rcases lt_trichotomy p.1 0 with hlt | h0 | hgt
    · have hU : IsOpen (Ω ∩ {y : ℝ × ℝ | y.1 < 0}) :=
        hΩ.inter (isOpen_lt continuous_fst continuous_const)
      have hsub : Ω ∩ {y : ℝ × ℝ | y.1 < 0} ⊆ Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0} :=
        fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      have hfdw := ((hd_minus p hp hlt.le).mono hsub).hasFDerivAt
        (hU.mem_nhds ⟨hp, Set.mem_ofPred_eq.mpr hlt⟩)
      have hev : u =ᶠ[𝓝 p] uMinus :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hp, Set.mem_ofPred_eq.mpr hlt⟩)
          fun y hy ↦ hu_minus y hy.1 (Set.mem_ofPred_eq.mp hy.2).le
      have heq_L : g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ =
          g₁Minus p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            g₂Minus p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rw [hg₁_eq_minus ⟨hp, Set.mem_ofPred_eq.mpr hlt.le⟩,
          hg₂_eq_minus ⟨hp, Set.mem_ofPred_eq.mpr hlt.le⟩]
      rw [heq_L]
      exact hfdw.congr_of_eventuallyEq hev
    · have hU : Ω ∈ 𝓝 p := hΩ.mem_nhds hp
      have hplus_nhds : Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1} ∈ 𝓝[{y : ℝ × ℝ | 0 ≤ y.1}] p :=
        mem_nhdsWithin.mpr ⟨Ω, hΩ, hp, fun y hy ↦ ⟨hy.1, hy.2⟩⟩
      have hminus_nhds : Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0} ∈ 𝓝[{y : ℝ × ℝ | y.1 ≤ 0}] p :=
        mem_nhdsWithin.mpr ⟨Ω, hΩ, hp, fun y hy ↦ ⟨hy.1, hy.2⟩⟩
      have hu_plus_nhds : ∀ᶠ q in 𝓝[{y : ℝ × ℝ | 0 ≤ y.1}] p, u q = uPlus q :=
        Filter.eventually_of_mem hplus_nhds fun q hq ↦ hu_plus q hq.1 (Set.mem_ofPred_eq.mp hq.2)
      have hu_minus_nhds : ∀ᶠ q in 𝓝[{y : ℝ × ℝ | y.1 ≤ 0}] p, u q = uMinus q :=
        Filter.eventually_of_mem hminus_nhds fun q hq ↦ hu_minus q hq.1 (Set.mem_ofPred_eq.mp hq.2)
      have hdp : HasFDerivWithinAt uPlus
          (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          {y : ℝ × ℝ | 0 ≤ y.1} p := by
        rw [hg₁_eq_plus ⟨hp, Set.mem_ofPred_eq.mpr h0.ge⟩,
          hg₂_eq_plus ⟨hp, Set.mem_ofPred_eq.mpr h0.ge⟩]
        exact (hd_plus p hp h0.ge).mono_of_mem_nhdsWithin hplus_nhds
      have hdm : HasFDerivWithinAt uMinus
          (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          {y : ℝ × ℝ | y.1 ≤ 0} p := by
        rw [hg₁_eq_minus ⟨hp, Set.mem_ofPred_eq.mpr h0.le⟩,
          hg₂_eq_minus ⟨hp, Set.mem_ofPred_eq.mpr h0.le⟩]
        exact (hd_minus p hp h0.le).mono_of_mem_nhdsWithin hminus_nhds
      exact hasFDerivAt_piecewise_fst_zero h0 hu_plus_nhds hu_minus_nhds hdp hdm
    · have hU : IsOpen (Ω ∩ {y : ℝ × ℝ | 0 < y.1}) :=
        hΩ.inter (isOpen_lt continuous_const continuous_fst)
      have hsub : Ω ∩ {y : ℝ × ℝ | 0 < y.1} ⊆ Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1} :=
        fun y hy ↦ ⟨hy.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy.2))⟩
      have hfdw := ((hd_plus p hp hgt.le).mono hsub).hasFDerivAt
        (hU.mem_nhds ⟨hp, Set.mem_ofPred_eq.mpr hgt⟩)
      have hev : u =ᶠ[𝓝 p] uPlus :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hp, Set.mem_ofPred_eq.mpr hgt⟩)
          fun y hy ↦ hu_plus y hy.1 (Set.mem_ofPred_eq.mp hy.2).le
      have heq_L : g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ =
          g₁Plus p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            g₂Plus p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rw [hg₁_eq_plus ⟨hp, Set.mem_ofPred_eq.mpr hgt.le⟩,
          hg₂_eq_plus ⟨hp, Set.mem_ofPred_eq.mpr hgt.le⟩]
      rw [heq_L]
      exact hfdw.congr_of_eventuallyEq hev
  have hu_c1 : ContDiffOn ℝ 1 u Ω := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [WithTop.coe_zero, contDiffOn_zero]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω :=
      (hg₁_cont.smul continuousOn_const).add (hg₂_cont.smul continuousOn_const)
    exact hcont.congr fun p hp ↦ (hfd p hp).fderiv
  refine ⟨hu_c1, fun p hp hp_nonneg ↦ ?_, fun p hp hp_nonpos ↦ ?_⟩
  · have hp1 : partialX₁ u p = g₁ p := by rw [partialX₁_apply, (hfd p hp).fderiv]; simp
    have hp2 : partialX₂ u p = g₂ p := by rw [partialX₂_apply, (hfd p hp).fderiv]; simp
    exact ⟨hp1.trans (hg₁_eq_plus ⟨hp, hp_nonneg⟩), hp2.trans (hg₂_eq_plus ⟨hp, hp_nonneg⟩)⟩
  · have hp1 : partialX₁ u p = g₁ p := by rw [partialX₁_apply, (hfd p hp).fderiv]; simp
    have hp2 : partialX₂ u p = g₂ p := by rw [partialX₂_apply, (hfd p hp).fderiv]; simp
    exact ⟨hp1.trans (hg₁_eq_minus ⟨hp, hp_nonpos⟩), hp2.trans (hg₂_eq_minus ⟨hp, hp_nonpos⟩)⟩

/-- Piecewise `C²` gluing across `{y | y.1 = 0}` on an open set `Ω`. -/
theorem contDiffOn_two_piecewise_fst_zero
    {u uPlus uMinus g₁Plus g₂Plus g₁Minus g₂Minus : ℝ × ℝ → ℝ}
    {h₁₁Plus h₁₂Plus h₂₁Plus h₂₂Plus h₁₁Minus h₁₂Minus h₂₁Minus h₂₂Minus : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hu_plus : ∀ q ∈ Ω, 0 ≤ q.1 → u q = uPlus q)
    (hu_minus : ∀ q ∈ Ω, q.1 ≤ 0 → u q = uMinus q)
    (hd_plus : ∀ q ∈ Ω, 0 ≤ q.1 → HasFDerivWithinAt uPlus
      (g₁Plus q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂Plus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) q)
    (hd_minus : ∀ q ∈ Ω, q.1 ≤ 0 → HasFDerivWithinAt uMinus
      (g₁Minus q • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂Minus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) q)
    (hd1_plus : ∀ q ∈ Ω, 0 ≤ q.1 → HasFDerivWithinAt g₁Plus
      (h₁₁Plus q • ContinuousLinearMap.fst ℝ ℝ ℝ + h₁₂Plus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) q)
    (hd2_plus : ∀ q ∈ Ω, 0 ≤ q.1 → HasFDerivWithinAt g₂Plus
      (h₂₁Plus q • ContinuousLinearMap.fst ℝ ℝ ℝ + h₂₂Plus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) q)
    (hd1_minus : ∀ q ∈ Ω, q.1 ≤ 0 → HasFDerivWithinAt g₁Minus
      (h₁₁Minus q • ContinuousLinearMap.fst ℝ ℝ ℝ + h₁₂Minus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) q)
    (hd2_minus : ∀ q ∈ Ω, q.1 ≤ 0 → HasFDerivWithinAt g₂Minus
      (h₂₁Minus q • ContinuousLinearMap.fst ℝ ℝ ℝ + h₂₂Minus q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) q)
    (hc11_plus : ContinuousOn h₁₁Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hc12_plus : ContinuousOn h₁₂Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hc21_plus : ContinuousOn h₂₁Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hc22_plus : ContinuousOn h₂₂Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}))
    (hc11_minus : ContinuousOn h₁₁Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hc12_minus : ContinuousOn h₁₂Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hc21_minus : ContinuousOn h₂₁Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hc22_minus : ContinuousOn h₂₂Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}))
    (hmatch₁ : ∀ q ∈ Ω, q.1 = 0 → g₁Plus q = g₁Minus q)
    (hmatch₂ : ∀ q ∈ Ω, q.1 = 0 → g₂Plus q = g₂Minus q)
    (hmatch₁₁ : ∀ q ∈ Ω, q.1 = 0 → h₁₁Plus q = h₁₁Minus q)
    (hmatch₁₂ : ∀ q ∈ Ω, q.1 = 0 → h₁₂Plus q = h₁₂Minus q)
    (hmatch₂₁ : ∀ q ∈ Ω, q.1 = 0 → h₂₁Plus q = h₂₁Minus q)
    (hmatch₂₂ : ∀ q ∈ Ω, q.1 = 0 → h₂₂Plus q = h₂₂Minus q) :
    ContDiffOn ℝ 2 u Ω := by
  have hg₁_plus : ContinuousOn g₁Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) := fun q hq ↦
    (hd1_plus q hq.1 hq.2).continuousWithinAt
  have hg₂_plus : ContinuousOn g₂Plus (Ω ∩ {y : ℝ × ℝ | 0 ≤ y.1}) := fun q hq ↦
    (hd2_plus q hq.1 hq.2).continuousWithinAt
  have hg₁_minus : ContinuousOn g₁Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) := fun q hq ↦
    (hd1_minus q hq.1 hq.2).continuousWithinAt
  have hg₂_minus : ContinuousOn g₂Minus (Ω ∩ {y : ℝ × ℝ | y.1 ≤ 0}) := fun q hq ↦
    (hd2_minus q hq.1 hq.2).continuousWithinAt
  obtain ⟨hu_c1, hp_plus, hp_minus⟩ := contDiffOn_one_piecewise_fst_zero hΩ hu_plus hu_minus
    hd_plus hd_minus hg₁_plus hg₂_plus hg₁_minus hg₂_minus hmatch₁ hmatch₂
  obtain ⟨hu₁_c1, _, _⟩ := contDiffOn_one_piecewise_fst_zero hΩ
    (fun q hq h ↦ (hp_plus q hq h).1) (fun q hq h ↦ (hp_minus q hq h).1)
    hd1_plus hd1_minus hc11_plus hc12_plus hc11_minus hc12_minus hmatch₁₁ hmatch₁₂
  obtain ⟨hu₂_c1, _, _⟩ := contDiffOn_one_piecewise_fst_zero hΩ
    (fun q hq h ↦ (hp_plus q hq h).2) (fun q hq h ↦ (hp_minus q hq h).2)
    hd2_plus hd2_minus hc21_plus hc22_plus hc21_minus hc22_minus hmatch₂₁ hmatch₂₂
  exact contDiffOn_two_of_slice_partials hΩ hu_c1 hu₁_c1 hu₂_c1

end PiecewiseGluing

/-! ### Uniform convergence and M-test series differentiation on convex domains -/

section UniformSeries

/-- Uniform limit of Fréchet derivatives on a convex set `s` (without requiring openness of `s`):
if `f n` has `HasFDerivWithinAt` `f' n x` on `s`, `f n x → g x` pointwise on `s`, and
`f' n → g'` uniformly on `s`, then `HasFDerivWithinAt g (g' x₀) s x₀` for all `x₀ ∈ s`. -/
theorem convex_hasFDerivWithinAt_of_tendstoUniformlyOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E → F} {f' : ℕ → E → (E →L[ℝ] F)} {g : E → F} {g' : E → (E →L[ℝ] F)}
    {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (f n) (f' n x) s x)
    (hlim_f : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hlim_f' : TendstoUniformlyOn f' g' atTop s)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    HasFDerivWithinAt g (g' x₀) s x₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim_f' (c / 8)
    (by positivity))
  have hdiff_bound : ∀ m ≥ N₀, ∀ z ∈ s, ‖f' m z - f' N₀ z‖ ≤ c / 4 := by
    intro m hm z hz
    have h1 := (hN₀ m hm z hz).le
    have h2 := (hN₀ N₀ le_rfl z hz).le
    calc ‖f' m z - f' N₀ z‖ = dist (f' m z) (f' N₀ z) := (dist_eq_norm _ _).symm
      _ ≤ dist (g' z) (f' m z) + dist (g' z) (f' N₀ z) := dist_triangle_left _ _ _
      _ ≤ c / 8 + c / 8 := add_le_add h1 h2
      _ = c / 4 := by ring
  have hrest_bound : ∀ x ∈ s,
      ‖((g x - g x₀) - (f N₀ x - f N₀ x₀)) - (g' x₀ - f' N₀ x₀) (x - x₀)‖ ≤
        (c / 2) * ‖x - x₀‖ := by
    intro x hx
    let γ : ℝ → E := fun t ↦ x₀ + t • (x - x₀)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ hs.add_smul_sub_mem hx₀ hx ht
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - x₀) t := fun t ↦ by
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id' t).smul_const (x - x₀))
    have h_mvt : ∀ m ≥ N₀,
        ‖((f m x - f m x₀) - (f N₀ x - f N₀ x₀)) - (f' m x₀ - f' N₀ x₀) (x - x₀)‖ ≤
          (c / 2) * ‖x - x₀‖ := by
      intro m hm
      let φ : ℝ → F := fun t ↦ (f m (γ t) - f N₀ (γ t)) - (f' m x₀ - f' N₀ x₀) (γ t)
      have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
          ((f' m (γ t) - f' N₀ (γ t) - (f' m x₀ - f' N₀ x₀)) (x - x₀)) (Icc (0 : ℝ) 1) t := by
        intro t ht
        have hfd : HasFDerivWithinAt
            (fun y ↦ (f m y - f N₀ y) - (f' m x₀ - f' N₀ x₀) y)
            (f' m (γ t) - f' N₀ (γ t) - (f' m x₀ - f' N₀ x₀)) s (γ t) :=
          ((hf m (γ t) (hγ_mem t ht)).sub (hf N₀ (γ t) (hγ_mem t ht))).sub
            (f' m x₀ - f' N₀ x₀).hasFDerivWithinAt
        exact hfd.comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt hγ_mem
      have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(f' m (γ t) - f' N₀ (γ t) - (f' m x₀ - f' N₀ x₀)) (x - x₀)‖ ≤
            (c / 2) * ‖x - x₀‖ := by
        intro t ht
        calc ‖(f' m (γ t) - f' N₀ (γ t) - (f' m x₀ - f' N₀ x₀)) (x - x₀)‖
            ≤ ‖f' m (γ t) - f' N₀ (γ t) - (f' m x₀ - f' N₀ x₀)‖ * ‖x - x₀‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖f' m (γ t) - f' N₀ (γ t)‖ + ‖f' m x₀ - f' N₀ x₀‖) * ‖x - x₀‖ :=
                mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ (c / 4 + c / 4) * ‖x - x₀‖ :=
                mul_le_mul_of_nonneg_right
                  (add_le_add (hdiff_bound m hm (γ t) (hγ_mem t ht))
                    (hdiff_bound m hm x₀ hx₀)) (norm_nonneg _)
          _ = (c / 2) * ‖x - x₀‖ := by ring
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_deriv hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hφ0 : φ 0 = (f m x₀ - f N₀ x₀) - (f' m x₀ - f' N₀ x₀) x₀ := by simp [φ, γ]
      have hφ1 : φ 1 = (f m x - f N₀ x) - (f' m x₀ - f' N₀ x₀) x := by simp [φ, γ]
      rw [hφ1, hφ0, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0),
        sub_zero, mul_one] at hmvt
      have halg : (f m x - f N₀ x - (f' m x₀ - f' N₀ x₀) x) -
            (f m x₀ - f N₀ x₀ - (f' m x₀ - f' N₀ x₀) x₀) =
          (f m x - f m x₀ - (f N₀ x - f N₀ x₀)) - (f' m x₀ - f' N₀ x₀) (x - x₀) := by
        rw [map_sub]
        abel
      rwa [halg] at hmvt
    have h_lim_LHS : Tendsto (fun m ↦
          ‖((f m x - f m x₀) - (f N₀ x - f N₀ x₀)) - (f' m x₀ - f' N₀ x₀) (x - x₀)‖)
        atTop (𝓝 ‖((g x - g x₀) - (f N₀ x - f N₀ x₀)) - (g' x₀ - f' N₀ x₀) (x - x₀)‖) := by
      have hf'_lim : Tendsto (fun m ↦ f' m x₀) atTop (𝓝 (g' x₀)) :=
        hlim_f'.tendsto_at hx₀
      have h_eval : Tendsto (fun m ↦ (f' m x₀ - f' N₀ x₀) (x - x₀)) atTop
          (𝓝 ((g' x₀ - f' N₀ x₀) (x - x₀))) :=
        ((ContinuousLinearMap.apply ℝ F (x - x₀)).continuous.tendsto _).comp
          (hf'_lim.sub tendsto_const_nhds)
      exact ((((hlim_f x hx).sub (hlim_f x₀ hx₀)).sub tendsto_const_nhds).sub h_eval).norm
    exact le_of_tendsto h_lim_LHS (eventually_atTop.mpr ⟨N₀, h_mvt⟩)
  have hN₀_fd := Asymptotics.isLittleO_iff.mp
    ((hasFDerivWithinAt_iff_isLittleO.mp (hf N₀ x₀ hx₀))) (half_pos hc)
  filter_upwards [self_mem_nhdsWithin, hN₀_fd] with x hx hN₀x
  have hsplit : g x - g x₀ - g' x₀ (x - x₀) =
      (((g x - g x₀) - (f N₀ x - f N₀ x₀)) - (g' x₀ - f' N₀ x₀) (x - x₀)) +
        (f N₀ x - f N₀ x₀ - f' N₀ x₀ (x - x₀)) := by
    rw [sub_apply]
    abel
  rw [hsplit]
  calc ‖(((g x - g x₀) - (f N₀ x - f N₀ x₀)) - (g' x₀ - f' N₀ x₀) (x - x₀)) +
        (f N₀ x - f N₀ x₀ - f' N₀ x₀ (x - x₀))‖
      ≤ ‖((g x - g x₀) - (f N₀ x - f N₀ x₀)) - (g' x₀ - f' N₀ x₀) (x - x₀)‖ +
          ‖f N₀ x - f N₀ x₀ - f' N₀ x₀ (x - x₀)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖x - x₀‖ + (c / 2) * ‖x - x₀‖ := add_le_add (hrest_bound x hx) hN₀x
    _ = c * ‖x - x₀‖ := by ring

/-- M-test termwise Fréchet differentiation of `∑' n, f n` on a convex set `s`. -/
theorem convex_hasFDerivWithinAt_tsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℕ → E → F} {f' : ℕ → E → (E →L[ℝ] F)} {v : ℕ → ℝ}
    {s : Set E} (hs : Convex ℝ s) (hv : Summable v)
    (hf : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (f n) (f' n x) s x)
    (hf_sum : ∀ x ∈ s, Summable fun n ↦ f n x)
    (hbound : ∀ n : ℕ, ∀ x ∈ s, ‖f' n x‖ ≤ v n)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    HasFDerivWithinAt (fun x ↦ ∑' n : ℕ, f n x) (∑' n : ℕ, f' n x₀) s x₀ := by
  refine convex_hasFDerivWithinAt_of_tendstoUniformlyOn hs
    (f := fun N x ↦ ∑ n ∈ Finset.range N, f n x)
    (f' := fun N x ↦ ∑ n ∈ Finset.range N, f' n x)
    (fun N x hx ↦ HasFDerivWithinAt.fun_sum fun n _ ↦ hf n x hx)
    (fun x hx ↦ (hf_sum x hx).hasSum.tendsto_sum_nat)
    (tendstoUniformlyOn_tsum_nat hv hbound) hx₀

/-- M-test `ContDiffOn ℝ 1` regularity for `∑' n, f n` on a convex set `s` with `UniqueDiffOn`. -/
theorem convex_contDiffOn_one_tsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℕ → E → F} {f' : ℕ → E → (E →L[ℝ] F)} {v : ℕ → ℝ}
    {s : Set E} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hv : Summable v)
    (hf : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (f n) (f' n x) s x)
    (hf'_cont : ∀ n : ℕ, ContinuousOn (f' n) s)
    (hf_sum : ∀ x ∈ s, Summable fun n ↦ f n x)
    (hbound : ∀ n : ℕ, ∀ x ∈ s, ‖f' n x‖ ≤ v n) :
    ContDiffOn ℝ 1 (fun x ↦ ∑' n : ℕ, f n x) s := by
  have hfd : ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ ∑' n : ℕ, f n y) (∑' n : ℕ, f' n x) s x :=
    fun x hx ↦ convex_hasFDerivWithinAt_tsum hs hv hf hf_sum hbound hx
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hsu]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun x ↦ ∑' n : ℕ, f' n x) s :=
    continuousOn_tsum hf'_cont hv hbound
  exact hcont.congr fun x hx ↦ (hfd x hx).fderivWithin (hsu x hx)

/-- M-test `ContDiffOn ℝ 2` regularity for `∑' n, f n : ℝ × ℝ → ℝ` on a convex set `s` with
`UniqueDiffOn`, given `C¹` M-test bounds on the termwise coordinate derivatives `g₁ n, g₂ n`. -/
theorem convex_contDiffOn_two_tsum {f g₁ g₂ : ℕ → ℝ × ℝ → ℝ}
    {g₁' g₂' : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} {v₁ v₂ w₁ w₂ : ℕ → ℝ}
    {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hv₁ : Summable v₁) (hv₂ : Summable v₂) (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (hf : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (f n)
      (g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ) s x)
    (hg₁ : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (g₁ n) (g₁' n x) s x)
    (hg₂ : ∀ n : ℕ, ∀ x ∈ s, HasFDerivWithinAt (g₂ n) (g₂' n x) s x)
    (hg₁'_cont : ∀ n : ℕ, ContinuousOn (g₁' n) s)
    (hg₂'_cont : ∀ n : ℕ, ContinuousOn (g₂' n) s)
    (hf_sum : ∀ x ∈ s, Summable fun n ↦ f n x)
    (hb₁ : ∀ n : ℕ, ∀ x ∈ s, ‖g₁ n x‖ ≤ v₁ n)
    (hb₂ : ∀ n : ℕ, ∀ x ∈ s, ‖g₂ n x‖ ≤ v₂ n)
    (hbw₁ : ∀ n : ℕ, ∀ x ∈ s, ‖g₁' n x‖ ≤ w₁ n)
    (hbw₂ : ∀ n : ℕ, ∀ x ∈ s, ‖g₂' n x‖ ≤ w₂ n) :
    ContDiffOn ℝ 2 (fun x ↦ ∑' n : ℕ, f n x) s ∧
      ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ ∑' n : ℕ, f n y)
        ((∑' n : ℕ, g₁ n x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∑' n : ℕ, g₂ n x) • ContinuousLinearMap.snd ℝ ℝ ℝ) s x := by
  let v : ℕ → ℝ := fun n ↦ v₁ n * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    v₂ n * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hv : Summable v :=
    (hv₁.mul_right _).add (hv₂.mul_right _)
  have hbound : ∀ n : ℕ, ∀ x ∈ s,
      ‖g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        v n := fun n x hx ↦ by
    calc ‖g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ ‖g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ = ‖g₁ n x‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖g₂ n x‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ v₁ n * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + v₂ n * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hb₁ n x hx) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hb₂ n x hx) (norm_nonneg _))
  have hfd_raw : ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ ∑' n : ℕ, f n y)
      (∑' n : ℕ, (g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ)) s x :=
    fun x hx ↦ convex_hasFDerivWithinAt_tsum hs hv hf hf_sum hbound hx
  have hfd : ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ ∑' n : ℕ, f n y)
      ((∑' n : ℕ, g₁ n x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' n : ℕ, g₂ n x) • ContinuousLinearMap.snd ℝ ℝ ℝ) s x := by
    intro x hx
    have hs₁ : Summable fun n : ℕ ↦ g₁ n x := Summable.of_norm_bounded hv₁ fun n ↦ hb₁ n x hx
    have hs₂ : Summable fun n : ℕ ↦ g₂ n x := Summable.of_norm_bounded hv₂ fun n ↦ hb₂ n x hx
    have hs₁L : Summable fun n : ℕ ↦ g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      hs₁.smul_const _
    have hs₂L : Summable fun n : ℕ ↦ g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      hs₂.smul_const _
    have hsum_eq : (∑' n : ℕ, (g₁ n x • ContinuousLinearMap.fst ℝ ℝ ℝ +
          g₂ n x • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (∑' n : ℕ, g₁ n x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∑' n : ℕ, g₂ n x) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      rw [Summable.tsum_add hs₁L hs₂L, hs₁.tsum_smul_const, hs₂.tsum_smul_const]
    simpa only [hsum_eq] using hfd_raw x hx
  have hc₁ : ContDiffOn ℝ 1 (fun x ↦ ∑' n : ℕ, g₁ n x) s :=
    convex_contDiffOn_one_tsum hs hsu hw₁ hg₁ hg₁'_cont
      (fun x hx ↦ Summable.of_norm_bounded hv₁ fun n ↦ hb₁ n x hx) hbw₁
  have hc₂ : ContDiffOn ℝ 1 (fun x ↦ ∑' n : ℕ, g₂ n x) s :=
    convex_contDiffOn_one_tsum hs hsu hw₂ hg₂ hg₂'_cont
      (fun x hx ↦ Summable.of_norm_bounded hv₂ fun n ↦ hb₂ n x hx) hbw₂
  exact ⟨contDiffOn_two_of_fderivWithin_partials hsu hfd hc₁ hc₂, hfd⟩

end UniformSeries

end Papers.arxiv_2204_09408

end
