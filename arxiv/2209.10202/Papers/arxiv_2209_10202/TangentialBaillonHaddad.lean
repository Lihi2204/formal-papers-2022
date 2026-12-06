module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Tangential Baillon–Haddad Cocoercivity on Closed Convex Sets

Auxiliary module for `Papers.arxiv_2209_10202.PerturbedAndOptimization`, establishing that if
`φ : H → ℝ` is convex on a nonempty convex subset `Q ⊆ H` and admits a gradient `gradφ` on `Q`
that is `L`-Lipschitz on `Q` (`L > 0`), then for any `q₀ ∈ Q` the tangentially projected gradient
`x ↦ V.starProjection (gradφ x)` onto
`V = (Submodule.span ℝ ((fun x ↦ x - q₀) '' Q)).topologicalClosure`
is `(1 / L)`-cocoercive on `Q`.
-/

public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

private lemma cocoercive_of_symm_pos_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) {L : ℝ} (hL : 0 < L)
    (hsymm : ∀ u v : E, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hnonneg : ∀ u : E, 0 ≤ ⟪T u, u⟫_ℝ)
    (hle : ∀ u : E, ⟪T u, u⟫_ℝ ≤ L * ‖u‖ ^ 2)
    (w : E) : ‖T w‖ ^ 2 ≤ L * ⟪T w, w⟫_ℝ := by
  let v := T w
  have hvw : ⟪v, w⟫_ℝ = ⟪T w, w⟫_ℝ := rfl
  have hTv_w : ⟪T v, w⟫_ℝ = ‖v‖ ^ 2 := by
    rw [hsymm, real_inner_self_eq_norm_sq]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪T w, w⟫_ℝ - 2 * t * ‖v‖ ^ 2 + ⟪T v, v⟫_ℝ := by
    intro t
    have h0 := hnonneg (t • w - v)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hTv_w, hvw, real_inner_self_eq_norm_sq] at h0
    simp only [starRingEnd_apply, star_trivial] at h0
    linarith
  by_cases hv0 : ‖v‖ = 0
  · have hpos := hnonneg w; rw [hv0]; nlinarith
  · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_iff.mpr hv0
    have hTw_pos : 0 < ⟪T w, w⟫_ℝ := by
      refine lt_of_le_of_ne (hnonneg w) ?_
      intro heq
      have hq := hquad ((⟪T v, v⟫_ℝ + 1) / (2 * ‖v‖ ^ 2))
      rw [← heq] at hq
      have hcancel :
          2 * ((⟪T v, v⟫_ℝ + 1) / (2 * ‖v‖ ^ 2)) * ‖v‖ ^ 2 = ⟪T v, v⟫_ℝ + 1 := by
        field_simp [hv_pos.ne']
      linarith
    have hq := hquad (‖v‖ ^ 2 / ⟪T w, w⟫_ℝ)
    have h1 : (‖v‖ ^ 2 / ⟪T w, w⟫_ℝ) ^ 2 * ⟪T w, w⟫_ℝ -
        2 * (‖v‖ ^ 2 / ⟪T w, w⟫_ℝ) * ‖v‖ ^ 2 + ⟪T v, v⟫_ℝ =
        -(‖v‖ ^ 4 / ⟪T w, w⟫_ℝ) + ⟪T v, v⟫_ℝ := by
      field_simp [hTw_pos.ne']; ring
    rw [h1] at hq
    have hdiv : ‖v‖ ^ 4 / ⟪T w, w⟫_ℝ ≤ ⟪T v, v⟫_ℝ := by linarith
    have hmul : ‖v‖ ^ 4 ≤ ⟪T w, w⟫_ℝ * ⟪T v, v⟫_ℝ := by
      rw [mul_comm]; exact (div_le_iff₀ hTw_pos).mp hdiv
    have hbound : ⟪T w, w⟫_ℝ * ⟪T v, v⟫_ℝ ≤ ⟪T w, w⟫_ℝ * (L * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hle v) hTw_pos.le
    have h4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ (L * ⟪T w, w⟫_ℝ) * ‖v‖ ^ 2 := by
      calc ‖v‖ ^ 2 * ‖v‖ ^ 2 = ‖v‖ ^ 4 := by ring
        _ ≤ ⟪T w, w⟫_ℝ * (L * ‖v‖ ^ 2) := hmul.trans hbound
        _ = (L * ⟪T w, w⟫_ℝ) * ‖v‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h4 hv_pos

private lemma cocoercive_of_c2_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {ψ : E → ℝ} {g : E → E} {H_map : E → E →L[ℝ] E}
    (hψ_conv : ConvexOn ℝ V ψ)
    (hψ_grad : ∀ z ∈ V, HasGradientAt ψ (g z) z)
    (hg_deriv : ∀ z ∈ V, HasFDerivAt g (H_map z) z)
    (hH_cont : ContinuousOn H_map V)
    {L : ℝ} (hL : 0 < L) (hg_lip : ∀ z₁ ∈ V, ∀ z₂ ∈ V, ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖)
    {a b : E} (ha : a ∈ V) (hb : b ∈ V) :
    ‖g b - g a‖ ^ 2 ≤ L * ⟪g b - g a, b - a⟫_ℝ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (b - a) ∈ V := fun t ht ↦ by
    have hmem := hV_conv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • a + t • b = a + t • (b - a) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rwa [heq] at hmem
  have hH_symm : ∀ z ∈ V, ∀ u v : E, ⟪H_map z u, v⟫_ℝ = ⟪u, H_map z v⟫_ℝ := by
    intro z hz u v
    have hfd_nhds : ∀ᶠ y in 𝓝 z, HasFDerivAt ψ (innerSL ℝ (g y)) y := by
      filter_upwards [hV_open.mem_nhds hz] with y hy
      exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hψ_grad y hy)
    have hfg_deriv : HasFDerivAt (fun y ↦ innerSL ℝ (g y))
        ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp (H_map z)) z :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).hasFDerivAt.comp z (hg_deriv z hz)
    have hs := second_derivative_symmetric_of_eventually_of_real hfd_nhds hfg_deriv u v
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using hs
  have hH_nonneg : ∀ z ∈ V, ∀ u : E, 0 ≤ ⟪H_map z u, u⟫_ℝ := by
    intro z hz u
    have hmono := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt hV_conv hψ_grad).mp hψ_conv
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • u ∈ V := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z + t • u) 0 := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • u ∈ V :=
        hcont.preimage_mem_nhds (by simpa using hV_open.mem_nhds hz)
      exact hev.filter_mono nhdsWithin_le_nhds
    have hnonneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪t⁻¹ • (g (z + t • u) - g z), u⟫_ℝ := by
      filter_upwards [hnear, self_mem_nhdsWithin] with t htV ht_pos
      have htp : 0 < t := ht_pos
      have hm := hmono z hz (z + t • u) htV
      rw [add_sub_cancel_left] at hm
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have : ⟪g (z + t • u) - g z, t • u⟫_ℝ = t * ⟪g (z + t • u) - g z, u⟫_ℝ := by
        rw [inner_smul_right]
      rw [this] at hm
      have h1 : 0 ≤ ⟪g (z + t • u) - g z, u⟫_ℝ := nonneg_of_mul_nonneg_right hm htp
      exact mul_nonneg (inv_nonneg.mpr htp.le) h1
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ g (z + t • u)) (H_map z u) 0 := by
      have hp : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
      have hg0 : HasFDerivAt g (H_map z) (z + (0 : ℝ) • u) := by
        simpa using hg_deriv z hz
      exact hg0.comp_hasDerivAt 0 hp
    have htend : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (g (z + t • u) - g z), u⟫_ℝ) (𝓝[>] 0)
        (𝓝 ⟪H_map z u, u⟫_ℝ) := by
      have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (z + t • u) - g z)) (𝓝[>] 0)
          (𝓝 (H_map z u)) := by
        have hslope : Tendsto (fun t : ℝ ↦ slope (fun t ↦ g (z + t • u)) 0 t) (𝓝[>] 0)
            (𝓝 (H_map z u)) :=
          (hasDerivAt_iff_tendsto_slope.mp hderiv1).mono_left
            (nhdsWithin_mono (s := Set.Ioi (0 : ℝ)) 0 fun _ ht ↦ ne_of_gt ht)
        simpa [slope_def_module, vsub_eq_sub, sub_zero] using hslope
      exact h1.inner tendsto_const_nhds
    exact ge_of_tendsto htend hnonneg_ev
  have hH_le : ∀ z ∈ V, ∀ u : E, ⟪H_map z u, u⟫_ℝ ≤ L * ‖u‖ ^ 2 := by
    intro z hz u
    have hnorm : ‖H_map z u‖ ≤ L * ‖u‖ := by
      have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • u ∈ V := by
        have hcont : ContinuousAt (fun t : ℝ ↦ z + t • u) 0 := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • u ∈ V :=
          hcont.preimage_mem_nhds (by simpa using hV_open.mem_nhds hz)
        exact hev.filter_mono nhdsWithin_le_nhds
      have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (g (z + t • u) - g z)‖ ≤ L * ‖u‖ := by
        filter_upwards [hnear, self_mem_nhdsWithin] with t htV ht_pos
        have htp : 0 < t := ht_pos
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htp.le)]
        have hl := hg_lip (z + t • u) htV z hz
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le] at hl
        calc t⁻¹ * ‖g (z + t • u) - g z‖
            ≤ t⁻¹ * (L * (t * ‖u‖)) :=
              mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr htp.le)
          _ = L * ‖u‖ := by field_simp [htp.ne']
      have hderiv1 : HasDerivAt (fun t : ℝ ↦ g (z + t • u)) (H_map z u) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
        have hg0 : HasFDerivAt g (H_map z) (z + (0 : ℝ) • u) := by
          simpa using hg_deriv z hz
        exact hg0.comp_hasDerivAt 0 hp
      have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (g (z + t • u) - g z)‖) (𝓝[>] 0)
          (𝓝 ‖H_map z u‖) := by
        have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (z + t • u) - g z)) (𝓝[>] 0)
            (𝓝 (H_map z u)) := by
          have hslope : Tendsto (fun t : ℝ ↦ slope (fun t ↦ g (z + t • u)) 0 t) (𝓝[>] 0)
              (𝓝 (H_map z u)) :=
            (hasDerivAt_iff_tendsto_slope.mp hderiv1).mono_left
              (nhdsWithin_mono (s := Set.Ioi (0 : ℝ)) 0 fun _ ht ↦ ne_of_gt ht)
          simpa [slope_def_module, vsub_eq_sub, sub_zero] using hslope
        exact h1.norm
      exact le_of_tendsto htend hle_ev
    calc ⟪H_map z u, u⟫_ℝ ≤ ‖H_map z u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
      _ = L * ‖u‖ ^ 2 := by ring
  have hpath_cont : ContinuousOn (fun t : ℝ ↦ H_map (a + t • (b - a))) (Set.Icc 0 1) :=
    hH_cont.comp (by fun_prop) (fun t ht ↦ hseg t ht)
  have hint_u : ∀ u : E,
      IntervalIntegrable (fun t : ℝ ↦ H_map (a + t • (b - a)) u)
        MeasureTheory.volume 0 1 := by
    intro u
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine ContinuousOn.integrableOn_Icc ?_
    exact (ContinuousLinearMap.apply ℝ E u).continuous.comp_continuousOn hpath_cont
  let T : E →ₗ[ℝ] E :=
    { toFun := fun u ↦ ∫ t in (0 : ℝ)..1, H_map (a + t • (b - a)) u
      map_add' := fun u v ↦ by
        simp only [map_add]
        exact intervalIntegral.integral_add (hint_u u) (hint_u v)
      map_smul' := fun c u ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  have hT_symm : ∀ u v : E, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
    intro u v
    have h1 : ⟪T u, v⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪H_map (a + t • (b - a)) u, v⟫_ℝ := by
      dsimp [T]
      rw [real_inner_comm]
      have hc := ((innerSL ℝ v).intervalIntegral_comp_comm (hint_u u)).symm
      simpa [innerSL_apply_apply, real_inner_comm] using hc
    have h2 : ⟪u, T v⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪u, H_map (a + t • (b - a)) v⟫_ℝ := by
      dsimp [T]
      have hc := ((innerSL ℝ u).intervalIntegral_comp_comm (hint_u v)).symm
      simpa [innerSL_apply_apply] using hc
    rw [h1, h2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hH_symm _ (hseg t ht) u v
  have hT_nonneg : ∀ u : E, 0 ≤ ⟪T u, u⟫_ℝ := by
    intro u
    have h1 : ⟪T u, u⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪H_map (a + t • (b - a)) u, u⟫_ℝ := by
      dsimp [T]
      rw [real_inner_comm]
      have hc := ((innerSL ℝ u).intervalIntegral_comp_comm (hint_u u)).symm
      simpa [innerSL_apply_apply, real_inner_comm] using hc
    rw [h1]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    exact hH_nonneg _ (hseg t ht) u
  have hT_le : ∀ u : E, ⟪T u, u⟫_ℝ ≤ L * ‖u‖ ^ 2 := by
    intro u
    have h1 : ⟪T u, u⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪H_map (a + t • (b - a)) u, u⟫_ℝ := by
      dsimp [T]
      rw [real_inner_comm]
      have hc := ((innerSL ℝ u).intervalIntegral_comp_comm (hint_u u)).symm
      simpa [innerSL_apply_apply, real_inner_comm] using hc
    rw [h1]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ⟪H_map (a + t • (b - a)) u, u⟫_ℝ)
        MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      refine ContinuousOn.integrableOn_Icc ?_
      have hcu : ContinuousOn (fun t : ℝ ↦ H_map (a + t • (b - a)) u) (Set.Icc 0 1) :=
        (ContinuousLinearMap.apply ℝ E u).continuous.comp_continuousOn hpath_cont
      exact hcu.inner continuousOn_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 intervalIntegrable_const
      fun t ht ↦ hH_le _ (hseg t ht) u
    simpa using hmono
  have hT_ba : T (b - a) = g b - g a := by
    dsimp [T]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (a + s • (b - a))) (H_map (a + t • (b - a)) (b - a)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hp : HasDerivAt (fun s : ℝ ↦ a + s • (b - a)) (b - a) t := by
        simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
      exact (hg_deriv _ (hseg t ht)).comp_hasDerivAt t hp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_u (b - a))
    simpa using hftc
  have hfinal := cocoercive_of_symm_pos_le T hL hT_symm hT_nonneg hT_le (b - a)
  rwa [hT_ba] at hfinal

private lemma cocoercive_of_open_convex_lipschitzGrad {d : ℕ}
    {U₀ : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U₀) (hU_conv : Convex ℝ U₀)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ_conv : ConvexOn ℝ U₀ ψ) (hψ_grad : ∀ z ∈ U₀, HasGradientAt ψ (g z) z)
    {L : ℝ} (hL : 0 < L)
    (hg_lip : ∀ z₁ ∈ U₀, ∀ z₂ ∈ U₀, ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖)
    {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ U₀) (hb : b ∈ U₀) :
    ‖g b - g a‖ ^ 2 ≤ L * ⟪g b - g a, b - a⟫_ℝ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ a b
  have hS_sub : S ⊆ U₀ := hU_conv.segment_subset ha hb
  have hS_comp : IsCompact S := by
    rw [show S = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Icc 0 1 from segment_eq_image ℝ a b]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    hS_comp.exists_cthickening_subset_open hU_open hS_sub
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening r₀ S
  let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.thickening (r₀ / 2) S
  have hK₁_comp : IsCompact K₁ := hS_comp.cthickening
  have hK₁_meas : MeasurableSet K₁ := Metric.isClosed_cthickening.measurableSet
  have hV_open : IsOpen V := Metric.isOpen_thickening
  have haV : a ∈ V :=
    Metric.self_subset_thickening (half_pos hr₀_pos) S (left_mem_segment ℝ a b)
  have hbV : b ∈ V :=
    Metric.self_subset_thickening (half_pos hr₀_pos) S (right_mem_segment ℝ a b)
  have hV_conv : Convex ℝ V := by
    intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
    rw [Metric.mem_thickening_iff] at hz₁ hz₂ ⊢
    obtain ⟨s₁, hs₁, hd₁⟩ := hz₁
    obtain ⟨s₂, hs₂, hd₂⟩ := hz₂
    refine ⟨c₁ • s₁ + c₂ • s₂, convex_segment a b hs₁ hs₂ hc₁ hc₂ hsum, ?_⟩
    rw [dist_eq_norm] at hd₁ hd₂ ⊢
    have hdiff : (c₁ • z₁ + c₂ • z₂) - (c₁ • s₁ + c₂ • s₂) =
        c₁ • (z₁ - s₁) + c₂ • (z₂ - s₂) := by
      simp only [smul_sub]; abel
    rw [hdiff]
    have htri : ‖c₁ • (z₁ - s₁) + c₂ • (z₂ - s₂)‖ ≤
        c₁ * ‖z₁ - s₁‖ + c₂ * ‖z₂ - s₂‖ := by
      calc ‖c₁ • (z₁ - s₁) + c₂ • (z₂ - s₂)‖
          ≤ ‖c₁ • (z₁ - s₁)‖ + ‖c₂ • (z₂ - s₂)‖ := norm_add_le _ _
        _ = c₁ * ‖z₁ - s₁‖ + c₂ * ‖z₂ - s₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    by_cases hc₁_pos : 0 < c₁
    · have hlt : c₁ * ‖z₁ - s₁‖ + c₂ * ‖z₂ - s₂‖ < c₁ * (r₀ / 2) + c₂ * (r₀ / 2) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd₁ hc₁_pos)
          (mul_le_mul_of_nonneg_left hd₂.le hc₂)
      linarith [show c₁ * (r₀ / 2) + c₂ * (r₀ / 2) = r₀ / 2 by
        linear_combination (r₀ / 2) * hsum]
    · have hc₁0 : c₁ = 0 := le_antisymm (not_lt.mp hc₁_pos) hc₁
      have hc₂1 : c₂ = 1 := by linarith
      simpa [hc₁0, hc₂1] using htri.trans_lt (by simpa [hc₁0, hc₂1] using hd₂)
  have hsub_K₁ : ∀ {r : ℝ}, r < r₀ / 2 → ∀ z ∈ V,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, z - y ∈ K₁ := by
    intro r hr z hz y hy
    rw [Metric.mem_thickening_iff] at hz
    obtain ⟨s, hs, hdzs⟩ := hz
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hd : dist (z - y) s ≤ r₀ := by
      calc dist (z - y) s ≤ dist (z - y) z + dist z s := dist_triangle _ _ _
        _ = ‖y‖ + dist z s := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        _ ≤ r + dist z s := add_le_add hy le_rfl
        _ ≤ r₀ / 2 + r₀ / 2 := add_le_add hr.le hdzs.le
        _ = r₀ := add_halves r₀
    exact Metric.mem_cthickening_iff.mpr
      ((Metric.infEDist_le_edist_of_mem hs).trans (by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd))
  have hψ_cont : ContinuousOn ψ K₁ := fun z hz ↦
    (hψ_grad z (hr₀_sub hz)).differentiableAt.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g K₁ := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    refine ⟨ε / L, div_pos hε hL, fun z' hz' hdz' ↦ ?_⟩
    rw [dist_eq_norm] at hdz' ⊢
    calc ‖g z' - g z‖ ≤ L * ‖z' - z‖ := hg_lip z' (hr₀_sub hz') z (hr₀_sub hz)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdz' hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  obtain ⟨Mg, hMg⟩ := hK₁_comp.exists_bound_of_continuousOn hg_cont
  have hstep : ∀ {r : ℝ}, 0 < r → r < r₀ / 2 →
      ∃ g_r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (‖g_r b - g_r a‖ ^ 2 ≤ L * ⟪g_r b - g_r a, b - a⟫_ℝ) ∧
        ‖g_r a - g a‖ ≤ L * r ∧ ‖g_r b - g b‖ ≤ L * r := by
    intro r hr_pos hr_lt
    let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
      ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := η.normed MeasureTheory.volume
    have hρ_nonneg : ∀ y, 0 ≤ ρ y := η.nonneg_normed
    have hρ_cont : Continuous ρ := η.continuous_normed
    have hρ_cinf : ContDiff ℝ (⊤ : ℕ∞) ρ := η.contDiff_normed
    have hρ_int : ∫ y, ρ y = 1 := η.integral_normed
    have hρ_zero_of_notMem : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r →
        ρ y = 0 := by
      intro y hy
      rw [← η.tsupport_normed_eq (μ := MeasureTheory.volume)] at hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hρ_int_ball : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y = 1 := by
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hρ_zero_of_notMem]
      exact hρ_int
    obtain ⟨Mρ, hMρ⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      |>.exists_bound_of_continuousOn hρ_cont.continuousOn
    have hMρ_all : ∀ y, ‖ρ y‖ ≤ Mρ := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      · exact hMρ y hy
      · rw [hρ_zero_of_notMem y hy, norm_zero]
        exact le_trans (norm_nonneg _) (hMρ 0 (Metric.mem_closedBall_self hr_pos.le))
    have hρ'_cont : Continuous (fderiv ℝ ρ) := hρ_cinf.continuous_fderiv (by simp)
    have hρ'_zero : ∀ y, y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + 1) →
        fderiv ℝ ρ y = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hev : ρ =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : r < ‖y‖)] with z hz
        exact hρ_zero_of_notMem z (by simp [Metric.mem_closedBall, dist_zero_right, hz])
      simpa using hev.fderiv_eq
    obtain ⟨Mρ', hMρ'⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + 1)
      |>.exists_bound_of_continuousOn hρ'_cont.continuousOn
    have hMρ'_all : ∀ y, ‖fderiv ℝ ρ y‖ ≤ Mρ' := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + 1)
      · exact hMρ' y hy
      · rw [hρ'_zero y hy, norm_zero]
        exact le_trans (norm_nonneg _) (hMρ' 0 (Metric.mem_closedBall_self (by linarith)))
    let ψ_r : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ w in K₁, ψ w * ρ (z - w)
    let g_r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ∫ w in K₁, ρ (z - w) • g w
    let H_r : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun z ↦ ∫ w in K₁, (fderiv ℝ ρ (z - w)).smulRight (g w)
    have hψ_shift : ∀ z ∈ V,
        ψ_r z = ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ψ (z - y) * ρ y := by
      intro z hz
      dsimp [ψ_r]
      rw [← MeasureTheory.integral_indicator hK₁_meas,
        ← MeasureTheory.integral_indicator measurableSet_closedBall]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (K₁.indicator fun w ↦ ψ w * ρ (z - w)) MeasureTheory.volume z]
      congr 1
      ext y
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      · have hzy : z - y ∈ K₁ := hsub_K₁ hr_lt z hz y hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hzy, sub_sub_cancel]
      · simp [Set.indicator_of_notMem hy, hρ_zero_of_notMem y hy]
    have hg_shift : ∀ z ∈ V,
        g_r z = ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y • g (z - y) := by
      intro z hz
      dsimp [g_r]
      rw [← MeasureTheory.integral_indicator hK₁_meas,
        ← MeasureTheory.integral_indicator measurableSet_closedBall]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (K₁.indicator fun w ↦ ρ (z - w) • g w) MeasureTheory.volume z]
      congr 1
      funext y
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      · have hzy : z - y ∈ K₁ := hsub_K₁ hr_lt z hz y hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hzy, sub_sub_cancel]
      · by_cases hzy : z - y ∈ K₁
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hzy, hρ_zero_of_notMem y hy]
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hzy]
    have hψ_r_int : ∀ z ∈ V, MeasureTheory.IntegrableOn
        (fun y ↦ ψ (z - y) * ρ y) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
        MeasureTheory.volume := by
      intro z hz
      refine ContinuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ?_
      have hsub_cont : ContinuousOn (fun y ↦ z - y)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by fun_prop
      exact (hψ_cont.comp hsub_cont (fun y hy ↦ hsub_K₁ hr_lt z hz y hy)).mul
        hρ_cont.continuousOn
    have hg_r_int : ∀ z ∈ V, MeasureTheory.IntegrableOn
        (fun y ↦ ρ y • g (z - y)) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
        MeasureTheory.volume := by
      intro z hz
      refine ContinuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ?_
      have hsub_cont : ContinuousOn (fun y ↦ z - y)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by fun_prop
      exact hρ_cont.continuousOn.smul
        (hg_cont.comp hsub_cont (fun y hy ↦ hsub_K₁ hr_lt z hz y hy))
    have hψ_r_conv : ConvexOn ℝ V ψ_r := by
      refine ⟨hV_conv, fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
      have hz₁₂ : c₁ • z₁ + c₂ • z₂ ∈ V := hV_conv hz₁ hz₂ hc₁ hc₂ hsum
      rw [hψ_shift _ hz₁₂, hψ_shift _ hz₁, hψ_shift _ hz₂]
      have hle_pt : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
          ψ ((c₁ • z₁ + c₂ • z₂) - y) * ρ y ≤
            c₁ * (ψ (z₁ - y) * ρ y) + c₂ * (ψ (z₂ - y) * ρ y) := fun y hy ↦ by
        have h1 : z₁ - y ∈ U₀ := hr₀_sub (hsub_K₁ hr_lt z₁ hz₁ y hy)
        have h2 : z₂ - y ∈ U₀ := hr₀_sub (hsub_K₁ hr_lt z₂ hz₂ y hy)
        have hcomb : (c₁ • z₁ + c₂ • z₂) - y = c₁ • (z₁ - y) + c₂ • (z₂ - y) := by
          have : y = c₁ • y + c₂ • y := by rw [← add_smul, hsum, one_smul]
          calc (c₁ • z₁ + c₂ • z₂) - y
              = (c₁ • z₁ + c₂ • z₂) - (c₁ • y + c₂ • y) := by rw [← this]
            _ = c₁ • (z₁ - y) + c₂ • (z₂ - y) := by simp only [smul_sub]; abel
        rw [hcomb]
        have hcv := hψ_conv.2 h1 h2 hc₁ hc₂ hsum
        dsimp only [smul_eq_mul] at hcv
        nlinarith [hρ_nonneg y]
      have hint_rhs : MeasureTheory.IntegrableOn
          (fun y ↦ c₁ * (ψ (z₁ - y) * ρ y) + c₂ * (ψ (z₂ - y) * ρ y))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) MeasureTheory.volume :=
        ((hψ_r_int z₁ hz₁).const_mul c₁).add ((hψ_r_int z₂ hz₂).const_mul c₂)
      have hmono := MeasureTheory.setIntegral_mono_on (hψ_r_int _ hz₁₂) hint_rhs
        measurableSet_closedBall hle_pt
      have hsplit : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            (c₁ * (ψ (z₁ - y) * ρ y) + c₂ * (ψ (z₂ - y) * ρ y)) =
          (c₁ * ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ψ (z₁ - y) * ρ y) +
          (c₂ * ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ψ (z₂ - y) * ρ y) := by
        rw [MeasureTheory.integral_add ((hψ_r_int z₁ hz₁).const_mul c₁)
            ((hψ_r_int z₂ hz₂).const_mul c₂),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hsplit] at hmono
      dsimp only [smul_eq_mul]
      exact hmono
    have hψ_r_grad : ∀ z ∈ V, HasGradientAt ψ_r (g_r z) z := by
      intro z₀ hz₀
      let ψ_r' : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun z ↦ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ψ (z - y) * ρ y
      have hev_eq : ψ_r =ᶠ[𝓝 z₀] ψ_r' := by
        filter_upwards [hV_open.mem_nhds hz₀] with z hz
        exact hψ_shift z hz
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_eq
      let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun z y ↦ ψ (z - y) * ρ y
      let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        fun z y ↦ ρ y • innerSL ℝ (g (z - y))
      let μ := MeasureTheory.volume.restrict
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
      have hμ_fin : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨?_⟩
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top
      have hF_meas : ∀ᶠ z in 𝓝 z₀, MeasureTheory.AEStronglyMeasurable (F z) μ := by
        filter_upwards [hV_open.mem_nhds hz₀] with z hz
        exact (hψ_r_int z hz).aestronglyMeasurable
      have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' z₀) μ := by
        have hcont : ContinuousOn (F' z₀)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
          refine hρ_cont.continuousOn.smul ?_
          refine (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).continuous.comp_continuousOn ?_
          exact hg_cont.comp (by fun_prop) (fun y hy ↦ hsub_K₁ hr_lt z₀ hz₀ y hy)
        exact hcont.aestronglyMeasurable measurableSet_closedBall
      have h_bound : ∀ᵐ y ∂μ, ∀ z ∈ V, ‖F' z y‖ ≤ Mρ * Mg := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_closedBall]
        refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
        dsimp [F']
        rw [norm_smul, innerSL_apply_norm]
        exact mul_le_mul (hMρ_all y) (hMg _ (hsub_K₁ hr_lt z hz y hy))
          (norm_nonneg _) (le_trans (norm_nonneg _) (hMρ_all y))
      have h_diff : ∀ᵐ y ∂μ, ∀ z ∈ V, HasFDerivAt (F · y) (F' z y) z := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_closedBall]
        refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
        have hzy : z - y ∈ U₀ := hr₀_sub (hsub_K₁ hr_lt z hz y hy)
        have h1 : HasFDerivAt (fun x ↦ ψ (x - y)) (innerSL ℝ (g (z - y))) z := by
          have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hψ_grad (z - y) hzy)
          convert hfd.comp z ((hasFDerivAt_id z).sub_const y) using 1
          · rfl
          · simp
        convert h1.mul_const (ρ y) using 1
      have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hV_open.mem_nhds hz₀)
        hF_meas (hψ_r_int z₀ hz₀) hF'_meas h_bound (MeasureTheory.integrable_const _) h_diff
      have hcomm : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            ρ y • innerSL ℝ (g (z₀ - y)) = innerSL ℝ (g_r z₀) := by
        rw [hg_shift z₀ hz₀]
        have hc := ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
            (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).integral_comp_comm (hg_r_int z₀ hz₀))
        simpa [map_smul] using hc
      change HasFDerivAt ψ_r' (innerSL ℝ (g_r z₀)) z₀
      simpa [ψ_r', F, F', hcomm, μ] using hfd
    have hsmulR_cont :
        Continuous fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦ p.1.smulRight p.2 :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).continuous₂
    have hg_r_deriv : ∀ z ∈ V, HasFDerivAt g_r (H_r z) z := by
      intro z₀ _
      let μ := MeasureTheory.volume.restrict K₁
      have hμ_fin : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨?_⟩
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hK₁_comp.measure_lt_top
      let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) :=
        fun z w ↦ ρ (z - w) • g w
      let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
        fun z w ↦ (fderiv ℝ ρ (z - w)).smulRight (g w)
      have hF_meas : ∀ z, MeasureTheory.AEStronglyMeasurable (F z) μ := fun z ↦ by
        have hcont : ContinuousOn (F z) K₁ :=
          (hρ_cont.comp (by fun_prop)).continuousOn.smul hg_cont
        exact hcont.aestronglyMeasurable hK₁_meas
      have hF_int : MeasureTheory.Integrable (F z₀) μ := by
        have hcont : ContinuousOn (F z₀) K₁ :=
          (hρ_cont.comp (by fun_prop)).continuousOn.smul hg_cont
        exact hcont.integrableOn_compact hK₁_comp
      have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' z₀) μ := by
        have hcont : ContinuousOn (F' z₀) K₁ :=
          hsmulR_cont.comp_continuousOn
            ((hρ'_cont.comp (continuous_const.sub continuous_id)).continuousOn.prodMk hg_cont)
        exact hcont.aestronglyMeasurable hK₁_meas
      have h_bound : ∀ᵐ w ∂μ, ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          ‖F' z w‖ ≤ Mρ' * Mg := by
        rw [MeasureTheory.ae_restrict_iff' hK₁_meas]
        refine Filter.Eventually.of_forall fun w hw z _ ↦ ?_
        dsimp [F']
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hMρ'_all (z - w)) (hMg w hw)
          (norm_nonneg _) (le_trans (norm_nonneg _) (hMρ'_all (z - w)))
      have h_diff : ∀ᵐ w ∂μ, ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          HasFDerivAt (F · w) (F' z w) z := by
        refine Filter.Eventually.of_forall fun w z _ ↦ ?_
        have hd : HasFDerivAt (fun x ↦ ρ (x - w)) (fderiv ℝ ρ (z - w)) z := by
          have h1 := ((hρ_cinf.differentiable (by simp)).differentiableAt
            (x := z - w)).hasFDerivAt
          convert h1.comp z ((hasFDerivAt_id z).sub_const w) using 1
          · rfl
          · simp
        exact hd.smul_const (g w)
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
        (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
        (MeasureTheory.integrable_const _) h_diff
    have hH_r_cont : ContinuousOn H_r V := by
      refine Continuous.continuousOn ?_
      let μ := MeasureTheory.volume.restrict K₁
      have hμ_fin : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨?_⟩
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hK₁_comp.measure_lt_top
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ ↦ Mρ' * Mg) ?_ ?_ (MeasureTheory.integrable_const _) ?_
      · intro z
        have hcont : ContinuousOn (fun w ↦ (fderiv ℝ ρ (z - w)).smulRight (g w)) K₁ :=
          hsmulR_cont.comp_continuousOn
            ((hρ'_cont.comp (continuous_const.sub continuous_id)).continuousOn.prodMk hg_cont)
        exact hcont.aestronglyMeasurable hK₁_meas
      · intro z
        rw [MeasureTheory.ae_restrict_iff' hK₁_meas]
        refine Filter.Eventually.of_forall fun w hw ↦ ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hMρ'_all (z - w)) (hMg w hw)
          (norm_nonneg _) (le_trans (norm_nonneg _) (hMρ'_all (z - w)))
      · refine Filter.Eventually.of_forall fun w ↦ ?_
        exact hsmulR_cont.comp
          ((hρ'_cont.comp (continuous_id.sub continuous_const)).prodMk continuous_const)
    have hg_r_lip : ∀ z₁ ∈ V, ∀ z₂ ∈ V, ‖g_r z₁ - g_r z₂‖ ≤ L * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      rw [hg_shift z₁ hz₁, hg_shift z₂ hz₂,
        ← MeasureTheory.integral_sub (hg_r_int z₁ hz₁) (hg_r_int z₂ hz₂)]
      have hsub_eq : (fun y ↦ ρ y • g (z₁ - y) - ρ y • g (z₂ - y)) =
          fun y ↦ ρ y • (g (z₁ - y) - g (z₂ - y)) := by
        ext y; rw [smul_sub]
      rw [hsub_eq]
      calc ‖∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              ρ y • (g (z₁ - y) - g (z₂ - y))‖
          ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              ‖ρ y • (g (z₁ - y) - g (z₂ - y))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              ρ y * (L * ‖z₁ - z₂‖) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_closedBall ?_
          · exact ((hg_r_int z₁ hz₁).sub (hg_r_int z₂ hz₂)).norm.congr
              (Filter.Eventually.of_forall fun y ↦ by simp [smul_sub])
          · exact ((hρ_cont.continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).mul_const _)
          · intro y hy
            rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg y)]
            have hl := hg_lip (z₁ - y) (hr₀_sub (hsub_K₁ hr_lt z₁ hz₁ y hy))
              (z₂ - y) (hr₀_sub (hsub_K₁ hr_lt z₂ hz₂ y hy))
            rw [sub_sub_sub_cancel_right] at hl
            exact mul_le_mul_of_nonneg_left hl (hρ_nonneg y)
        _ = (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y) *
              (L * ‖z₁ - z₂‖) := MeasureTheory.integral_mul_const _ _
        _ = L * ‖z₁ - z₂‖ := by rw [hρ_int_ball, one_mul]
    have happrox : ∀ z ∈ S, ‖g_r z - g z‖ ≤ L * r := by
      intro z hzS
      have hzV : z ∈ V := Metric.self_subset_thickening (half_pos hr₀_pos) S hzS
      have hzK₁ : z ∈ K₁ := Metric.self_subset_cthickening S hzS
      have hconst : g z =
          ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y • g z := by
        rw [integral_smul_const, hρ_int_ball, one_smul]
      have hci : MeasureTheory.IntegrableOn (fun y ↦ ρ y • g z)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) MeasureTheory.volume :=
        (hρ_cont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).smul_const _
      rw [hg_shift z hzV]
      conv_lhs => rw [hconst, ← MeasureTheory.integral_sub (hg_r_int z hzV) hci]
      have hsub_eq : (fun y ↦ ρ y • g (z - y) - ρ y • g z) =
          fun y ↦ ρ y • (g (z - y) - g z) := by ext y; rw [smul_sub]
      rw [hsub_eq]
      calc ‖∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              ρ y • (g (z - y) - g z)‖
          ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              ‖ρ y • (g (z - y) - g z)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y * (L * r) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_closedBall ?_
          · exact ((hg_r_int z hzV).sub hci).norm.congr
              (Filter.Eventually.of_forall fun y ↦ by simp [smul_sub])
          · exact ((hρ_cont.continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).mul_const _)
          · intro y hy
            rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg y)]
            have hl := hg_lip (z - y) (hr₀_sub (hsub_K₁ hr_lt z hzV y hy))
              z (hr₀_sub hzK₁)
            rw [sub_sub_cancel_left, norm_neg] at hl
            rw [Metric.mem_closedBall, dist_zero_right] at hy
            have hl' : ‖g (z - y) - g z‖ ≤ L * r :=
              hl.trans (mul_le_mul_of_nonneg_left hy hL.le)
            exact mul_le_mul_of_nonneg_left hl' (hρ_nonneg y)
        _ = (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ρ y) * (L * r) :=
            MeasureTheory.integral_mul_const _ _
        _ = L * r := by rw [hρ_int_ball, one_mul]
    refine ⟨g_r, ?_, happrox a (left_mem_segment ℝ a b), happrox b (right_mem_segment ℝ a b)⟩
    exact cocoercive_of_c2_grad hV_open hV_conv hψ_r_conv hψ_r_grad hg_r_deriv hH_r_cont
      hL hg_r_lip haV hbV
  let rSeq : ℕ → ℝ := fun n ↦ (r₀ / 4) / ((n : ℝ) + 1)
  have hrSeq_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by positivity
  have hrSeq_lt : ∀ n : ℕ, rSeq n < r₀ / 2 := fun n ↦ by
    dsimp [rSeq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h1 : (r₀ / 4) / ((n : ℝ) + 1) ≤ r₀ / 4 := div_le_self (by positivity) hn1
    linarith
  choose gSeq hgSeq_coco hgSeq_a hgSeq_b using
    fun n : ℕ ↦ hstep (hrSeq_pos n) (hrSeq_lt n)
  have hrSeq_tendsto : Tendsto rSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hga_tendsto : Tendsto (fun n ↦ gSeq n a) atTop (𝓝 (g a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hgSeq_a n) ?_
    simpa using tendsto_const_nhds.mul hrSeq_tendsto
  have hgb_tendsto : Tendsto (fun n ↦ gSeq n b) atTop (𝓝 (g b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hgSeq_b n) ?_
    simpa using tendsto_const_nhds.mul hrSeq_tendsto
  have hlhs : Tendsto (fun n ↦ ‖gSeq n b - gSeq n a‖ ^ 2) atTop (𝓝 (‖g b - g a‖ ^ 2)) :=
    ((hgb_tendsto.sub hga_tendsto).norm).pow 2
  have hrhs : Tendsto (fun n ↦ L * ⟪gSeq n b - gSeq n a, b - a⟫_ℝ) atTop
      (𝓝 (L * ⟪g b - g a, b - a⟫_ℝ)) :=
    tendsto_const_nhds.mul ((hgb_tendsto.sub hga_tendsto).inner tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hgSeq_coco)

/-- Tangential Baillon–Haddad cocoercivity on a nonempty convex subset `Q`: if `φ : H → ℝ` is
convex on `Q` and admits an `L`-Lipschitz gradient `gradφ` on `Q` (`L > 0`), then for any
`q₀ ∈ Q`, the orthogonal projection `x ↦ V.starProjection (gradφ x)` onto
`V = closure (span ℝ (Q - q₀))` is `(1 / L)`-cocoercive on `Q`. -/
theorem isCocoerciveOn_starProjection_grad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H}
    (hQ_conv : Convex ℝ Q) {φ : H → ℝ} {gradφ : H → H} (hφ_conv : ConvexOn ℝ Q φ)
    (hφ_grad : ∀ x ∈ Q, HasGradientAt φ (gradφ x) x) {L : ℝ} (hL : 0 < L)
    (hgrad_lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖gradφ x - gradφ y‖ ≤ L * ‖x - y‖)
    {q₀ : H} (hq₀ : q₀ ∈ Q) :
    MonotoneOperator.IsCocoerciveOn Q (1 / L)
      (fun x ↦ (Submodule.span ℝ ((fun z ↦ z - q₀) '' Q)).topologicalClosure.starProjection
        (gradφ x)) := by
  let V : Submodule ℝ H := (Submodule.span ℝ ((fun z ↦ z - q₀) '' Q)).topologicalClosure
  rw [MonotoneOperator.isCocoerciveOn_iff]
  intro x y hx hy
  let A_V : H → H := fun z ↦ V.starProjection (gradφ z)
  change (1 / L) * ‖A_V x - A_V y‖ ^ 2 ≤ ⟪A_V x - A_V y, x - y⟫_ℝ
  rw [norm_sub_rev (A_V x) (A_V y), ← neg_sub (A_V y) (A_V x), ← neg_sub y x,
    inner_neg_left, inner_neg_right, neg_neg]
  suffices hsq : ‖A_V y - A_V x‖ ^ 2 ≤ L * ⟪A_V y - A_V x, y - x⟫_ℝ by
    rw [one_div, inv_mul_le_iff₀ hL]
    linarith
  let u : H := A_V y - A_V x
  have hu_mem : u ∈ V :=
    sub_mem (V.starProjection_apply_mem (gradφ y)) (V.starProjection_apply_mem (gradφ x))
  have hinner_proj : ∀ {K : Submodule ℝ H} [K.HasOrthogonalProjection] {w : H} (hw : w ∈ K)
      (z : H), ⟪K.starProjection z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro K _ w hw z
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hw]
  have hstep : ∀ ε : ℝ, 0 < ε → ‖u‖ ≤ ε + Real.sqrt (L * ⟪u, y - x⟫_ℝ) := by
    intro ε hε
    have hu_cl : u ∈ closure (Submodule.span ℝ ((fun z ↦ z - q₀) '' Q) : Set H) := hu_mem
    rw [Metric.mem_closure_iff] at hu_cl
    obtain ⟨v, hv_span, huv⟩ := hu_cl ε hε
    rw [SetLike.mem_coe, Submodule.mem_span_set] at hv_span
    obtain ⟨c, hc_supp, rfl⟩ := hv_span
    classical
    let F₀ : Finset H := c.support
    let F : Finset H := insert 0 (insert (x - q₀) (insert (y - q₀) F₀))
    have hF_sub : (F : Set H) ⊆ (fun z ↦ z - q₀) '' Q := by
      intro z hz
      simp only [F, Finset.mem_coe, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | rfl | hz₀
      · exact ⟨q₀, hq₀, sub_self q₀⟩
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, rfl⟩
      · exact hc_supp hz₀
    let W : Submodule ℝ H := Submodule.span ℝ (F : Set H)
    have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    have hW_cl : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
    have : CompleteSpace W := hW_cl.completeSpace_coe
    have hW_le_V : W ≤ V := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hF_sub hz))
    have hv_mem_W : (c.sum fun a r ↦ r • a) ∈ W := by
      refine Submodule.sum_mem W fun a ha ↦ W.smul_mem _ (Submodule.subset_span ?_)
      simp [F, F₀, ha]
    let u_W : H := W.starProjection (gradφ y - gradφ x)
    have hu_W_eq : u_W = W.starProjection u := by
      have hcomp := Submodule.starProjection_comp_starProjection_of_le hW_le_V
      have happ := DFunLike.congr_fun hcomp (gradφ y - gradφ x)
      simpa [u_W, u, A_V, map_sub] using happ.symm
    have hu_dist : ‖u - u_W‖ < ε := by
      rw [hu_W_eq]
      have hinf : ‖u - W.starProjection u‖ = Metric.infDist u W := by
        rw [← dist_eq_norm, W.dist_starProjection_eq_infDist u]
      have hle_dist : Metric.infDist u W ≤ dist u (c.sum fun a r ↦ r • a) :=
        Metric.infDist_le_dist_of_mem hv_mem_W
      rw [hinf]
      exact lt_of_le_of_lt hle_dist huv
    have hyx_mem_W : y - x ∈ W := by
      have hyW : y - q₀ ∈ W := Submodule.subset_span (by simp [F])
      have hxW : x - q₀ ∈ W := Submodule.subset_span (by simp [F])
      simpa using W.sub_mem hyW hxW
    have hinner_eq : ⟪u_W, y - x⟫_ℝ = ⟪u, y - x⟫_ℝ := by
      rw [show u_W = W.starProjection (gradφ y - gradφ x) from rfl,
        hinner_proj hyx_mem_W (gradφ y - gradφ x),
        ← hinner_proj (hW_le_V hyx_mem_W) (gradφ y - gradφ x)]
      simp [u, A_V, map_sub]
    have huW_sq : ‖u_W‖ ^ 2 ≤ L * ⟪u_W, y - x⟫_ℝ := by
      by_cases hW_bot : W = ⊥
      · have huW0 : u_W = 0 := by
          have hm : u_W ∈ W := W.starProjection_apply_mem _
          rwa [hW_bot, Submodule.mem_bot] at hm
        simp [huW0]
      · have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_bot
        let d : ℕ := Module.finrank ℝ W
        let b : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
        let ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
        have hι_mem_W : ∀ z : EuclideanSpace ℝ (Fin d), ι z ∈ W := fun z ↦ (b.repr.symm z).2
        let K_W : Set H := convexHull ℝ (F : Set H)
        have hK_W_sub_W : K_W ⊆ (W : Set H) :=
          convexHull_min (fun z hz ↦ Submodule.subset_span hz) W.convex
        have hK_W_sub_Q : ∀ w ∈ K_W, q₀ + w ∈ Q := by
          intro w hw
          have hmem : w ∈ {v : H | q₀ + v ∈ Q} := by
            refine convexHull_min ?_ ?_ hw
            · intro z hz
              obtain ⟨q, hqQ, rfl⟩ := hF_sub hz
              simpa [Set.mem_ofPred_eq] using hqQ
            · intro v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hsum
              have hcomb : q₀ + (c₁ • v₁ + c₂ • v₂) = c₁ • (q₀ + v₁) + c₂ • (q₀ + v₂) := by
                have hq : q₀ = c₁ • q₀ + c₂ • q₀ := by rw [← add_smul, hsum, one_smul]
                calc q₀ + (c₁ • v₁ + c₂ • v₂)
                    = (c₁ • q₀ + c₂ • q₀) + (c₁ • v₁ + c₂ • v₂) := by rw [← hq]
                  _ = c₁ • (q₀ + v₁) + c₂ • (q₀ + v₂) := by simp only [smul_add]; abel
              rw [Set.mem_ofPred_eq, hcomb]
              exact hQ_conv hv₁ hv₂ hc₁ hc₂ hsum
          exact hmem
        let K₀ : Set (EuclideanSpace ℝ (Fin d)) := ι ⁻¹' K_W
        have hK₀_conv : Convex ℝ K₀ :=
          (convex_convexHull ℝ (F : Set H)).linear_preimage ι.toLinearMap
        have hK₀_comp : IsCompact K₀ := by
          have hKW_comp : IsCompact K_W := F.finite_toSet.isCompact_convexHull ℝ
          have himg : ι '' K₀ = K_W := by
            ext w
            refine ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hz, fun hw ↦ ?_⟩
            refine ⟨b.repr ⟨w, hK_W_sub_W hw⟩, ?_, ?_⟩
            · simpa [K₀, ι] using hw
            · simp [ι]
          rw [← himg] at hKW_comp
          exact ι.isEmbedding.isCompact_iff.mpr hKW_comp
        have hK₀_cl : IsClosed K₀ := hK₀_comp.isClosed
        let S₀ : Set (EuclideanSpace ℝ (Fin d)) := ι ⁻¹' (F : Set H)
        have hS₀_span : Submodule.span ℝ S₀ = ⊤ := by
          let F_W : Set W := Subtype.val ⁻¹' (F : Set H)
          have hFW_span : Submodule.span ℝ F_W = ⊤ := by
            have himg : W.subtype '' F_W = (F : Set H) := by
              ext w
              refine ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ hu, fun hw ↦ ?_⟩
              exact ⟨⟨w, Submodule.subset_span hw⟩, hw, rfl⟩
            have hmap : (Submodule.span ℝ F_W).map W.subtype =
                (⊤ : Submodule ℝ W).map W.subtype := by
              rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype]
            exact Submodule.map_injective_of_injective Subtype.val_injective hmap
          have himg2 : b.repr '' F_W = S₀ := by
            ext z
            refine ⟨fun ⟨u, hu, huz⟩ ↦ ?_, fun hz ↦ ?_⟩
            · simpa [S₀, ι, ← huz, F_W] using hu
            · refine ⟨b.repr.symm z, hz, by simp⟩
          have hmap2 : (Submodule.span ℝ F_W).map b.repr.toLinearEquiv.toLinearMap =
              Submodule.span ℝ S₀ := by
            rw [Submodule.map_span]
            congr 1
          rw [← hmap2, hFW_span, Submodule.map_top, LinearEquiv.range]
        obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℝ S₀
        have hB_span_top : Submodule.span ℝ B = ⊤ := hB_span.trans hS₀_span
        have : Finite B := hB_indep.finite
        let : Fintype B := Fintype.ofFinite B
        let bas : Module.Basis B ℝ (EuclideanSpace ℝ (Fin d)) :=
          Module.Basis.mk hB_indep (by simp [hB_span_top])
        have hB_ne : Nonempty B := by
          by_contra hB_empty
          rw [not_nonempty_iff] at hB_empty
          have h0 : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
            hB_empty.elim ⟨z, hz⟩
          rw [h0, Submodule.span_empty] at hB_span_top
          have : Nontrivial (EuclideanSpace ℝ (Fin d)) := b.repr.symm.toEquiv.nontrivial
          exact bot_ne_top hB_span_top
        let eFun : EuclideanSpace ℝ (Fin d) ≃ₜ (B → ℝ) :=
          { toFun := bas.equivFun
            invFun := bas.equivFun.symm
            left_inv := bas.equivFun.left_inv
            right_inv := bas.equivFun.right_inv
            continuous_toFun := bas.equivFun.toLinearMap.continuous_of_finiteDimensional
            continuous_invFun := bas.equivFun.symm.toLinearMap.continuous_of_finiteDimensional }
        let O : Set (B → ℝ) := {c : B → ℝ | (∀ i, 0 < c i) ∧ ∑ i : B, c i < 1}
        have hO_open : IsOpen O := by
          have h1 : IsOpen {c : B → ℝ | ∀ i, 0 < c i} := by
            rw [show {c : B → ℝ | ∀ i, 0 < c i} = ⋂ i : B, {c : B → ℝ | 0 < c i} by
              ext c; simp]
            exact isOpen_iInter_of_finite fun i ↦
              isOpen_lt continuous_const (continuous_apply i)
          let sumLin : (B → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun c ↦ ∑ i : B, c i
              map_add' := fun c₁ c₂ ↦ Finset.sum_add_distrib
              map_smul' := fun r c ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
          exact h1.inter (isOpen_lt sumLin.continuous_of_finiteDimensional continuous_const)
        have hO_ne : O.Nonempty := by
          refine ⟨fun _ ↦ 1 / ((Fintype.card B : ℝ) + 1), fun _ ↦ by positivity, ?_⟩
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
          have hc_nonneg : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
          rw [div_lt_one (by linarith)]
          linarith
        have h0_mem_K₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₀ := by
          change ι 0 ∈ K_W
          rw [map_zero]
          exact subset_convexHull ℝ (F : Set H) (by simp [F])
        have hO_sub_K₀ : eFun.symm '' O ⊆ K₀ := by
          rintro _ ⟨c, ⟨hc_pos, hc_sum⟩, rfl⟩
          have hsymm : eFun.symm c = ∑ i : B, c i • (i : EuclideanSpace ℝ (Fin d)) := by
            change bas.equivFun.symm c = _
            simp [bas, Module.Basis.coe_mk]
          rw [hsymm]
          let S_c : ℝ := ∑ i : B, c i
          have hSc_pos : 0 < S_c :=
            Finset.sum_pos (fun i _ ↦ hc_pos i) Finset.univ_nonempty
          have hSc_le : S_c ≤ 1 := hc_sum.le
          have havg_mem : (∑ i : B, (c i / S_c) • (i : EuclideanSpace ℝ (Fin d))) ∈ K₀ := by
            refine hK₀_conv.sum_mem (fun i _ ↦ div_nonneg (hc_pos i).le hSc_pos.le) ?_ ?_
            · rw [← Finset.sum_div, div_self hSc_pos.ne']
            · intro i _
              exact subset_convexHull ℝ (F : Set H) (hB_sub i.2)
          have hcomb : (1 - S_c) • (0 : EuclideanSpace ℝ (Fin d)) +
              S_c • (∑ i : B, (c i / S_c) • (i : EuclideanSpace ℝ (Fin d))) =
              ∑ i : B, c i • (i : EuclideanSpace ℝ (Fin d)) := by
            rw [smul_zero, zero_add, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, mul_div_cancel₀ _ hSc_pos.ne']
          rw [← hcomb]
          exact hK₀_conv h0_mem_K₀ havg_mem (sub_nonneg.mpr hSc_le) hSc_pos.le
            (sub_add_cancel 1 S_c)
        let U₀ : Set (EuclideanSpace ℝ (Fin d)) := interior K₀
        have hU₀_open : IsOpen U₀ := isOpen_interior
        have hU₀_conv : Convex ℝ U₀ := hK₀_conv.interior
        have hU₀_ne : U₀.Nonempty := by
          have hopen_img : IsOpen (eFun.symm '' O) :=
            eFun.symm.isOpen_image.mpr hO_open
          obtain ⟨p, hp⟩ := hO_ne
          exact ⟨eFun.symm p, interior_maximal hO_sub_K₀ hopen_img ⟨p, hp, rfl⟩⟩
        have hU₀_cl : closure U₀ = K₀ := by
          rw [hK₀_conv.closure_interior_eq_closure_of_nonempty_interior hU₀_ne,
            hK₀_cl.closure_eq]
        let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (q₀ + ι z)
        let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun z ↦ b.repr ⟨W.starProjection (gradφ (q₀ + ι z)), W.starProjection_apply_mem _⟩
        have hψ_conv : ConvexOn ℝ K₀ ψ := by
          refine ⟨hK₀_conv, fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
          have h1 : q₀ + ι z₁ ∈ Q := hK_W_sub_Q (ι z₁) hz₁
          have h2 : q₀ + ι z₂ ∈ Q := hK_W_sub_Q (ι z₂) hz₂
          have hcomb : q₀ + ι (c₁ • z₁ + c₂ • z₂) =
              c₁ • (q₀ + ι z₁) + c₂ • (q₀ + ι z₂) := by
            have hq : q₀ = c₁ • q₀ + c₂ • q₀ := by rw [← add_smul, hsum, one_smul]
            rw [map_add, map_smul, map_smul]
            calc q₀ + (c₁ • ι z₁ + c₂ • ι z₂)
                = (c₁ • q₀ + c₂ • q₀) + (c₁ • ι z₁ + c₂ • ι z₂) := by rw [← hq]
              _ = c₁ • (q₀ + ι z₁) + c₂ • (q₀ + ι z₂) := by simp only [smul_add]; abel
          dsimp only [ψ]
          rw [hcomb]
          exact hφ_conv.2 h1 h2 hc₁ hc₂ hsum
        have hψ_grad : ∀ z ∈ K₀, HasGradientAt ψ (g z) z := by
          intro z hz
          have hzQ : q₀ + ι z ∈ Q := hK_W_sub_Q (ι z) hz
          have hfd_φ : HasFDerivAt φ (innerSL ℝ (gradφ (q₀ + ι z))) (q₀ + ι z) :=
            hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ_grad (q₀ + ι z) hzQ)
          have hpath : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ q₀ + ι w)
              ι.toContinuousLinearMap z := by
            simpa using ι.toContinuousLinearMap.hasFDerivAt.const_add q₀
          have hfd_ψ : HasFDerivAt ψ
              ((innerSL ℝ (gradφ (q₀ + ι z))).comp ι.toContinuousLinearMap) z :=
            hfd_φ.comp z hpath
          have heq_clm :
              (innerSL ℝ (gradφ (q₀ + ι z))).comp ι.toContinuousLinearMap = innerSL ℝ (g z) := by
            ext v
            simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
              LinearIsometry.coe_toContinuousLinearMap]
            have horth : ⟪W.starProjection (gradφ (q₀ + ι z)), ι v⟫_ℝ =
                ⟪gradφ (q₀ + ι z), ι v⟫_ℝ :=
              hinner_proj (hι_mem_W v) (gradφ (q₀ + ι z))
            rw [← horth]
            have hinner_W :
                ⟪(⟨W.starProjection (gradφ (q₀ + ι z)),
                    W.starProjection_apply_mem _⟩ : W), b.repr.symm v⟫_ℝ =
                ⟪W.starProjection (gradφ (q₀ + ι z)), ι v⟫_ℝ := rfl
            rw [← hinner_W, ← b.repr.inner_map_map]
            simp [g]
          rw [hasGradientAt_iff_hasFDerivAt_innerSL, ← heq_clm]
          exact hfd_ψ
        have hg_lip : ∀ z₁ ∈ K₀, ∀ z₂ ∈ K₀, ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ := by
          intro z₁ hz₁ z₂ hz₂
          have hz₁Q : q₀ + ι z₁ ∈ Q := hK_W_sub_Q (ι z₁) hz₁
          have hz₂Q : q₀ + ι z₂ ∈ Q := hK_W_sub_Q (ι z₂) hz₂
          have hsub_eq : g z₁ - g z₂ =
              b.repr ⟨W.starProjection (gradφ (q₀ + ι z₁) - gradφ (q₀ + ι z₂)),
                W.starProjection_apply_mem _⟩ := by
            rw [← map_sub]
            congr 1
            ext
            simp [map_sub]
          rw [hsub_eq, b.repr.norm_map]
          change ‖W.starProjection (gradφ (q₀ + ι z₁) - gradφ (q₀ + ι z₂))‖ ≤ L * ‖z₁ - z₂‖
          calc ‖W.starProjection (gradφ (q₀ + ι z₁) - gradφ (q₀ + ι z₂))‖
              ≤ ‖gradφ (q₀ + ι z₁) - gradφ (q₀ + ι z₂)‖ :=
                W.norm_starProjection_apply_le _
            _ ≤ L * ‖(q₀ + ι z₁) - (q₀ + ι z₂)‖ := hgrad_lip _ hz₁Q _ hz₂Q
            _ = L * ‖z₁ - z₂‖ := by
              rw [add_sub_add_left_eq_sub, ← map_sub, ι.norm_map]
        have hcoco_U₀ : ∀ a ∈ U₀, ∀ b' ∈ U₀,
            ‖g b' - g a‖ ^ 2 ≤ L * ⟪g b' - g a, b' - a⟫_ℝ :=
          fun a ha b' hb' ↦ cocoercive_of_open_convex_lipschitzGrad hU₀_open hU₀_conv
            (hψ_conv.subset interior_subset hU₀_conv) (fun z hz ↦ hψ_grad z (interior_subset hz))
            hL (fun z₁ hz₁ z₂ hz₂ ↦ hg_lip z₁ (interior_subset hz₁) z₂ (interior_subset hz₂))
            ha hb'
        have hcoco_K₀ : ∀ a ∈ K₀, ∀ b' ∈ K₀,
            ‖g b' - g a‖ ^ 2 ≤ L * ⟪g b' - g a, b' - a⟫_ℝ := by
          intro a ha b' hb'
          have haK : a ∈ K₀ := ha
          have hbK : b' ∈ K₀ := hb'
          rw [← hU₀_cl, mem_closure_iff_seq_limit] at ha hb'
          obtain ⟨aSeq, haSeq_mem, haSeq_lim⟩ := ha
          obtain ⟨bSeq, hbSeq_mem, hbSeq_lim⟩ := hb'
          have hg_cont_K₀ : ContinuousOn g K₀ := by
            rw [Metric.continuousOn_iff]
            intro z hz δ hδ
            refine ⟨δ / L, div_pos hδ hL, fun z' hz' hdz' ↦ ?_⟩
            rw [dist_eq_norm] at hdz' ⊢
            calc ‖g z' - g z‖ ≤ L * ‖z' - z‖ := hg_lip z' hz' z hz
              _ < L * (δ / L) := mul_lt_mul_of_pos_left hdz' hL
              _ = δ := mul_div_cancel₀ δ hL.ne'
          have hga : Tendsto (fun n ↦ g (aSeq n)) atTop (𝓝 (g a)) := by
            have hc : ContinuousWithinAt g K₀ a := hg_cont_K₀ a haK
            have ht : Tendsto aSeq atTop (𝓝[K₀] a) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ haSeq_lim
                (Filter.Eventually.of_forall fun n ↦ interior_subset (haSeq_mem n))
            exact hc.tendsto.comp ht
          have hgb : Tendsto (fun n ↦ g (bSeq n)) atTop (𝓝 (g b')) := by
            have hc : ContinuousWithinAt g K₀ b' := hg_cont_K₀ b' hbK
            have ht : Tendsto bSeq atTop (𝓝[K₀] b') :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbSeq_lim
                (Filter.Eventually.of_forall fun n ↦ interior_subset (hbSeq_mem n))
            exact hc.tendsto.comp ht
          have hlhs : Tendsto (fun n ↦ ‖g (bSeq n) - g (aSeq n)‖ ^ 2) atTop
              (𝓝 (‖g b' - g a‖ ^ 2)) :=
            ((hgb.sub hga).norm).pow 2
          have hrhs : Tendsto (fun n ↦ L * ⟪g (bSeq n) - g (aSeq n), bSeq n - aSeq n⟫_ℝ) atTop
              (𝓝 (L * ⟪g b' - g a, b' - a⟫_ℝ)) :=
            tendsto_const_nhds.mul ((hgb.sub hga).inner (hbSeq_lim.sub haSeq_lim))
          exact le_of_tendsto_of_tendsto hlhs hrhs
            (Filter.Eventually.of_forall fun n ↦ hcoco_U₀ _ (haSeq_mem n) _ (hbSeq_mem n))
        have hxW_mem : x - q₀ ∈ W := Submodule.subset_span (by simp [F])
        have hyW_mem : y - q₀ ∈ W := Submodule.subset_span (by simp [F])
        let a₀ : EuclideanSpace ℝ (Fin d) := b.repr ⟨x - q₀, hxW_mem⟩
        let b₀ : EuclideanSpace ℝ (Fin d) := b.repr ⟨y - q₀, hyW_mem⟩
        have ha₀ : a₀ ∈ K₀ := by
          change ι a₀ ∈ K_W
          have heq : ι a₀ = x - q₀ := by simp [ι, a₀]
          rw [heq]
          exact subset_convexHull ℝ (F : Set H) (by simp [F])
        have hb₀ : b₀ ∈ K₀ := by
          change ι b₀ ∈ K_W
          have heq : ι b₀ = y - q₀ := by simp [ι, b₀]
          rw [heq]
          exact subset_convexHull ℝ (F : Set H) (by simp [F])
        have hmain := hcoco_K₀ a₀ ha₀ b₀ hb₀
        have hιa : q₀ + ι a₀ = x := by simp [ι, a₀]
        have hιb : q₀ + ι b₀ = y := by simp [ι, b₀]
        have hgb_sub : g b₀ - g a₀ = b.repr ⟨u_W, W.starProjection_apply_mem _⟩ := by
          rw [← map_sub]
          congr 1
          ext
          simp [hιa, hιb, u_W, map_sub]
        have hb_sub : b₀ - a₀ = b.repr ⟨y - x, hyx_mem_W⟩ := by
          rw [← map_sub]
          congr 1
          ext
          simp
        rw [hgb_sub, hb_sub, b.repr.norm_map, b.repr.inner_map_map] at hmain
        exact hmain
    have hinner_nonneg : 0 ≤ L * ⟪u, y - x⟫_ℝ := by
      rw [← hinner_eq]
      exact le_trans (sq_nonneg _) huW_sq
    have huW_le_sqrt : ‖u_W‖ ≤ Real.sqrt (L * ⟪u, y - x⟫_ℝ) := by
      rw [← hinner_eq]
      exact Real.le_sqrt_of_sq_le huW_sq
    calc ‖u‖ = ‖(u - u_W) + u_W‖ := by congr 1; abel
      _ ≤ ‖u - u_W‖ + ‖u_W‖ := norm_add_le _ _
      _ ≤ ε + Real.sqrt (L * ⟪u, y - x⟫_ℝ) := add_le_add hu_dist.le huW_le_sqrt
  have hu_le_sqrt : ‖u‖ ≤ Real.sqrt (L * ⟪u, y - x⟫_ℝ) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [hstep ε hε]
  have hnonneg_rhs : 0 ≤ L * ⟪u, y - x⟫_ℝ := by
    by_contra hneg
    rw [not_le] at hneg
    have hsqrt0 : Real.sqrt (L * ⟪u, y - x⟫_ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    have hu0 : ‖u‖ = 0 := le_antisymm (hu_le_sqrt.trans_eq hsqrt0) (norm_nonneg _)
    have hneg_lt : L * ⟪u, y - x⟫_ℝ < 0 := hneg
    simp [norm_eq_zero.mp hu0] at hneg_lt
  calc ‖u‖ ^ 2 ≤ (Real.sqrt (L * ⟪u, y - x⟫_ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_le_sqrt 2
    _ = L * ⟪u, y - x⟫_ℝ := Real.sq_sqrt hnonneg_rhs

end Papers.arxiv_2209_10202
