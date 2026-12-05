module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.Characteristics

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Differentiation for `C¹` Transport Equations

Proves the characteristic differentiation identity `(f_x)' = g_x - v_x f_x` along any
characteristic curve `γ'(t) = v(γ(t), t)` for a merely `C¹` solution of `f_t + v f_x = g`,
without requiring `C²` regularity.

## Main declarations
- `Papers.arxiv_2201_07957.hasDerivWithinAt_px_along_char`: Differentiability and exact
  characteristic derivative formula for `t ↦ px f (γ t) t` on `[0, t₁]`.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 3.1 Step 1 eqs.
  `\eqref{4.6}`–`\eqref{4.7}`; Section 2 Lemma 2.11 (`\ref{L6.1}`, `\cite[Lemma 2.2]{Sui-Yu}`).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter

/-- Mean value factorization `k(y, t) - k(x, t) = px k θ t * (y - x)` with `θ` between `x` and
`y`. -/
private lemma exists_mvt_x {T : ℝ} {k : ℝ × ℝ → ℝ} (hk : ContDiffOn ℝ 1 k (strip T))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x y : ℝ) :
    ∃ θ ∈ uIcc x y, k (y, t) - k (x, t) = px k θ t * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ k (ξ, t)) (fun ξ ↦ px k ξ t) hxy
      (fun ξ _ ↦ (contDiffOn_strip_hasDerivAt_px hk ht).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ contDiffOn_strip_hasDerivAt_px hk ht)
    refine ⟨θ, by rw [uIcc_of_le hxy.le]; exact Ioo_subset_Icc_self hθ, ?_⟩
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    exact ((eq_div_iff hne).mp hslope).symm
  · exact ⟨x, left_mem_uIcc, by ring⟩
  · obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ k (ξ, t)) (fun ξ ↦ px k ξ t) hyx
      (fun ξ _ ↦ (contDiffOn_strip_hasDerivAt_px hk ht).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ contDiffOn_strip_hasDerivAt_px hk ht)
    refine ⟨θ, by rw [uIcc_of_ge hyx.le]; exact Ioo_subset_Icc_self hθ, ?_⟩
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
    have h1 : k (x, t) - k (y, t) = px k θ t * (x - y) := ((eq_div_iff hne).mp hslope).symm
    linarith

/-- Fundamental theorem of calculus for `t ↦ ∫ s in 0..t, h s` on `Icc 0 t₁`. -/
private lemma integral_hasDerivWithinAt_Icc {t₁ : ℝ} {h : ℝ → ℝ}
    (ht₁ : 0 < t₁) (hh : ContinuousOn h (Icc 0 t₁)) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, h s) (h t) (Icc 0 t₁) t := by
  let hExt : ℝ → ℝ := fun s ↦ h (projIcc 0 t₁ ht₁.le s : ℝ)
  have hExt_cont : Continuous hExt :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s ↦ (projIcc 0 t₁ ht₁.le s).2)
  have hExt_eq : ∀ s ∈ Icc 0 t₁, hExt s = h s := fun s hs ↦ by
    simp only [hExt, congrArg Subtype.val (projIcc_of_mem ht₁.le hs)]
  have hd : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, hExt s) (hExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hExt_cont.intervalIntegrable 0 t)
      (hExt_cont.stronglyMeasurableAtFilter _ _) hExt_cont.continuousAt
  have hcongr : ∀ r ∈ Icc 0 t₁,
      (∫ s in (0 : ℝ)..r, h s) = ∫ s in (0 : ℝ)..r, hExt s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦
      (hExt_eq s (uIcc_subset_Icc ⟨le_rfl, ht₁.le⟩ hr hs)).symm
  exact (hd.hasDerivWithinAt.congr hcongr (hcongr t ht)).congr_deriv (hExt_eq t ht)

/-- Characteristic differentiation formula for `C¹` transport equations without requiring `C²`:
if `v, f, g ∈ C¹(strip T)` satisfy `f_t + v f_x = g` on `strip T`, `v` is bounded on
`ℝ × [0, t₁]`, and `γ` is a characteristic curve `γ'(t) = v(γ(t), t)` on `[0, t₁]`, then
`t ↦ px f (γ t) t` is differentiable on `[0, t₁]` with derivative
`px g (γ t) t - px v (γ t) t * px f (γ t) t`. -/
theorem hasDerivWithinAt_px_along_char {T t₁ Cmax : ℝ} {v f g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (strip T)) (hf : ContDiffOn ℝ 1 f (strip T))
    (hg : ContDiffOn ℝ 1 g (strip T))
    (ht₁ : t₁ ∈ Ico 0 T) (hC : 0 ≤ Cmax)
    (hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |v (x, t)| ≤ Cmax)
    (heq : ∀ x, ∀ t ∈ Ico 0 T, pt f x t + v (x, t) * px f x t = g (x, t))
    (hγ_cont : ContinuousOn γ (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ (v (γ t, t)) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ px f (γ s) s)
      (px g (γ t) t - px v (γ t) t * px f (γ t) t) (Icc 0 t₁) t := by
  rcases eq_or_lt_of_le ht₁.1 with ht₁_zero | ht₁_pos
  · intro t ht
    have ht0 : t = 0 := by linarith [ht.1, ht.2]
    rw [← ht₁_zero, Icc_self, ht0, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
    exact tendsto_bot
  set x₀ : ℝ := γ 0
  set R : ℝ := Cmax * t₁ + 2
  have hR : 0 < R := by nlinarith [ht₁.1]
  have hab : x₀ - R ≤ x₀ + R := by linarith
  set F : ℝ → ℝ → ℝ := fun t x ↦ v (projIcc (x₀ - R) (x₀ + R) hab x, t)
  obtain ⟨hcont_F, ⟨L, hL_nonneg, hlip⟩, hF_bdd⟩ := clamped_field_props hv ht₁ hab hv_bdd
  have h0_mem : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.1⟩
  have hsub_t : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  set φ : ℝ → ℝ → ℝ := fun ξ t ↦ ODE.nonautFlow F 0 t₁ 0 ξ t
  have hφ_in : ∀ ξ, |ξ - x₀| ≤ 1 → ∀ t ∈ Icc 0 t₁, φ ξ t ∈ Icc (x₀ - R) (x₀ + R) := by
    intro ξ hξ t ht
    have hint := ODE.nonautFlow_eq_integral h0_mem hcont_F hlip ξ ht
    have hsub : φ ξ t - ξ = ∫ s in (0 : ℝ)..t, F s (φ ξ s) := by linarith
    have hbd : |φ ξ t - ξ| ≤ Cmax * t₁ := by
      have h1 : ‖∫ s in (0 : ℝ)..t, F s (φ ξ s)‖ ≤ Cmax * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          have hs' : s ∈ Icc 0 t₁ := (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem ht)) hs
          simpa [Real.norm_eq_abs] using hF_bdd s hs' (φ ξ s)
      have h2 : |t - 0| ≤ t₁ := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      rw [← Real.norm_eq_abs, hsub]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    have htot : |φ ξ t - x₀| ≤ Cmax * t₁ + 1 := by
      calc |φ ξ t - x₀| = |(φ ξ t - ξ) + (ξ - x₀)| := by ring_nf
        _ ≤ |φ ξ t - ξ| + |ξ - x₀| := abs_add_le _ _
        _ ≤ Cmax * t₁ + 1 := add_le_add hbd hξ
    exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩
  have hφ_deriv : ∀ ξ, |ξ - x₀| ≤ 1 → ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt (φ ξ) (v (φ ξ t, t)) (Icc 0 t₁) t := by
    intro ξ hξ t ht
    have hd := ODE.hasDerivWithinAt_nonautFlow h0_mem hcont_F hlip ξ ht
    have hproj : (projIcc (x₀ - R) (x₀ + R) hab (φ ξ t) : ℝ) = φ ξ t :=
      congrArg Subtype.val (projIcc_of_mem hab (hφ_in ξ hξ t ht))
    exact hd.congr_deriv (by simp only [F, φ, hproj])
  have hγ_eq : ∀ t ∈ Icc 0 t₁, γ t = φ x₀ t := by
    intro t ht
    have hγ_bd : ∀ s ∈ Icc 0 t₁, |γ s - x₀| ≤ Cmax * t₁ := by
      intro s hs
      have h1 := (convex_Icc 0 t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hγ_deriv
        (fun r hr ↦ by simpa [Real.norm_eq_abs] using hv_bdd (γ r) r hr) h0_mem hs
      have h1abs : |γ s - x₀| ≤ Cmax * ‖s - 0‖ := by simpa [Real.norm_eq_abs, x₀] using h1
      have h2 : ‖s - 0‖ ≤ t₁ := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2
      exact h1abs.trans (mul_le_mul_of_nonneg_left h2 hC)
    have hγ_F : ∀ s ∈ Icc 0 t₁, HasDerivWithinAt γ (F s (γ s)) (Icc 0 t₁) s := by
      intro s hs
      have hmem : γ s ∈ Icc (x₀ - R) (x₀ + R) :=
        ⟨by linarith [(abs_le.mp (hγ_bd s hs)).1], by linarith [(abs_le.mp (hγ_bd s hs)).2]⟩
      have hproj : (projIcc (x₀ - R) (x₀ + R) hab (γ s) : ℝ) = γ s :=
        congrArg Subtype.val (projIcc_of_mem hab hmem)
      exact (hγ_deriv s hs).congr_deriv (by simp only [F, hproj])
    exact ODE.eq_nonautFlow_of_hasDerivWithinAt h0_mem hcont_F hlip hγ_cont rfl hγ_F ht
  have hcont_vxγ : ContinuousOn (fun s ↦ px v (γ s) s) (Icc 0 t₁) :=
    (continuousOn_px_strip hv).comp (hγ_cont.prodMk continuousOn_id)
      (fun s hs ↦ mem_strip_iff.mpr (hsub_t hs))
  have hcont_gxγ : ContinuousOn (fun s ↦ px g (γ s) s) (Icc 0 t₁) :=
    (continuousOn_px_strip hg).comp (hγ_cont.prodMk continuousOn_id)
      (fun s hs ↦ mem_strip_iff.mpr (hsub_t hs))
  set J : ℝ → ℝ := fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, px v (γ s) s)
  have hJ_pos : ∀ t, 0 < J t := fun t ↦ Real.exp_pos _
  have hJ_zero : J 0 = 1 := by simp [J]
  have hJ_deriv : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt J (px v (γ t) t * J t) (Icc 0 t₁) t := by
    intro t ht
    have hint := integral_hasDerivWithinAt_Icc ht₁_pos hcont_vxγ ht
    have hexp := (Real.hasDerivAt_exp _).comp_hasDerivWithinAt t hint
    exact hexp.congr_deriv (by ring)
  have hJ_cont : ContinuousOn J (Icc 0 t₁) := fun t ht ↦ (hJ_deriv t ht).continuousWithinAt
  obtain ⟨MJ₀, hMJ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont
  set MJ : ℝ := max MJ₀ 1
  have hMJ_pos : 0 < MJ := by positivity
  have hJ_le : ∀ t ∈ Icc 0 t₁, J t ≤ MJ := fun t ht ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMJ₀ t ht)).trans (le_max_left _ _)
  set Krect : Set (ℝ × ℝ) := Icc (x₀ - R) (x₀ + R) ×ˢ Icc 0 t₁
  have hKrect_comp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  have hKrect_sub : Krect ⊆ strip T := fun p hp ↦ mem_strip_iff.mpr (hsub_t hp.2)
  have huc_vx : UniformContinuousOn (fun p : ℝ × ℝ ↦ px v p.1 p.2) Krect :=
    hKrect_comp.uniformContinuousOn_of_continuous ((continuousOn_px_strip hv).mono hKrect_sub)
  have huc_gx : UniformContinuousOn (fun p : ℝ × ℝ ↦ px g p.1 p.2) Krect :=
    hKrect_comp.uniformContinuousOn_of_continuous ((continuousOn_px_strip hg).mono hKrect_sub)
  obtain ⟨Mg₀, hMg₀⟩ := hKrect_comp.exists_bound_of_continuousOn
    ((continuousOn_px_strip hg).mono hKrect_sub)
  set Mg : ℝ := max Mg₀ 1
  have hMg_pos : 0 < Mg := by positivity
  have hdist_φ : ∀ h, ∀ t ∈ Icc 0 t₁, |φ (x₀ + h) t - γ t| ≤ |h| * Real.exp (L * t₁) := by
    intro h t ht
    rw [hγ_eq t ht]
    have hd := ODE.dist_nonautFlow_self_le h0_mem ht hcont_F hlip (x₀ + h) x₀
    have h1 : Real.exp (L * |t - 0|) ≤ Real.exp (L * t₁) := by
      apply Real.exp_le_exp.mpr
      rw [sub_zero, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hL_nonneg
    have hd' : |φ (x₀ + h) t - φ x₀ t| ≤ |h| * Real.exp (L * |t - 0|) := by
      simpa [φ, Real.dist_eq, add_sub_cancel_left] using hd
    exact hd'.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  -- Step 1: Uniform convergence `(φ (x₀ + h) t - γ t) / h → J t` on `Icc 0 t₁`.
  have hq_unif : ∀ ε > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ h, h ≠ 0 → |h| < δ →
      ∀ t ∈ Icc 0 t₁, |(φ (x₀ + h) t - γ t) / h - J t| ≤ ε := by
    intro ε hε
    set gronC : ℝ := Real.exp (L * t₁) * t₁ + 1
    have hgronC_pos : 0 < gronC := by
      have : 0 ≤ Real.exp (L * t₁) * t₁ := mul_nonneg (Real.exp_pos _).le ht₁.1
      linarith
    set ε₁ : ℝ := ε / (gronC * MJ)
    have hε₁ : 0 < ε₁ := div_pos hε (mul_pos hgronC_pos hMJ_pos)
    rw [Metric.uniformContinuousOn_iff] at huc_vx
    obtain ⟨δ₁, hδ₁, hmod_vx⟩ := huc_vx ε₁ hε₁
    set δ : ℝ := min 1 (δ₁ / (Real.exp (L * t₁) + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hδ₁ (by positivity))
    refine ⟨δ, hδ_pos, min_le_left _ _, fun h hne hh => ?_⟩
    have hh1 : |h| ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have hξ : |(x₀ + h) - x₀| ≤ 1 := by simpa using hh1
    set e : ℝ → ℝ := fun t ↦ (φ (x₀ + h) t - γ t) / h - J t
    set e' : ℝ → ℝ := fun t ↦ (v (φ (x₀ + h) t, t) - v (γ t, t)) / h - px v (γ t) t * J t
    have he0 : ‖e 0‖ ≤ 0 := by
      have h1 : φ (x₀ + h) 0 = x₀ + h := ODE.nonautFlow_init F h0_mem (x₀ + h)
      have h2 : γ 0 = x₀ := rfl
      simp [e, h1, h2, hne, hJ_zero]
    have he_cont : ContinuousOn e (Icc 0 t₁) :=
      ((((ODE.continuousOn_nonautFlow h0_mem hcont_F hlip (x₀ + h)).sub hγ_cont).div_const h).sub
        hJ_cont)
    have he_deriv : ∀ t ∈ Ico 0 t₁, HasDerivWithinAt e (e' t) (Ici t) t := by
      intro t ht
      have ht_icc : t ∈ Icc 0 t₁ := Ico_subset_Icc_self ht
      have hsub_d : HasDerivWithinAt e (e' t) (Icc 0 t₁) t :=
        (((hφ_deriv (x₀ + h) hξ t ht_icc).sub (hγ_deriv t ht_icc)).div_const h).sub
          (hJ_deriv t ht_icc)
      have hnhds : Iio t₁ ∈ nhds t := Iio_mem_nhds ht.2
      have hinter : Ici t ∩ Iio t₁ ⊆ Icc 0 t₁ := fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
      exact (hasDerivWithinAt_inter hnhds).mp (hsub_d.mono hinter)
    have he_bound : ∀ t ∈ Ico 0 t₁, ‖e' t‖ ≤ L * ‖e t‖ + ε₁ * MJ := by
      intro t ht
      have ht_icc : t ∈ Icc 0 t₁ := Ico_subset_Icc_self ht
      obtain ⟨θ, hθ_mem, hmvt⟩ := exists_mvt_x hv (hsub_t ht_icc) (γ t) (φ (x₀ + h) t)
      have hγ_in : γ t ∈ Icc (x₀ - R) (x₀ + R) := by
        rw [hγ_eq t ht_icc]; exact hφ_in x₀ (by simp) t ht_icc
      have hφ_in' : φ (x₀ + h) t ∈ Icc (x₀ - R) (x₀ + R) := hφ_in (x₀ + h) hξ t ht_icc
      have hθ_in : θ ∈ Icc (x₀ - R) (x₀ + R) := uIcc_subset_Icc hγ_in hφ_in' hθ_mem
      have hθ_dist : |θ - γ t| < δ₁ := by
        have h1 : |θ - γ t| ≤ |φ (x₀ + h) t - γ t| := by
          rcases le_total (γ t) (φ (x₀ + h) t) with hle | hle
          · rw [uIcc_of_le hle] at hθ_mem
            rw [abs_of_nonneg (sub_nonneg.mpr hθ_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hθ_mem.2]
          · rw [uIcc_of_ge hle] at hθ_mem
            rw [abs_of_nonpos (sub_nonpos.mpr hθ_mem.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hθ_mem.1]
        have h2 : |h| < δ₁ / (Real.exp (L * t₁) + 1) := hh.trans_le (min_le_right _ _)
        calc |θ - γ t| ≤ |φ (x₀ + h) t - γ t| := h1
          _ ≤ |h| * Real.exp (L * t₁) := hdist_φ h t ht_icc
          _ ≤ |h| * (Real.exp (L * t₁) + 1) := by nlinarith [abs_nonneg h]
          _ < δ₁ := (lt_div_iff₀ (by positivity)).mp h2
      have hvx_diff : |px v θ t - px v (γ t) t| < ε₁ := by
        have hpdist : dist (θ, t) (γ t, t) < δ₁ := by
          simpa [Prod.dist_eq, Real.dist_eq] using hθ_dist
        have hmod := hmod_vx (θ, t) ⟨hθ_in, ht_icc⟩ (γ t, t) ⟨hγ_in, ht_icc⟩ hpdist
        simpa [Real.dist_eq] using hmod
      have hvx_bd : |px v θ t| ≤ L := by
        have hder := contDiffOn_strip_hasDerivAt_px hv (hsub_t ht_icc) (x := θ)
        have hslope : Tendsto (slope (fun y ↦ v (y, t)) θ)
            (nhdsWithin θ (Ioi θ)) (nhds (px v θ t)) := by
          have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hder.hasDerivWithinAt (s := Ioi θ))
          rwa [sdiff_singleton_eq_self (fun h : θ ∈ Ioi θ ↦ lt_irrefl θ h)] at hs
        have hne_f : NeBot (nhdsWithin θ (Ioi θ)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]
          exact le_rfl
        have hmem_ball : Icc (x₀ - R) (x₀ + R) ∈ nhds θ := by
          have hγ_int : |γ t - x₀| ≤ Cmax * t₁ + 1 := by
            rw [hγ_eq t ht_icc]
            have h1 := ODE.nonautFlow_eq_integral h0_mem hcont_F hlip x₀ ht_icc
            have hsub : φ x₀ t - x₀ = ∫ s in (0 : ℝ)..t, F s (φ x₀ s) := by linarith
            have hb1 : ‖∫ s in (0 : ℝ)..t, F s (φ x₀ s)‖ ≤ Cmax * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                have hs' : s ∈ Icc 0 t₁ :=
                  (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem ht_icc)) hs
                simpa [Real.norm_eq_abs] using hF_bdd s hs' (φ x₀ s)
            have hb2 : |t - 0| ≤ t₁ := by rw [sub_zero, abs_of_nonneg ht_icc.1]; exact ht_icc.2
            have : |φ x₀ t - x₀| ≤ Cmax * t₁ := by
              rw [← Real.norm_eq_abs, hsub]; exact hb1.trans (mul_le_mul_of_nonneg_left hb2 hC)
            linarith
          have hφ_int : |φ (x₀ + h) t - x₀| ≤ Cmax * t₁ + 1 := by
            have hint := ODE.nonautFlow_eq_integral h0_mem hcont_F hlip (x₀ + h) ht_icc
            have hsub : φ (x₀ + h) t - (x₀ + h) = ∫ s in (0 : ℝ)..t, F s (φ (x₀ + h) s) := by
              linarith
            have hb1 : ‖∫ s in (0 : ℝ)..t, F s (φ (x₀ + h) s)‖ ≤ Cmax * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                have hs' : s ∈ Icc 0 t₁ :=
                  (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem ht_icc)) hs
                simpa [Real.norm_eq_abs] using hF_bdd s hs' (φ (x₀ + h) s)
            have hb2 : |t - 0| ≤ t₁ := by rw [sub_zero, abs_of_nonneg ht_icc.1]; exact ht_icc.2
            have h3 : |φ (x₀ + h) t - (x₀ + h)| ≤ Cmax * t₁ := by
              rw [← Real.norm_eq_abs, hsub]; exact hb1.trans (mul_le_mul_of_nonneg_left hb2 hC)
            calc |φ (x₀ + h) t - x₀| = |(φ (x₀ + h) t - (x₀ + h)) + h| := by ring_nf
              _ ≤ |φ (x₀ + h) t - (x₀ + h)| + |h| := abs_add_le _ _
              _ ≤ Cmax * t₁ + 1 := add_le_add h3 hh1
          have hθ_int : θ ∈ Ioo (x₀ - R) (x₀ + R) :=
            ⟨(lt_min (by linarith [(abs_le.mp hγ_int).1])
              (by linarith [(abs_le.mp hφ_int).1])).trans_le hθ_mem.1,
             hθ_mem.2.trans_lt (max_lt (by linarith [(abs_le.mp hγ_int).2])
              (by linarith [(abs_le.mp hφ_int).2]))⟩
          exact Icc_mem_nhds hθ_int.1 hθ_int.2
        have hev : ∀ᶠ y in nhdsWithin θ (Ioi θ), |slope (fun y ↦ v (y, t)) θ y| ≤ L := by
          filter_upwards [nhdsWithin_le_nhds hmem_ball, self_mem_nhdsWithin] with y hy hgt
          have hne_y : y - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
          have hlip' := hlip t ht_icc y θ
          have hp1 : (projIcc (x₀ - R) (x₀ + R) hab y : ℝ) = y :=
            congrArg Subtype.val (projIcc_of_mem hab hy)
          have hp2 : (projIcc (x₀ - R) (x₀ + R) hab θ : ℝ) = θ :=
            congrArg Subtype.val (projIcc_of_mem hab hθ_in)
          simp only [hp1, hp2, Real.norm_eq_abs] at hlip'
          rw [slope_def_field, abs_div]
          exact (div_le_iff₀ (abs_pos.mpr hne_y)).mpr hlip'
        exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hslope) hev
      have halg : e' t = px v θ t * e t + (px v θ t - px v (γ t) t) * J t := by
        simp only [e', e]; rw [hmvt]; ring
      rw [halg, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |px v θ t * e t + (px v θ t - px v (γ t) t) * J t|
          ≤ |px v θ t * e t| + |(px v θ t - px v (γ t) t) * J t| := abs_add_le _ _
        _ = |px v θ t| * |e t| + |px v θ t - px v (γ t) t| * J t := by
            rw [abs_mul, abs_mul, abs_of_pos (hJ_pos t)]
        _ ≤ L * |e t| + ε₁ * MJ := add_le_add
            (mul_le_mul_of_nonneg_right hvx_bd (abs_nonneg _))
            (mul_le_mul hvx_diff.le (hJ_le t ht_icc) (hJ_pos t).le hε₁.le)
    intro t ht
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      he_cont he_deriv he0 he_bound t ht
    rw [Real.norm_eq_abs] at hgron
    have hgb : gronwallBound 0 L (ε₁ * MJ) (t - 0) ≤ ε := by
      rw [sub_zero]
      rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
      · rw [← hL0, gronwallBound_K0]
        dsimp only
        rw [zero_add]
        calc ε₁ * MJ * t ≤ ε₁ * MJ * t₁ :=
              mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hε₁.le hMJ_pos.le)
          _ ≤ ε₁ * MJ * gronC := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε₁.le hMJ_pos.le)
              have : (1 : ℝ) ≤ Real.exp (L * t₁) :=
                Real.one_le_exp (mul_nonneg hL_nonneg ht₁.1)
              nlinarith [ht₁.1]
          _ = ε := by simp only [ε₁]; field_simp [hgronC_pos.ne', hMJ_pos.ne']
      · simp only [gronwallBound, hLpos.ne', ↓reduceIte, zero_mul, zero_add]
        have hexp_le : (Real.exp (L * t) - 1) / L ≤ Real.exp (L * t₁) * t₁ := by
          have h1 : Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := by
            have := Real.add_one_le_exp (-(L * t))
            have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (L * t)).le
            rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
            linarith
          have h2 : Real.exp (L * t) - 1 ≤ L * (Real.exp (L * t₁) * t₁) := by
            have h3 : Real.exp (L * t) ≤ Real.exp (L * t₁) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_nonneg)
            calc Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := h1
              _ ≤ (L * t₁) * Real.exp (L * t₁) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hLpos.le) h3
                    (Real.exp_pos _).le (mul_nonneg hLpos.le ht₁.1)
              _ = L * (Real.exp (L * t₁) * t₁) := by ring
          exact (div_le_iff₀ hLpos).mpr (by linarith)
        calc ε₁ * MJ / L * (Real.exp (L * t) - 1)
            = ε₁ * MJ * ((Real.exp (L * t) - 1) / L) := by ring
          _ ≤ ε₁ * MJ * (Real.exp (L * t₁) * t₁) :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hε₁.le hMJ_pos.le)
          _ ≤ ε₁ * MJ * gronC := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε₁.le hMJ_pos.le)
              linarith
          _ = ε := by simp only [ε₁]; field_simp [hgronC_pos.ne', hMJ_pos.ne']
    exact hgron.trans hgb
  -- Step 2: Integral identity `px f (γ t) t * J t = px f x₀ 0 + ∫_0^t px g (γ s) s * J s ds`.
  have hint_id : ∀ t ∈ Icc 0 t₁,
      px f (γ t) t * J t = px f x₀ 0 + ∫ s in (0 : ℝ)..t, px g (γ s) s * J s := by
    intro t ht
    have hftc : ∀ ξ, |ξ - x₀| ≤ 1 →
        f (φ ξ t, t) - f (ξ, 0) = ∫ s in (0 : ℝ)..t, g (φ ξ s, s) := by
      intro ξ hξ
      have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ f (φ ξ r, r)) (g (φ ξ s, s)) s := by
        intro s hs
        have hs' : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hcomp := hasDerivWithinAt_comp_curve_strip hf hsub_t hs' (hφ_deriv ξ hξ s hs')
        have hcomp' : HasDerivWithinAt (fun r ↦ f (φ ξ r, r)) (g (φ ξ s, s)) (Icc 0 t₁) s := by
          simpa [heq (φ ξ s) s (hsub_t hs')] using hcomp
        exact hcomp'.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      have hcont_f : ContinuousOn (fun r ↦ f (φ ξ r, r)) (Icc 0 t) :=
        hf.continuousOn.comp
          ((ODE.continuousOn_nonautFlow h0_mem hcont_F hlip ξ).prodMk continuousOn_id |>.mono
            (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ mem_strip_iff.mpr (hsub_t (Icc_subset_Icc_right ht.2 hs)))
      have hcont_g : ContinuousOn (fun s ↦ g (φ ξ s, s)) (uIcc 0 t) :=
        hg.continuousOn.comp
          ((ODE.continuousOn_nonautFlow h0_mem hcont_F hlip ξ).prodMk continuousOn_id |>.mono
            (uIcc_subset_Icc h0_mem ht))
          (fun s hs ↦ mem_strip_iff.mpr (hsub_t (uIcc_subset_Icc h0_mem ht hs)))
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_f hd
        hcont_g.intervalIntegrable
      have h0_eq : φ ξ 0 = ξ := ODE.nonautFlow_init F h0_mem ξ
      rw [h0_eq] at hres
      exact hres.symm
    have hlhs : Tendsto (fun h ↦ (f (φ (x₀ + h) t, t) - f (γ t, t)) / h)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (px f (γ t) t * J t)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hfx_cont : ContinuousAt (fun ξ ↦ px f ξ t) (γ t) := by
        have hc : ContinuousOn (fun ξ ↦ px f ξ t) univ :=
          (continuousOn_px_strip hf).comp (continuousOn_id.prodMk continuousOn_const)
            (fun ξ _ ↦ mem_strip_iff.mpr (hsub_t ht))
        exact hc.continuousAt univ_mem
      set Mfx : ℝ := |px f (γ t) t| + 1
      have hMfx_pos : 0 < Mfx := by positivity
      obtain ⟨δ_fx, hδ_fx, hfx_mod⟩ := Metric.continuousAt_iff.mp hfx_cont
        (ε / (2 * (MJ + 1))) (div_pos hε (by positivity))
      obtain ⟨δ_q, hδ_q, _, hq_mod⟩ := hq_unif (min 1 (ε / (2 * Mfx)))
        (lt_min zero_lt_one (div_pos hε (by positivity)))
      set δ : ℝ := min δ_q (δ_fx / (Real.exp (L * t₁) + 1))
      refine ⟨δ, lt_min hδ_q (div_pos hδ_fx (by positivity)), fun h hne hh ↦ ?_⟩
      have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh
      have hh_q : |h| < δ_q := hh_abs.trans_le (min_le_left _ _)
      have hne0 : h ≠ 0 := hne
      obtain ⟨θ, hθ_mem, hmvt⟩ := exists_mvt_x hf (hsub_t ht) (γ t) (φ (x₀ + h) t)
      have hθ_dist : dist θ (γ t) < δ_fx := by
        have h1 : |θ - γ t| ≤ |φ (x₀ + h) t - γ t| := by
          rcases le_total (γ t) (φ (x₀ + h) t) with hle | hle
          · rw [uIcc_of_le hle] at hθ_mem
            rw [abs_of_nonneg (sub_nonneg.mpr hθ_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hθ_mem.2]
          · rw [uIcc_of_ge hle] at hθ_mem
            rw [abs_of_nonpos (sub_nonpos.mpr hθ_mem.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hθ_mem.1]
        have h2 : |h| < δ_fx / (Real.exp (L * t₁) + 1) := hh_abs.trans_le (min_le_right _ _)
        rw [Real.dist_eq]
        calc |θ - γ t| ≤ |φ (x₀ + h) t - γ t| := h1
          _ ≤ |h| * Real.exp (L * t₁) := hdist_φ h t ht
          _ ≤ |h| * (Real.exp (L * t₁) + 1) := by nlinarith [abs_nonneg h]
          _ < δ_fx := (lt_div_iff₀ (by positivity)).mp h2
      have hfx_err : |px f θ t - px f (γ t) t| < ε / (2 * (MJ + 1)) := by
        simpa [Real.dist_eq] using hfx_mod hθ_dist
      have hq_err := hq_mod h hne0 hh_q t ht
      have hq_le1 : |(φ (x₀ + h) t - γ t) / h - J t| ≤ 1 := hq_err.trans (min_le_left _ _)
      have hq_le_eps : |(φ (x₀ + h) t - γ t) / h - J t| ≤ ε / (2 * Mfx) :=
        hq_err.trans (min_le_right _ _)
      have hq_abs : |(φ (x₀ + h) t - γ t) / h| ≤ MJ + 1 := by
        have := abs_sub_abs_le_abs_sub ((φ (x₀ + h) t - γ t) / h) (J t)
        rw [abs_of_pos (hJ_pos t)] at this
        linarith [hJ_le t ht]
      rw [Real.dist_eq, hmvt, mul_div_assoc]
      have hsplit : px f θ t * ((φ (x₀ + h) t - γ t) / h) - px f (γ t) t * J t =
          (px f θ t - px f (γ t) t) * ((φ (x₀ + h) t - γ t) / h) +
            px f (γ t) t * ((φ (x₀ + h) t - γ t) / h - J t) := by ring
      rw [hsplit]
      have ht1' : |(px f θ t - px f (γ t) t) * ((φ (x₀ + h) t - γ t) / h)| < ε / 2 := by
        rw [abs_mul]
        calc |px f θ t - px f (γ t) t| * |(φ (x₀ + h) t - γ t) / h|
            ≤ |px f θ t - px f (γ t) t| * (MJ + 1) :=
              mul_le_mul_of_nonneg_left hq_abs (abs_nonneg _)
          _ < (ε / (2 * (MJ + 1))) * (MJ + 1) :=
              mul_lt_mul_of_pos_right hfx_err (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : MJ + 1 ≠ 0)]
      have ht2' : |px f (γ t) t * ((φ (x₀ + h) t - γ t) / h - J t)| ≤ ε / 2 := by
        rw [abs_mul]
        calc |px f (γ t) t| * |(φ (x₀ + h) t - γ t) / h - J t|
            ≤ Mfx * (ε / (2 * Mfx)) := mul_le_mul (by linarith) hq_le_eps (abs_nonneg _) hMfx_pos.le
          _ = ε / 2 := by field_simp [hMfx_pos.ne']
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hrhs_init : Tendsto (fun h ↦ (f (x₀ + h, 0) - f (x₀, 0)) / h)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (px f x₀ 0)) := by
      have hd := contDiffOn_strip_hasDerivAt_px hf (hsub_t h0_mem) (x := x₀)
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      simpa [smul_eq_mul, div_eq_inv_mul] using hd
    have hrhs_int : Tendsto
        (fun h ↦ ((∫ s in (0 : ℝ)..t, g (φ (x₀ + h) s, s)) - ∫ s in (0 : ℝ)..t, g (γ s, s)) / h)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (∫ s in (0 : ℝ)..t, px g (γ s) s * J s)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set Tfac : ℝ := t₁ + 1
      have hTfac : 0 < Tfac := by linarith [ht₁.1]
      set ε_g : ℝ := ε / (2 * Tfac * (MJ + 1))
      have hε_g : 0 < ε_g := div_pos hε (by positivity)
      rw [Metric.uniformContinuousOn_iff] at huc_gx
      obtain ⟨δ_g, hδ_g, hgx_mod⟩ := huc_gx ε_g hε_g
      obtain ⟨δ_q, hδ_q, _, hq_mod⟩ := hq_unif (min 1 (ε / (2 * Tfac * Mg)))
        (lt_min zero_lt_one (div_pos hε (by positivity)))
      set δ : ℝ := min (min δ_q 1) (δ_g / (Real.exp (L * t₁) + 1))
      refine ⟨δ, lt_min (lt_min hδ_q zero_lt_one) (div_pos hδ_g (by positivity)), fun h hne hh ↦ ?_⟩
      have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh
      have hh_q : |h| < δ_q := hh_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hh1 : |h| ≤ 1 := (hh_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
      have hne0 : h ≠ 0 := hne
      have hint_h : IntervalIntegrable (fun s ↦ g (φ (x₀ + h) s, s)) MeasureTheory.volume 0 t :=
        (hg.continuousOn.comp
          ((ODE.continuousOn_nonautFlow h0_mem hcont_F hlip (x₀ + h)).prodMk continuousOn_id |>.mono
            (uIcc_subset_Icc h0_mem ht))
          (fun s hs ↦ mem_strip_iff.mpr (hsub_t (uIcc_subset_Icc h0_mem ht hs)))).intervalIntegrable
      have hint_0 : IntervalIntegrable (fun s ↦ g (γ s, s)) MeasureTheory.volume 0 t :=
        (hg.continuousOn.comp
          ((hγ_cont.prodMk continuousOn_id).mono (uIcc_subset_Icc h0_mem ht))
          (fun s hs ↦ mem_strip_iff.mpr (hsub_t (uIcc_subset_Icc h0_mem ht hs)))).intervalIntegrable
      have hint_lim : IntervalIntegrable (fun s ↦ px g (γ s) s * J s) MeasureTheory.volume 0 t :=
        ((hcont_gxγ.mul hJ_cont).mono (uIcc_subset_Icc h0_mem ht)).intervalIntegrable
      have hrew : ((∫ s in (0 : ℝ)..t, g (φ (x₀ + h) s, s)) - ∫ s in (0 : ℝ)..t, g (γ s, s)) / h -
          ∫ s in (0 : ℝ)..t, px g (γ s) s * J s =
          ∫ s in (0 : ℝ)..t,
            ((g (φ (x₀ + h) s, s) - g (γ s, s)) / h - px g (γ s) s * J s) := by
        rw [← intervalIntegral.integral_sub hint_h hint_0, ← intervalIntegral.integral_div,
          ← intervalIntegral.integral_sub ((hint_h.sub hint_0).div_const h) hint_lim]
      rw [Real.dist_eq, hrew]
      have hbd_int : ∀ s ∈ uIoc 0 t,
          ‖(g (φ (x₀ + h) s, s) - g (γ s, s)) / h - px g (γ s) s * J s‖ ≤ ε / Tfac := by
        intro s hs
        have hs' : s ∈ Icc 0 t₁ := (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem ht)) hs
        obtain ⟨θ, hθ_mem, hmvt⟩ := exists_mvt_x hg (hsub_t hs') (γ s) (φ (x₀ + h) s)
        have hγ_in : γ s ∈ Icc (x₀ - R) (x₀ + R) := by
          rw [hγ_eq s hs']; exact hφ_in x₀ (by simp) s hs'
        have hφ_in' : φ (x₀ + h) s ∈ Icc (x₀ - R) (x₀ + R) :=
          hφ_in (x₀ + h) (by simpa using hh1) s hs'
        have hθ_in : θ ∈ Icc (x₀ - R) (x₀ + R) := uIcc_subset_Icc hγ_in hφ_in' hθ_mem
        have hθ_dist : dist (θ, s) (γ s, s) < δ_g := by
          have h1 : |θ - γ s| ≤ |φ (x₀ + h) s - γ s| := by
            rcases le_total (γ s) (φ (x₀ + h) s) with hle | hle
            · rw [uIcc_of_le hle] at hθ_mem
              rw [abs_of_nonneg (sub_nonneg.mpr hθ_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hθ_mem.2]
            · rw [uIcc_of_ge hle] at hθ_mem
              rw [abs_of_nonpos (sub_nonpos.mpr hθ_mem.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hθ_mem.1]
          have h2 : |h| < δ_g / (Real.exp (L * t₁) + 1) := hh_abs.trans_le (min_le_right _ _)
          have h3 : |θ - γ s| < δ_g :=
            calc |θ - γ s| ≤ |φ (x₀ + h) s - γ s| := h1
              _ ≤ |h| * Real.exp (L * t₁) := hdist_φ h s hs'
              _ ≤ |h| * (Real.exp (L * t₁) + 1) := by nlinarith [abs_nonneg h]
              _ < δ_g := (lt_div_iff₀ (by positivity)).mp h2
          simpa [Prod.dist_eq, Real.dist_eq] using h3
        have hgx_err : |px g θ s - px g (γ s) s| < ε_g := by
          simpa [Real.dist_eq] using hgx_mod (θ, s) ⟨hθ_in, hs'⟩ (γ s, s) ⟨hγ_in, hs'⟩ hθ_dist
        have hq_err := hq_mod h hne0 hh_q s hs'
        have hq_le1 : |(φ (x₀ + h) s - γ s) / h - J s| ≤ 1 := hq_err.trans (min_le_left _ _)
        have hq_le_e : |(φ (x₀ + h) s - γ s) / h - J s| ≤ ε / (2 * Tfac * Mg) :=
          hq_err.trans (min_le_right _ _)
        have hq_abs : |(φ (x₀ + h) s - γ s) / h| ≤ MJ + 1 := by
          have := abs_sub_abs_le_abs_sub ((φ (x₀ + h) s - γ s) / h) (J s)
          rw [abs_of_pos (hJ_pos s)] at this
          linarith [hJ_le s hs']
        have hgx_bd : |px g (γ s) s| ≤ Mg := by
          have hMg_s : |px g (γ s) s| ≤ Mg₀ := by
            simpa [Real.norm_eq_abs] using hMg₀ (γ s, s) ⟨hγ_in, hs'⟩
          exact hMg_s.trans (le_max_left _ _)
        rw [Real.norm_eq_abs, hmvt, mul_div_assoc]
        have hsplit : px g θ s * ((φ (x₀ + h) s - γ s) / h) - px g (γ s) s * J s =
            (px g θ s - px g (γ s) s) * ((φ (x₀ + h) s - γ s) / h) +
              px g (γ s) s * ((φ (x₀ + h) s - γ s) / h - J s) := by ring
        rw [hsplit]
        have ht1' : |(px g θ s - px g (γ s) s) * ((φ (x₀ + h) s - γ s) / h)| ≤
            ε / (2 * Tfac) := by
          rw [abs_mul]
          calc |px g θ s - px g (γ s) s| * |(φ (x₀ + h) s - γ s) / h|
              ≤ ε_g * (MJ + 1) := mul_le_mul hgx_err.le hq_abs (abs_nonneg _) hε_g.le
            _ = ε / (2 * Tfac) := by
                simp only [ε_g]; field_simp [hTfac.ne', (by positivity : MJ + 1 ≠ 0)]
        have ht2' : |px g (γ s) s * ((φ (x₀ + h) s - γ s) / h - J s)| ≤ ε / (2 * Tfac) := by
          rw [abs_mul]
          calc |px g (γ s) s| * |(φ (x₀ + h) s - γ s) / h - J s|
              ≤ Mg * (ε / (2 * Tfac * Mg)) :=
                mul_le_mul hgx_bd hq_le_e (abs_nonneg _) hMg_pos.le
            _ = ε / (2 * Tfac) := by field_simp [hTfac.ne', hMg_pos.ne']
        have hsum_eps : ε / (2 * Tfac) + ε / (2 * Tfac) = ε / Tfac := by
          field_simp [hTfac.ne']; ring
        exact (abs_add_le _ _).trans (by linarith)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      rw [Real.norm_eq_abs] at hnorm
      have ht_le : |t - 0| < Tfac := by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
      calc |∫ s in (0 : ℝ)..t, ((g (φ (x₀ + h) s, s) - g (γ s, s)) / h - px g (γ s) s * J s)|
          ≤ (ε / Tfac) * |t - 0| := hnorm
        _ < (ε / Tfac) * Tfac := mul_lt_mul_of_pos_left ht_le (div_pos hε hTfac)
        _ = ε := div_mul_cancel₀ ε hTfac.ne'
    have hsum := hrhs_init.add hrhs_int
    have hev_eq : (fun h ↦ (f (φ (x₀ + h) t, t) - f (γ t, t)) / h) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        (fun h ↦ (f (x₀ + h, 0) - f (x₀, 0)) / h +
          ((∫ s in (0 : ℝ)..t, g (φ (x₀ + h) s, s)) - ∫ s in (0 : ℝ)..t, g (γ s, s)) / h) := by
      have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hball] with h hh
      have hh1 : |h| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        exact hh.le
      have h1 := hftc (x₀ + h) (by simpa using hh1)
      have h0 := hftc x₀ (by simp)
      have hγ_int : ∫ s in (0 : ℝ)..t, g (γ s, s) = ∫ s in (0 : ℝ)..t, g (φ x₀ s, s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [hγ_eq s (uIcc_subset_Icc h0_mem ht hs)]
      rw [hγ_int, ← h1, ← h0, hγ_eq t ht]
      ring
    exact tendsto_nhds_unique (hlhs.congr' hev_eq) hsum
  -- Step 3: Differentiate the integral identity and divide by `J t > 0`.
  intro t ht
  have hint_d : HasDerivWithinAt (fun r ↦ px f x₀ 0 + ∫ s in (0 : ℝ)..r, px g (γ s) s * J s)
      (px g (γ t) t * J t) (Icc 0 t₁) t := by
    have hcont_prod : ContinuousOn (fun s ↦ px g (γ s) s * J s) (Icc 0 t₁) :=
      hcont_gxγ.mul hJ_cont
    have hd := integral_hasDerivWithinAt_Icc ht₁_pos hcont_prod ht
    simpa [zero_add] using (hasDerivWithinAt_const t (Icc 0 t₁) (px f x₀ 0)).fun_add hd
  have hprod_d : HasDerivWithinAt (fun r ↦ px f (γ r) r * J r)
      (px g (γ t) t * J t) (Icc 0 t₁) t :=
    hint_d.congr (fun s hs ↦ hint_id s hs) (hint_id t ht)
  have hdiv := hprod_d.fun_div (hJ_deriv t ht) (hJ_pos t).ne'
  have hcongr : HasDerivWithinAt (fun r ↦ px f (γ r) r)
      ((px g (γ t) t * J t * J t - px f (γ t) t * J t * (px v (γ t) t * J t)) / J t ^ 2)
      (Icc 0 t₁) t :=
    hdiv.congr (fun s _ ↦ (mul_div_cancel_right₀ _ (hJ_pos s).ne').symm)
      (mul_div_cancel_right₀ _ (hJ_pos t).ne').symm
  refine hcongr.congr_deriv ?_
  have hJne : J t ≠ 0 := (hJ_pos t).ne'
  field_simp [hJne]

end Papers.arxiv_2201_07957

end
