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

public import Papers.arxiv_2201_07957.StripCalculus

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Characteristic Curves and Compact-Triangle Maximum Principle

Constructs forward and backward characteristic curves on compact time slices `[0, t₁]` via
clamped nonautonomous ODE flows (`ODE.nonautFlow`) and proves the finite-speed compact-triangle
maximum principle for coupled characteristic differential inequalities `U' ≤ b V`, `V^ ≤ b U`.

## Main declarations
- `Papers.arxiv_2201_07957.IsEulerSolution.exists_soundSpeed_bound`: Uniform upper bound on
  Lagrangian sound speed on `[0, t₁]`.
- `Papers.arxiv_2201_07957.clamped_field_props`: Continuity and global spatial Lipschitz
  regularity of a `C¹` velocity field clamped to a spatial interval `[a, b]`.
- `Papers.arxiv_2201_07957.exists_char_curve`, `IsEulerSolution.exists_fwd_char`,
  `IsEulerSolution.exists_bwd_char`: Existence of characteristic curves through any `(x₀, t₀)`.
- `Papers.arxiv_2201_07957.hyperbolic_nonpos_of_le`: Compact-triangle maximum principle for
  coupled characteristic inequalities.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 characteristic curves
  `dx_±/dt = ±c`; Section 3.1 Step 2 continuity argument at `\eqref{4.20}`.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter

/-! ### Bounded sound speed and characteristic curve construction -/

/-- Uniform upper bound on the Lagrangian sound speed on any compact time slice `[0, t₁]`. -/
theorem IsEulerSolution.exists_soundSpeed_bound {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) :
    ∃ Cmax > 0, ∀ x, ∀ t ∈ Icc 0 t₁, soundSpeed K γ (τ (x, t)) ≤ Cmax := by
  obtain ⟨δ, hδ, hinf⟩ := h.inf_pos_τ t₁ ht₁
  refine ⟨soundSpeed K γ δ, soundSpeed_pos hK hγ hδ, fun x t ht ↦ ?_⟩
  rw [soundSpeed_apply, soundSpeed_apply]
  have hτ : δ ≤ τ (x, t) := hinf x t ht
  have hτpos : 0 < τ (x, t) := lt_of_lt_of_le hδ hτ
  have hpow : τ (x, t) ^ (-(γ + 1) / 2) ≤ δ ^ (-(γ + 1) / 2) := by
    have hle : (τ (x, t))⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hτ
    calc (τ (x, t)) ^ (-(γ + 1) / 2) = ((τ (x, t))⁻¹) ^ ((γ + 1) / 2) := by
          rw [Real.inv_rpow hτpos.le, ← Real.rpow_neg hτpos.le]; congr 1; ring
      _ ≤ (δ⁻¹) ^ ((γ + 1) / 2) :=
          Real.rpow_le_rpow (inv_nonneg.mpr hτpos.le) hle (by linarith)
      _ = δ ^ (-(γ + 1) / 2) := by
          rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]; congr 1; ring
  exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)

/-- Projection onto a closed interval `[a, b]` is 1-Lipschitz. -/
private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)| ≤ |x - y| := by
  have hstep : ∀ u v : ℝ, max a (min b u) - max a (min b v) ≤ |u - v| := fun u v ↦ by
    have habs : 0 ≤ |u - v| := abs_nonneg _
    have hvu : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have hmin : min b u ≤ min b v + |u - v| := by
      rcases le_total b v with hbv | hvb
      · rw [min_eq_left hbv]; exact (min_le_left b u).trans (by linarith)
      · rw [min_eq_right hvb]; exact (min_le_right b u).trans hvu
    have hmax : max a (min b u) ≤ max a (min b v) + |u - v| := by
      refine max_le ?_ ?_
      · exact (le_max_left a _).trans (by linarith)
      · exact hmin.trans (by linarith [le_max_right a (min b v)])
    linarith
  simp only [coe_projIcc]
  rw [abs_le]
  exact ⟨by have := hstep y x; rw [abs_sub_comm] at this; linarith, hstep x y⟩

/-- Clamping a `C¹` velocity field `v` on `strip T` to `[a, b] × [0, t₁]` yields a continuous,
globally spatially Lipschitz, bounded vector field on `[0, t₁] × ℝ`. -/
theorem clamped_field_props {T t₁ Cmax a b : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (strip T)) (ht₁ : t₁ ∈ Ico 0 T) (hab : a ≤ b)
    (hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |v (x, t)| ≤ Cmax) :
    let F : ℝ → ℝ → ℝ := fun t x ↦ v (projIcc a b hab x, t)
    ContinuousOn (Function.uncurry F) (Icc 0 t₁ ×ˢ univ) ∧
    (∃ L ≥ 0, ∀ t ∈ Icc 0 t₁, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) ∧
    (∀ t ∈ Icc 0 t₁, ∀ x, |F t x| ≤ Cmax) := by
  intro F
  have hsub : Icc a b ×ˢ Icc 0 t₁ ⊆ strip T := fun p hp ↦
    mem_strip_iff.mpr ⟨hp.2.1, lt_of_le_of_lt hp.2.2 ht₁.2⟩
  have hcont_F : ContinuousOn (Function.uncurry F) (Icc 0 t₁ ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ ((projIcc a b hab p.2 : ℝ), p.1))
        (Icc 0 t₁ ×ˢ univ) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).continuousOn.prodMk
        continuous_fst.continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ ((projIcc a b hab p.2 : ℝ), p.1))
        (Icc 0 t₁ ×ˢ univ) (strip T) := fun p hp ↦
      mem_strip_iff.mpr ⟨hp.1.1, lt_of_le_of_lt hp.1.2 ht₁.2⟩
    exact hv.continuousOn.comp hmap hmaps
  have hcomp : IsCompact (Icc a b ×ˢ Icc 0 t₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L₀, hL₀⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_px_strip hv).mono hsub)
  set L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hlip : ∀ t ∈ Icc 0 t₁, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖ := by
    intro t ht x y
    have ht' : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    have hdiff : ∀ z ∈ Icc a b,
        HasDerivWithinAt (fun ξ ↦ v (ξ, t)) (px v z t) (Icc a b) z := fun z _ ↦
      (contDiffOn_strip_hasDerivAt_px hv ht').hasDerivWithinAt
    have hbd : ∀ z ∈ Icc a b, ‖px v z t‖ ≤ L := fun z hz ↦
      (hL₀ (z, t) ⟨hz, ht⟩).trans (le_max_left _ _)
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
      (projIcc a b hab y).2 (projIcc a b hab x).2
    have hproj : ‖(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)‖ ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using abs_projIcc_sub_le hab x y
    calc ‖F t x - F t y‖
        ≤ L * ‖(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)‖ := hmvt
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hproj hL_nonneg
  exact ⟨hcont_F, ⟨L, hL_nonneg, hlip⟩, fun t ht x ↦ hv_bdd _ t ht⟩

/-- Existence of a characteristic curve `γ` solving `γ'(t) = v(γ(t), t)` on `[0, t₁]` through
`(x₀, t₀)` with speed bound `|γ(t) - x₀| ≤ Cmax |t - t₀|`. -/
theorem exists_char_curve {T t₁ Cmax x₀ t₀ : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (strip T)) (ht₁ : t₁ ∈ Ico 0 T) (hC : 0 ≤ Cmax)
    (hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |v (x, t)| ≤ Cmax) (ht₀ : t₀ ∈ Icc 0 t₁) :
    ∃ γ : ℝ → ℝ,
      γ t₀ = x₀ ∧
      ContinuousOn γ (Icc 0 t₁) ∧
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ (v (γ t, t)) (Icc 0 t₁) t) ∧
      (∀ t ∈ Icc 0 t₁, |γ t - x₀| ≤ Cmax * |t - t₀|) := by
  set R : ℝ := Cmax * t₁ + 1
  have hR : 0 < R := by nlinarith [ht₁.1]
  have hab : x₀ - R ≤ x₀ + R := by linarith
  set F : ℝ → ℝ → ℝ := fun t x ↦ v (projIcc (x₀ - R) (x₀ + R) hab x, t)
  obtain ⟨hcont_F, ⟨L, _, hlip⟩, hF_bdd⟩ := clamped_field_props hv ht₁ hab hv_bdd
  set γ : ℝ → ℝ := ODE.nonautFlow F 0 t₁ t₀ x₀
  have hinit : γ t₀ = x₀ := ODE.nonautFlow_init F ht₀ x₀
  have hcont : ContinuousOn γ (Icc 0 t₁) :=
    ODE.continuousOn_nonautFlow ht₀ hcont_F hlip x₀
  have hbound : ∀ t ∈ Icc 0 t₁, |γ t - x₀| ≤ Cmax * |t - t₀| := by
    intro t ht
    have hint := ODE.nonautFlow_eq_integral ht₀ hcont_F hlip x₀ ht
    have hsub : γ t - x₀ = ∫ s in t₀..t, F s (γ s) := by linarith
    rw [hsub]
    have hle : ‖∫ s in t₀..t, F s (γ s)‖ ≤ Cmax * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs' : s ∈ Icc 0 t₁ :=
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht)) hs
      simpa [Real.norm_eq_abs] using hF_bdd s hs' (γ s)
    simpa [Real.norm_eq_abs] using hle
  have hderiv : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ (v (γ t, t)) (Icc 0 t₁) t := by
    intro t ht
    have hd := ODE.hasDerivWithinAt_nonautFlow ht₀ hcont_F hlip x₀ ht
    have hdist : |γ t - x₀| ≤ R := by
      have habs : |t - t₀| ≤ t₁ := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
      calc |γ t - x₀| ≤ Cmax * |t - t₀| := hbound t ht
        _ ≤ Cmax * t₁ := mul_le_mul_of_nonneg_left habs hC
        _ ≤ R := by linarith
    have hmem : γ t ∈ Icc (x₀ - R) (x₀ + R) := by
      rw [mem_Icc]; constructor <;> linarith [(abs_le.mp hdist).1, (abs_le.mp hdist).2]
    have hproj : (projIcc (x₀ - R) (x₀ + R) hab (γ t) : ℝ) = γ t :=
      congrArg Subtype.val (projIcc_of_mem hab hmem)
    exact hd.congr_deriv (by simp only [F, γ, hproj])
  exact ⟨γ, hinit, hcont, hderiv, hbound⟩

/-- Existence of a forward characteristic curve `x₊'(t) = c(τ(x₊(t), t))` on `[0, t₁]` through
`(x₀, t₀)`. -/
theorem IsEulerSolution.exists_fwd_char {K γ α lam T t₁ x₀ t₀ : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T) (ht₀ : t₀ ∈ Icc 0 t₁) :
    ∃ x_fwd : ℝ → ℝ,
      x_fwd t₀ = x₀ ∧
      ContinuousOn x_fwd (Icc 0 t₁) ∧
      ∀ t ∈ Icc 0 t₁, HasDerivWithinAt x_fwd (soundSpeed K γ (τ (x_fwd t, t))) (Icc 0 t₁) t := by
  obtain ⟨Cmax, hC, hbdd⟩ := h.exists_soundSpeed_bound hK hγ ht₁
  have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
    rw [abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩))]
    exact hbdd x t ht
  obtain ⟨x_fwd, h1, h2, h3, _⟩ :=
    exists_char_curve h.contDiffOn_soundSpeed ht₁ hC.le hv_bdd ht₀
  exact ⟨x_fwd, h1, h2, h3⟩

/-- Existence of a backward characteristic curve `x₋'(t) = -c(τ(x₋(t), t))` on `[0, t₁]` through
`(x₀, t₀)`. -/
theorem IsEulerSolution.exists_bwd_char {K γ α lam T t₁ x₀ t₀ : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T) (ht₀ : t₀ ∈ Icc 0 t₁) :
    ∃ x_bwd : ℝ → ℝ,
      x_bwd t₀ = x₀ ∧
      ContinuousOn x_bwd (Icc 0 t₁) ∧
      ∀ t ∈ Icc 0 t₁, HasDerivWithinAt x_bwd (-soundSpeed K γ (τ (x_bwd t, t))) (Icc 0 t₁) t := by
  obtain ⟨Cmax, hC, hbdd⟩ := h.exists_soundSpeed_bound hK hγ ht₁
  have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |-soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
    rw [abs_neg,
      abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩))]
    exact hbdd x t ht
  obtain ⟨x_bwd, h1, h2, h3, _⟩ :=
    exists_char_curve h.contDiffOn_soundSpeed.neg ht₁ hC.le hv_bdd ht₀
  exact ⟨x_bwd, h1, h2, h3⟩

/-! ### Compact-triangle hyperbolic maximum principle -/

/-- Left derivative of a function attaining a maximum on `[0, t₀]` at `t₀ > 0` is nonnegative. -/
private lemma deriv_nonneg_of_max_right {f : ℝ → ℝ} {t₀ d : ℝ} (ht₀ : 0 < t₀)
    (hmax : ∀ s ∈ Icc 0 t₀, f s ≤ f t₀) (hd : HasDerivWithinAt f d (Icc 0 t₀) t₀) :
    0 ≤ d := by
  have hslope : Tendsto (slope f t₀) (nhdsWithin t₀ (Ico 0 t₀)) (nhds d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono Ico_subset_Icc_self)
    rwa [sdiff_singleton_eq_self (right_notMem_Ico : t₀ ∉ Ico 0 t₀)] at h
  have hne : NeBot (nhdsWithin t₀ (Ico 0 t₀)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀.ne]
    exact ⟨ht₀.le, le_rfl⟩
  have hnonneg : ∀ᶠ s in nhdsWithin t₀ (Ico 0 t₀), 0 ≤ slope f t₀ s := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    rw [slope_def_field]
    have h1 : s - t₀ < 0 := sub_neg.mpr hs.2
    have h2 : f s - f t₀ ≤ 0 := sub_nonpos.mpr (hmax s (Ico_subset_Icc_self hs))
    exact div_nonneg_of_nonpos h2 h1.le
  exact ge_of_tendsto hslope hnonneg

/-- Compact-triangle hyperbolic maximum principle: if `U, V` are continuous on `strip T`,
nonpositive at `t = 0`, and satisfy `U' ≤ b(t) V` along forward characteristics and
`V^ ≤ b(t) U` along backward characteristics with `b ≥ 0` continuous, then `U ≤ 0` and `V ≤ 0`
everywhere on `strip T`. -/
theorem hyperbolic_nonpos_of_le {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u U V : ℝ × ℝ → ℝ}
    {b : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hU_cont : ContinuousOn U (strip T)) (hV_cont : ContinuousOn V (strip T))
    (hb_cont : ContinuousOn b (Ico 0 T)) (hb_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ b t)
    (hU0 : ∀ x, U (x, 0) ≤ 0) (hV0 : ∀ x, V (x, 0) ≤ 0)
    (hU_ineq : ∀ t₁ ∈ Ico 0 T, ∀ γ_f : ℝ → ℝ,
      ContinuousOn γ_f (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) →
      ∀ t ∈ Ioc 0 t₁, ∃ d,
        HasDerivWithinAt (fun s ↦ U (γ_f s, s)) d (Icc 0 t₁) t ∧ d ≤ b t * V (γ_f t, t))
    (hV_ineq : ∀ t₁ ∈ Ico 0 T, ∀ γ_b : ℝ → ℝ,
      ContinuousOn γ_b (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) →
      ∀ t ∈ Ioc 0 t₁, ∃ d,
        HasDerivWithinAt (fun s ↦ V (γ_b s, s)) d (Icc 0 t₁) t ∧ d ≤ b t * U (γ_b t, t)) :
    ∀ x, ∀ t ∈ Ico 0 T, U (x, t) ≤ 0 ∧ V (x, t) ≤ 0 := by
  intro x_star t_star ht_star
  rcases eq_or_lt_of_le ht_star.1 with rfl | ht_pos
  · exact ⟨hU0 x_star, hV0 x_star⟩
  obtain ⟨Cmax, hC, hsound⟩ := h.exists_soundSpeed_bound hK hγ ht_star
  have hsub_t : Icc 0 t_star ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht_star.2⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb_cont.mono hsub_t)
  set B : ℝ := max B₀ 0
  have hB_le : ∀ t ∈ Icc 0 t_star, b t ≤ B := fun t ht ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB₀ t ht)).trans (le_max_left _ _)
  set D : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 t_star ∧ |p.1 - x_star| ≤ Cmax * (t_star - p.2)}
  have hD_sub_strip : D ⊆ strip T := fun p hp ↦ mem_strip_iff.mpr (hsub_t hp.1)
  have hD_compact : IsCompact D := by
    have hrect : IsCompact (Icc (x_star - Cmax * t_star) (x_star + Cmax * t_star) ×ˢ
        Icc 0 t_star) := isCompact_Icc.prod isCompact_Icc
    refine hrect.of_isClosed_subset ?_ ?_
    · exact (isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const))
          (continuous_const.mul (continuous_const.sub continuous_snd)))
    · intro p hp
      have h1 : |p.1 - x_star| ≤ Cmax * t_star := by
        calc |p.1 - x_star| ≤ Cmax * (t_star - p.2) := hp.2
          _ ≤ Cmax * t_star := by nlinarith [hp.1.1, hC]
      exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩, hp.1⟩
  have hD_nonempty : D.Nonempty :=
    ⟨(x_star, t_star), ⟨⟨ht_star.1, le_rfl⟩, by simp⟩⟩
  set wExp : ℝ → ℝ := fun t ↦ Real.exp (-(B + 1) * t)
  set Mfun : ℝ × ℝ → ℝ := fun p ↦ max (wExp p.2 * U p) (wExp p.2 * V p)
  have hM_cont : ContinuousOn Mfun D := by
    have hw : ContinuousOn (fun p : ℝ × ℝ ↦ wExp p.2) D :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    exact (hw.mul (hU_cont.mono hD_sub_strip)).sup (hw.mul (hV_cont.mono hD_sub_strip))
  obtain ⟨⟨x₀, t₀⟩, hp₀_mem, hp₀_max⟩ := hD_compact.exists_isMaxOn hD_nonempty hM_cont
  set Mstar : ℝ := Mfun (x₀, t₀)
  have hMstar_nonpos : Mstar ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have ht₀_pos : 0 < t₀ := by
      have hle0 : (0 : ℝ) ≤ t₀ := hp₀_mem.1.1
      rcases eq_or_lt_of_le hle0 with ht0 | ht0
      · exfalso
        have hU0' : wExp t₀ * U (x₀, t₀) ≤ 0 := by
          rw [← ht0]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hU0 x₀)
        have hV0' : wExp t₀ * V (x₀, t₀) ≤ 0 := by
          rw [← ht0]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hV0 x₀)
        have : Mstar ≤ 0 := max_le hU0' hV0'
        linarith
      · exact ht0
    have hw_deriv : HasDerivWithinAt wExp (-(B + 1) * wExp t₀) (Icc 0 t_star) t₀ := by
      have hlin : HasDerivAt (fun t ↦ -(B + 1) * t) (-(B + 1)) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (-(B + 1))
      have hd : HasDerivAt wExp (Real.exp (-(B + 1) * t₀) * -(B + 1)) t₀ :=
        (Real.hasDerivAt_exp (-(B + 1) * t₀)).comp t₀ hlin
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
    have hstay : ∀ γ : ℝ → ℝ, γ t₀ = x₀ →
        (∀ s ∈ Icc 0 t_star, |γ s - x₀| ≤ Cmax * |s - t₀|) →
        ∀ s ∈ Icc 0 t₀, (γ s, s) ∈ D := by
      intro γ hγ0 hγb s hs
      have hs' : s ∈ Icc 0 t_star := ⟨hs.1, hs.2.trans hp₀_mem.1.2⟩
      refine ⟨hs', ?_⟩
      have habs : |s - t₀| = t₀ - s := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; ring
      have h1 : |γ s - x₀| ≤ Cmax * (t₀ - s) := by simpa [habs] using hγb s hs'
      calc |γ s - x_star| = |(γ s - x₀) + (x₀ - x_star)| := by ring_nf
        _ ≤ |γ s - x₀| + |x₀ - x_star| := abs_add_le _ _
        _ ≤ Cmax * (t₀ - s) + Cmax * (t_star - t₀) := add_le_add h1 hp₀_mem.2
        _ = Cmax * (t_star - s) := by ring
    rcases max_choice (wExp t₀ * U (x₀, t₀)) (wExp t₀ * V (x₀, t₀)) with hUmax | hVmax
    · have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t_star, |soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
        rw [abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t (hsub_t ht)))]
        exact hsound x t ht
      obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv, hγ_bd⟩ :=
        exists_char_curve h.contDiffOn_soundSpeed ht_star hC.le hv_bdd hp₀_mem.1
      obtain ⟨d, hdU, hd_le⟩ :=
        hU_ineq t_star ht_star γ_f hγ_cont hγ_deriv t₀ ⟨ht₀_pos, hp₀_mem.1.2⟩
      have hprod : HasDerivWithinAt (fun s ↦ wExp s * U (γ_f s, s))
          (-(B + 1) * wExp t₀ * U (γ_f t₀, t₀) + wExp t₀ * d) (Icc 0 t₀) t₀ :=
        (hw_deriv.mul hdU).mono (Icc_subset_Icc_right hp₀_mem.1.2)
      have hmax_curve : ∀ s ∈ Icc 0 t₀, wExp s * U (γ_f s, s) ≤ wExp t₀ * U (γ_f t₀, t₀) := by
        intro s hs
        calc wExp s * U (γ_f s, s) ≤ Mfun (γ_f s, s) := le_max_left _ _
          _ ≤ Mstar := hp₀_max (hstay γ_f hγ0 hγ_bd s hs)
          _ = wExp t₀ * U (x₀, t₀) := hUmax
          _ = wExp t₀ * U (γ_f t₀, t₀) := by rw [hγ0]
      have hd_nonneg := deriv_nonneg_of_max_right ht₀_pos hmax_curve hprod
      rw [hγ0] at hd_nonneg hd_le
      have hV_le : wExp t₀ * V (x₀, t₀) ≤ Mstar := le_max_right _ _
      have hb0 : 0 ≤ b t₀ := hb_nonneg t₀ (hsub_t hp₀_mem.1)
      have hbB : b t₀ ≤ B := hB_le t₀ hp₀_mem.1
      have hcontr : -(B + 1) * wExp t₀ * U (x₀, t₀) + wExp t₀ * d ≤ -Mstar := by
        have h1 : wExp t₀ * d ≤ wExp t₀ * (b t₀ * V (x₀, t₀)) :=
          mul_le_mul_of_nonneg_left hd_le (Real.exp_pos _).le
        have h2 : b t₀ * (wExp t₀ * V (x₀, t₀)) ≤ B * Mstar := by
          calc b t₀ * (wExp t₀ * V (x₀, t₀)) ≤ b t₀ * Mstar :=
                mul_le_mul_of_nonneg_left hV_le hb0
            _ ≤ B * Mstar := mul_le_mul_of_nonneg_right hbB hpos.le
        have hUeq : wExp t₀ * U (x₀, t₀) = Mstar := hUmax.symm
        nlinarith
      linarith
    · have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t_star, |-soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
        rw [abs_neg, abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t (hsub_t ht)))]
        exact hsound x t ht
      obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv, hγ_bd⟩ :=
        exists_char_curve h.contDiffOn_soundSpeed.neg ht_star hC.le hv_bdd hp₀_mem.1
      obtain ⟨d, hdV, hd_le⟩ :=
        hV_ineq t_star ht_star γ_b hγ_cont hγ_deriv t₀ ⟨ht₀_pos, hp₀_mem.1.2⟩
      have hprod : HasDerivWithinAt (fun s ↦ wExp s * V (γ_b s, s))
          (-(B + 1) * wExp t₀ * V (γ_b t₀, t₀) + wExp t₀ * d) (Icc 0 t₀) t₀ :=
        (hw_deriv.mul hdV).mono (Icc_subset_Icc_right hp₀_mem.1.2)
      have hmax_curve : ∀ s ∈ Icc 0 t₀, wExp s * V (γ_b s, s) ≤ wExp t₀ * V (γ_b t₀, t₀) := by
        intro s hs
        calc wExp s * V (γ_b s, s) ≤ Mfun (γ_b s, s) := le_max_right _ _
          _ ≤ Mstar := hp₀_max (hstay γ_b hγ0 hγ_bd s hs)
          _ = wExp t₀ * V (x₀, t₀) := hVmax
          _ = wExp t₀ * V (γ_b t₀, t₀) := by rw [hγ0]
      have hd_nonneg := deriv_nonneg_of_max_right ht₀_pos hmax_curve hprod
      rw [hγ0] at hd_nonneg hd_le
      have hU_le : wExp t₀ * U (x₀, t₀) ≤ Mstar := le_max_left _ _
      have hb0 : 0 ≤ b t₀ := hb_nonneg t₀ (hsub_t hp₀_mem.1)
      have hbB : b t₀ ≤ B := hB_le t₀ hp₀_mem.1
      have hcontr : -(B + 1) * wExp t₀ * V (x₀, t₀) + wExp t₀ * d ≤ -Mstar := by
        have h1 : wExp t₀ * d ≤ wExp t₀ * (b t₀ * U (x₀, t₀)) :=
          mul_le_mul_of_nonneg_left hd_le (Real.exp_pos _).le
        have h2 : b t₀ * (wExp t₀ * U (x₀, t₀)) ≤ B * Mstar := by
          calc b t₀ * (wExp t₀ * U (x₀, t₀)) ≤ b t₀ * Mstar :=
                mul_le_mul_of_nonneg_left hU_le hb0
            _ ≤ B * Mstar := mul_le_mul_of_nonneg_right hbB hpos.le
        have hVeq : wExp t₀ * V (x₀, t₀) = Mstar := hVmax.symm
        nlinarith
      linarith
  have hstar_le : Mfun (x_star, t_star) ≤ 0 :=
    (hp₀_max ⟨⟨ht_star.1, le_rfl⟩, by simp⟩).trans hMstar_nonpos
  have hexp_pos : 0 < wExp t_star := Real.exp_pos _
  exact
    ⟨nonpos_of_mul_nonpos_right ((le_max_left _ _).trans hstar_le) hexp_pos,
     nonpos_of_mul_nonpos_right ((le_max_right _ _).trans hstar_le) hexp_pos⟩

end Papers.arxiv_2201_07957

end
