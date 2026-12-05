module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemJump
public import Papers.arxiv_2209_00100.FullSystemLpCompactness
public import Papers.arxiv_2209_00100.HopfColeCompactness

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Integration-by-Parts Identities and Support Localization (`arXiv:2209.00100`)

Supporting weak-form integration-by-parts identities for classical solutions and support
localization of the singular limit measure $\nu$ onto $\{\varphi_{\mathrm{lim}} = 0\}$ for
Theorem 2 (`\label{th:diff}`, Section 3, lines 516--529 of `arXiv:2209.00100`):

## Main declarations

- `exists_box_of_tsupport_subset_Ioi`, `test_boundary_vanish`, `deriv_t_cont_of_contDiff2`,
  `deriv_xx_cont_of_contDiff2`: compact-support $C^2_c((0, \infty) \times \mathbb{R})$ test-function
  box containment and boundary vanishing.
- `classical_logV_ibp_t`, `classical_v_ibp_t`, `classical_uv_identity`: weak-form identities for
  classical solutions of `\eqref{eq:full}` tested against $\chi \in C^2_c((0, \infty) \times
  \mathbb{R})$.
- `nu_null_of_phiLim_neg`: localization $\nu(\{(t, x) \in (0, \infty) \times \mathbb{R} :
  \varphi_{\mathrm{lim}}(t, x) < 0\}) = 0$ via rational open ball exhaustion and lower
  semicontinuity of local weak* convergence.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`Convergence as \varepsilon \to 0`, lines 516--529).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2209_00100

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology
noncomputable section

/-! ### Compactly supported $C^2$ test functions on $(0, \infty) \times \mathbb{R}$ -/

/-- Compactly supported test functions supported in $(0, \infty) \times \mathbb{R}$ lie in a
bounded open box $(0, T) \times (-R, R)$ for suitable $T, R > 0$. -/
lemma exists_box_of_tsupport_subset_Ioi {χ : ℝ → ℝ → ℝ}
    (hχ_comp : HasCompactSupport (Function.uncurry χ))
    (hχ_pos : tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :
    ∃ T R : ℝ, 0 < T ∧ 0 < R ∧
      tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ)) |>.mp hχ_comp.isBounded
  let T : ℝ := max R₀ 1 + 1
  let R : ℝ := max R₀ 1 + 1
  refine ⟨T, R, by dsimp only [T]; positivity, by dsimp only [R]; positivity, ?_⟩
  rintro ⟨t, x⟩ hp
  have ht_pos : 0 < t := (hχ_pos hp).1
  have hb := mem_closedBall.mp (hR₀ hp)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_le_iff] at hb
  have ht_lt : t < T := by
    dsimp only [T]; linarith [le_abs_self t, le_max_left R₀ 1]
  have hx_abs : |x| < R := by
    dsimp only [R]; linarith [le_max_left R₀ 1]
  exact ⟨⟨ht_pos, ht_lt⟩, abs_lt.mp hx_abs⟩

/-- Test functions supported inside $(0, T) \times (-R, R)$ vanish together with $\partial_t \chi$,
$\partial_x \chi$, and $\partial_{xx}^2 \chi$ outside $(0, T) \times (-R, R)$. -/
lemma test_boundary_vanish {χ : ℝ → ℝ → ℝ} {T R : ℝ}
    (hsupp : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R) :
    (∀ t x, (t, x) ∉ Ioo 0 T ×ˢ Ioo (-R) R →
      χ t x = 0 ∧ deriv (fun s ↦ χ s x) t = 0 ∧
      deriv (χ t) x = 0 ∧ deriv (deriv (χ t)) x = 0) := by
  intro t x hnot
  have hev : ∀ᶠ p in 𝓝 (t, x), Function.uncurry χ p = 0 := by
    have hnot_supp : (t, x) ∉ tsupport (Function.uncurry χ) := fun hm ↦ hnot (hsupp hm)
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot_supp] with p hp
    exact image_eq_zero_of_notMem_tsupport hp
  have h0 : χ t x = 0 := by
    simpa using hev.self_of_nhds
  have hdt0 : deriv (fun s ↦ χ s x) t = 0 := by
    have hev_t : (fun s ↦ χ s x) =ᶠ[𝓝 t] 0 := by
      have hcont : Continuous (fun s : ℝ ↦ (s, x)) := continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.tendsto hev] with s hs
      simpa using hs
    rw [hev_t.deriv_eq]
    simp
  have hdx0 : deriv (χ t) x = 0 := by
    have hev_x : χ t =ᶠ[𝓝 x] 0 := by
      have hcont : Continuous (fun y : ℝ ↦ (t, y)) := continuous_const.prodMk continuous_id
      filter_upwards [hcont.continuousAt.tendsto hev] with y hy
      simpa using hy
    rw [hev_x.deriv_eq]
    simp
  have hdxx0 : deriv (deriv (χ t)) x = 0 := by
    have hev_x : χ t =ᶠ[𝓝 x] 0 := by
      have hcont : Continuous (fun y : ℝ ↦ (t, y)) := continuous_const.prodMk continuous_id
      filter_upwards [hcont.continuousAt.tendsto hev] with y hy
      simpa using hy
    have hev_dx : deriv (χ t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev_x.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
    rw [hev_dx.deriv_eq]
    simp
  exact ⟨h0, hdt0, hdx0, hdxx0⟩

/-- Joint continuity of the time partial derivative $(t, x) \mapsto \partial_t \chi(t, x)$ for
$C^2$ space-time test functions $\chi$. -/
lemma deriv_t_cont_of_contDiff2 {χ : ℝ → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 2 (Function.uncurry χ)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ χ s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ χ s x) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry χ) p (1, 0) := by
    ext ⟨t, x⟩
    have hmap : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (((hχ_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      t hmap).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
    (hχ_cd.continuous_fderiv (by norm_num))

/-- Joint continuity of the second spatial derivative $(t, x) \mapsto \partial_{xx}^2 \chi(t, x)$
for $C^2$ space-time test functions $\chi$. -/
lemma deriv_xx_cont_of_contDiff2 {χ : ℝ → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 2 (Function.uncurry χ)) :
    Continuous (Function.uncurry fun t x ↦ deriv (deriv (χ t)) x) := by
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry χ)) :=
    (contDiff_succ_iff_fderiv.mp hχ_cd).2.2
  have hf2 :
      Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry χ)) p (0, 1) (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) (0, 1)).continuous.comp
        (hcd1.continuous_fderiv one_ne_zero))
  have heq : (Function.uncurry fun t x ↦ deriv (deriv (χ t)) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry χ)) p (0, 1) (0, 1) := by
    ext ⟨t, x⟩
    have hdx_eq : deriv (χ t) = fun y ↦ fderiv ℝ (Function.uncurry χ) (t, y) (0, 1) := by
      ext y
      exact (((hχ_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
        (HasDerivAt.prodMk (hasDerivAt_const y t) (hasDerivAt_id y))).deriv
    rw [Function.uncurry_apply_pair, hdx_eq]
    have hd2 := (((hcd1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
      x (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x hd2).deriv
  rw [heq]
  exact hf2

/-! ### Integration by parts identities for classical solutions of `\eqref{eq:full}` -/

/-- Weak-form integration by parts in time for $w_\varepsilon = \ln v_\varepsilon$ using
$\partial_t \ln v_\varepsilon = -u_\varepsilon$. -/
lemma classical_logV_ibp_t {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hv₀_pos : ∀ x, 0 < v₀ x)
    {χ : ℝ → ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 (Function.uncurry χ))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hsupp : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, fullLogV v t x * deriv (fun s ↦ χ s x) t) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * χ t x) := by
  have hdt_χ_cont := deriv_t_cont_of_contDiff2 hχ_cd
  have hslice : ∀ x ∈ Icc (-R) R,
      (∫ t in (0 : ℝ)..T, fullLogV v t x * deriv (fun s ↦ χ s x) t) =
      ∫ t in (0 : ℝ)..T, u t x * χ t x := by
    intro x _
    have hχ0 : χ 0 x = 0 :=
      (test_boundary_vanish hsupp 0 x fun hm ↦ lt_irrefl 0 hm.1.1).1
    have hχT : χ T x = 0 :=
      (test_boundary_vanish hsupp T x fun hm ↦ lt_irrefl T hm.1.2).1
    have hw_cont : ContinuousOn (fun s ↦ fullLogV v s x) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact (h.1.continuousOn_v.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩).log
        fun t ht ↦ (h.1.v_pos hv₀_pos t ht.1 x).ne'
    have hχ_cont' : ContinuousOn (fun s ↦ χ s x) (Set.uIcc 0 T) :=
      (hχ_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hw_deriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun s ↦ fullLogV v s x) (-u t x) t := by
      intro t ht
      rw [min_eq_left hT.le, max_eq_right hT.le] at ht
      have hv_pos := h.1.v_pos hv₀_pos t ht.1.le x
      have hd0 : HasDerivAt (fun s ↦ v s x) (-(u t x * v t x)) t := by
        have hd1 := (h.1.differentiableAt_v_t ht.1 x).hasDerivAt
        rwa [h.1.v_ode ht.1 x] at hd1
      have hd := hd0.log hv_pos.ne'
      have hcancel : -(u t x * v t x) / v t x = -u t x := by
        field_simp [hv_pos.ne']
      rwa [hcancel] at hd
    have hχ_deriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun s ↦ χ s x) (deriv (fun s ↦ χ s x) t) t := by
      intro t _
      have hmap : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
      have hd :=
        ((hχ_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
          t hmap
      exact hd.congr_deriv hd.deriv.symm
    have hu_int : IntervalIntegrable (fun t ↦ -u t x) volume 0 T :=
      ((h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩).neg).intervalIntegrable_of_Icc hT.le
    have hdχ_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ χ s x) t) volume 0 T :=
      (hdt_χ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hw_cont hχ_cont' hw_deriv hχ_deriv hu_int hdχ_int
    rw [hχT, hχ0, mul_zero, mul_zero, sub_self] at hibp
    have hneg_int : (∫ t in (0 : ℝ)..T, (-u t x) * χ t x) =
        -(∫ t in (0 : ℝ)..T, u t x * χ t x) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    linarith
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := -R) (b := R) fun x hx ↦
    hslice x (by rwa [Set.uIcc_of_le (by linarith : -R ≤ R)] at hx)
  have h_int_lhs : Integrable (Function.uncurry fun t x ↦ fullLogV v t x * deriv (fun s ↦ χ s x) t)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn
        (Function.uncurry fun t x ↦ fullLogV v t x * deriv (fun s ↦ χ s x) t)
        (Icc 0 T ×ˢ Icc (-R) R) :=
      ((h.1.continuousOn_v.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).log
        fun p hp ↦ (h.1.v_pos hv₀_pos p.1 hp.1.1 p.2).ne').mul hdt_χ_cont.continuousOn
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h_int_rhs : Integrable (Function.uncurry fun t x ↦ u t x * χ t x)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn (Function.uncurry fun t x ↦ u t x * χ t x)
        (Icc 0 T ×ˢ Icc (-R) R) :=
      (h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).mul
        hχ_cd.continuous.continuousOn
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap1 := integral_integral_swap h_int_lhs
  have hswap2 := integral_integral_swap h_int_rhs
  have h_box_eq : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, fullLogV v t x * deriv (fun s ↦ χ s x) t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * χ t x := by
    calc (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, fullLogV v t x * deriv (fun s ↦ χ s x) t)
        = ∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, fullLogV v t x * deriv (fun s ↦ χ s x) t := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      _ = ∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, fullLogV v t x * deriv (fun s ↦ χ s x) t := hswap1
      _ = ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, fullLogV v t x * deriv (fun s ↦ χ s x) t := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, u t x * χ t x := hcongr
      _ = ∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, u t x * χ t x := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = ∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, u t x * χ t x := hswap2.symm
      _ = ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * χ t x := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  rw [h_box_eq]

/-- Weak-form integration by parts in time for $v_\varepsilon$ using
$\partial_t v_\varepsilon = -u_\varepsilon v_\varepsilon$. -/
lemma classical_v_ibp_t {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    {χ : ℝ → ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 (Function.uncurry χ))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hsupp : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, v t x * deriv (fun s ↦ χ s x) t) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x) := by
  have hdt_χ_cont := deriv_t_cont_of_contDiff2 hχ_cd
  have hslice : ∀ x ∈ Icc (-R) R,
      (∫ t in (0 : ℝ)..T, v t x * deriv (fun s ↦ χ s x) t) =
      ∫ t in (0 : ℝ)..T, u t x * v t x * χ t x := by
    intro x _
    have hχ0 : χ 0 x = 0 :=
      (test_boundary_vanish hsupp 0 x fun hm ↦ lt_irrefl 0 hm.1.1).1
    have hχT : χ T x = 0 :=
      (test_boundary_vanish hsupp T x fun hm ↦ lt_irrefl T hm.1.2).1
    have hv_cont : ContinuousOn (fun s ↦ v s x) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact h.1.continuousOn_v.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩
    have hχ_cont' : ContinuousOn (fun s ↦ χ s x) (Set.uIcc 0 T) :=
      (hχ_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun s ↦ v s x) (-(u t x * v t x)) t := by
      intro t ht
      rw [min_eq_left hT.le, max_eq_right hT.le] at ht
      have hd1 := (h.1.differentiableAt_v_t ht.1 x).hasDerivAt
      rwa [h.1.v_ode ht.1 x] at hd1
    have hχ_deriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun s ↦ χ s x) (deriv (fun s ↦ χ s x) t) t := by
      intro t _
      have hmap : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
      have hd :=
        ((hχ_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
          t hmap
      exact hd.congr_deriv hd.deriv.symm
    have huv_int : IntervalIntegrable (fun t ↦ -(u t x * v t x)) volume 0 T := by
      have hc1 := h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩
      have hc2 := h.1.continuousOn_v.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩
      exact ((hc1.mul hc2).neg).intervalIntegrable_of_Icc hT.le
    have hdχ_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ χ s x) t) volume 0 T :=
      (hdt_χ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hv_cont hχ_cont' hv_deriv hχ_deriv huv_int hdχ_int
    rw [hχT, hχ0, mul_zero, mul_zero, sub_self] at hibp
    have hneg_int : (∫ t in (0 : ℝ)..T, (-(u t x * v t x)) * χ t x) =
        -(∫ t in (0 : ℝ)..T, u t x * v t x * χ t x) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    linarith
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := -R) (b := R) fun x hx ↦
    hslice x (by rwa [Set.uIcc_of_le (by linarith : -R ≤ R)] at hx)
  have h_int_lhs : Integrable (Function.uncurry fun t x ↦ v t x * deriv (fun s ↦ χ s x) t)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn (Function.uncurry fun t x ↦ v t x * deriv (fun s ↦ χ s x) t)
        (Icc 0 T ×ˢ Icc (-R) R) :=
      (h.1.continuousOn_v.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).mul
        hdt_χ_cont.continuousOn
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h_int_rhs : Integrable (Function.uncurry fun t x ↦ u t x * v t x * χ t x)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn (Function.uncurry fun t x ↦ u t x * v t x * χ t x)
        (Icc 0 T ×ˢ Icc (-R) R) :=
      (((h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).mul
        (h.1.continuousOn_v.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).mul
        hχ_cd.continuous.continuousOn)
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap1 := integral_integral_swap h_int_lhs
  have hswap2 := integral_integral_swap h_int_rhs
  have h_box_eq : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, v t x * deriv (fun s ↦ χ s x) t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x := by
    calc (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, v t x * deriv (fun s ↦ χ s x) t)
        = ∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, v t x * deriv (fun s ↦ χ s x) t := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      _ = ∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, v t x * deriv (fun s ↦ χ s x) t := hswap1
      _ = ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, v t x * deriv (fun s ↦ χ s x) t := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, u t x * v t x * χ t x := hcongr
      _ = ∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, u t x * v t x * χ t x := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = ∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, u t x * v t x * χ t x := hswap2.symm
      _ = ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  rw [h_box_eq]

private lemma exists_pos_tsupport_vanish {χ : ℝ → ℝ → ℝ} {T R : ℝ} (hT : 0 < T)
    (hsupp : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < T ∧
      ∀ t ≤ δ, ∀ x, χ t x = 0 ∧ deriv (fun s ↦ χ s x) t = 0 := by
  let K : Set (ℝ × ℝ) := tsupport (Function.uncurry χ)
  have hK_sub : K ⊆ Icc 0 T ×ˢ Icc (-R) R :=
    hsupp.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hK_sub
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_not⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < T ∧ ∀ t ≤ δ, ∀ x, (t, x) ∉ K := by
    by_cases hKne : K.Nonempty
    · obtain ⟨p₀, hp₀_in, hp₀_min⟩ := hK_comp.exists_isMinOn hKne continuous_fst.continuousOn
      have hp₀_pos : 0 < p₀.1 := (hsupp hp₀_in).1.1
      have hp₀_lt : p₀.1 < T := (hsupp hp₀_in).1.2
      refine ⟨p₀.1 / 2, half_pos hp₀_pos, (half_lt_self_iff.mpr hp₀_pos).trans hp₀_lt, ?_⟩
      intro t ht x hmem
      have hle : p₀.1 ≤ t := hp₀_min hmem
      linarith
    · refine ⟨T / 2, half_pos hT, half_lt_self_iff.mpr hT, ?_⟩
      intro t _ x hmem
      exact hKne ⟨(t, x), hmem⟩
  refine ⟨δ, hδ_pos, hδ_lt, fun t ht x ↦ ?_⟩
  have hev : ∀ᶠ p in 𝓝 (t, x), Function.uncurry χ p = 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds (hδ_not t ht x)] with p hp
    exact image_eq_zero_of_notMem_tsupport hp
  have h0 : χ t x = 0 := hev.self_of_nhds
  have hdt0 : deriv (fun s ↦ χ s x) t = 0 := by
    have hev_t : (fun s ↦ χ s x) =ᶠ[𝓝 t] 0 := by
      have hcont : Continuous (fun s : ℝ ↦ (s, x)) := continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.tendsto hev] with s hs
      exact hs
    rw [hev_t.deriv_eq]
    simp
  exact ⟨h0, hdt0⟩

private lemma continuousOn_mul_of_vanish_left {f χ : ℝ → ℝ → ℝ} {δ T R : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hχ_cont : Continuous (Function.uncurry χ))
    (hχ_van : ∀ t ≤ δ, ∀ x, χ t x = 0) :
    ContinuousOn (Function.uncurry fun t x ↦ f t x * χ t x) (Icc 0 T ×ˢ Icc (-R) R) := by
  have hunion : Icc 0 T ×ˢ Icc (-R) R =
      (Icc 0 δ ×ˢ Icc (-R) R) ∪ (Icc δ T ×ˢ Icc (-R) R) := by
    rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc hδ_pos.le hδ_lt.le]
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · refine (continuousOn_const (c := (0 : ℝ))).congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp [hχ_van t ht.2 x]
  · refine (hf_cont.mono ?_).mul hχ_cont.continuousOn
    intro p hp
    exact ⟨hδ_pos.trans_le hp.1.1, mem_univ _⟩

/-- Weak-form reaction-diffusion identity for $u_\varepsilon$ tested against $\chi \in C^2_c$,
expressing $\iint u_\varepsilon v_\varepsilon \chi$ via $\mu \iint u_\varepsilon \chi$ and
$O(\varepsilon), O(\varepsilon^2)$ boundary-free derivative terms. -/
lemma classical_uv_identity {ε μ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    {χ : ℝ → ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 (Function.uncurry χ))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hsupp : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R) :
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x) =
      μ * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * χ t x) -
      ε * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * deriv (fun s ↦ χ s x) t) -
      ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * deriv (deriv (χ t)) x) := by
  have hdt_χ_cont := deriv_t_cont_of_contDiff2 hχ_cd
  have hdxx_χ_cont := deriv_xx_cont_of_contDiff2 hχ_cd
  have hχ_cont : Continuous (Function.uncurry χ) := hχ_cd.continuous
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_van⟩ := exists_pos_tsupport_vanish hT hsupp
  have h_dtu_chi_cont : ContinuousOn
      (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t * χ t x)
      (Icc 0 T ×ˢ Icc (-R) R) :=
    continuousOn_mul_of_vanish_left hδ_pos hδ_lt h.2.2.1 hχ_cont fun t ht x ↦
      (hδ_van t ht x).1
  have h_dxxu_chi_cont : ContinuousOn
      (Function.uncurry fun t x ↦ deriv (deriv (u t)) x * χ t x)
      (Icc 0 T ×ˢ Icc (-R) R) :=
    continuousOn_mul_of_vanish_left hδ_pos hδ_lt h.2.2.2.2.1 hχ_cont fun t ht x ↦
      (hδ_van t ht x).1
  have hibp_t : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * deriv (fun s ↦ χ s x) t) := by
    have hslice : ∀ x ∈ Icc (-R) R,
        (∫ t in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * χ t x) =
        -(∫ t in (0 : ℝ)..T, u t x * deriv (fun s ↦ χ s x) t) := by
      intro x hx
      have hχδ : χ δ x = 0 := (hδ_van δ le_rfl x).1
      have hχT : χ T x = 0 :=
        (test_boundary_vanish hsupp T x fun hm ↦ lt_irrefl T hm.1.2).1
      have hu_cont : ContinuousOn (fun s ↦ u s x) (Set.uIcc δ T) := by
        rw [Set.uIcc_of_le hδ_lt.le]
        exact h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc δ T) fun t ht ↦ ⟨hδ_pos.le.trans ht.1, mem_univ x⟩
      have hχ_cont' : ContinuousOn (fun s ↦ χ s x) (Set.uIcc δ T) :=
        (hχ_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hu_deriv : ∀ t ∈ Ioo (min δ T) (max δ T),
          HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := fun t ht ↦ by
        rw [min_eq_left hδ_lt.le, max_eq_right hδ_lt.le] at ht
        exact (h.1.differentiableAt_u_t (hδ_pos.trans ht.1) x).hasDerivAt
      have hχ_deriv : ∀ t ∈ Ioo (min δ T) (max δ T),
          HasDerivAt (fun s ↦ χ s x) (deriv (fun s ↦ χ s x) t) t := fun t _ ↦ by
        have hmap : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
          HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
        have hd :=
          ((hχ_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
            t hmap
        exact hd.congr_deriv hd.deriv.symm
      have hdu_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ u s x) t) volume δ T :=
        (h.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc δ T) fun t ht ↦ ⟨hδ_pos.trans_le ht.1, mem_univ x⟩).intervalIntegrable_of_Icc
          hδ_lt.le
      have hdχ_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ χ s x) t) volume δ T :=
        (hdt_χ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable δ T
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont hχ_cont' hu_deriv hχ_deriv hdu_int hdχ_int
      rw [hχT, hχδ, mul_zero, mul_zero, sub_self] at hibp
      have h_lhs_cont : ContinuousOn (fun t ↦ deriv (fun s ↦ u s x) t * χ t x) (Icc 0 T) :=
        h_dtu_chi_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 T) fun t ht ↦ ⟨ht, hx⟩
      have h_lhs_0δ_int :
          IntervalIntegrable (fun t ↦ deriv (fun s ↦ u s x) t * χ t x) volume 0 δ :=
        (h_lhs_cont.mono (Set.Icc_subset_Icc_right hδ_lt.le)).intervalIntegrable_of_Icc hδ_pos.le
      have h_lhs_δT_int :
          IntervalIntegrable (fun t ↦ deriv (fun s ↦ u s x) t * χ t x) volume δ T :=
        (h_lhs_cont.mono (Set.Icc_subset_Icc_left hδ_pos.le)).intervalIntegrable_of_Icc hδ_lt.le
      have h_lhs_0δ : (∫ t in (0 : ℝ)..δ, deriv (fun s ↦ u s x) t * χ t x) = 0 := by
        calc (∫ t in (0 : ℝ)..δ, deriv (fun s ↦ u s x) t * χ t x)
            = ∫ _ in (0 : ℝ)..δ, (0 : ℝ) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hδ_pos.le] at ht
                rw [(hδ_van t ht.2 x).1, mul_zero]
          _ = 0 := intervalIntegral.integral_zero
      have h_lhs_eq : (∫ t in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * χ t x) =
          ∫ t in δ..T, deriv (fun s ↦ u s x) t * χ t x := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h_lhs_0δ_int h_lhs_δT_int,
          h_lhs_0δ, zero_add]
      have h_rhs_cont : ContinuousOn (fun t ↦ u t x * deriv (fun s ↦ χ s x) t) (Icc 0 T) :=
        (h.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩).mul
          (hdt_χ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      have h_rhs_0δ_int :
          IntervalIntegrable (fun t ↦ u t x * deriv (fun s ↦ χ s x) t) volume 0 δ :=
        (h_rhs_cont.mono (Set.Icc_subset_Icc_right hδ_lt.le)).intervalIntegrable_of_Icc hδ_pos.le
      have h_rhs_δT_int :
          IntervalIntegrable (fun t ↦ u t x * deriv (fun s ↦ χ s x) t) volume δ T :=
        (h_rhs_cont.mono (Set.Icc_subset_Icc_left hδ_pos.le)).intervalIntegrable_of_Icc hδ_lt.le
      have h_rhs_0δ : (∫ t in (0 : ℝ)..δ, u t x * deriv (fun s ↦ χ s x) t) = 0 := by
        calc (∫ t in (0 : ℝ)..δ, u t x * deriv (fun s ↦ χ s x) t)
            = ∫ _ in (0 : ℝ)..δ, (0 : ℝ) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hδ_pos.le] at ht
                rw [(hδ_van t ht.2 x).2, mul_zero]
          _ = 0 := intervalIntegral.integral_zero
      have h_rhs_eq : (∫ t in (0 : ℝ)..T, u t x * deriv (fun s ↦ χ s x) t) =
          ∫ t in δ..T, u t x * deriv (fun s ↦ χ s x) t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h_rhs_0δ_int h_rhs_δT_int,
          h_rhs_0δ, zero_add]
      rw [h_lhs_eq, h_rhs_eq]
      linarith
    have hcongr := intervalIntegral.integral_congr (μ := volume) (a := -R) (b := R) fun x hx ↦
      hslice x (by rwa [Set.uIcc_of_le (by linarith : -R ≤ R)] at hx)
    have h_int_lhs : Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t * χ t x)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (h_dtu_chi_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h_int_rhs : Integrable (Function.uncurry fun t x ↦ u t x * deriv (fun s ↦ χ s x) t)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hc : ContinuousOn (Function.uncurry fun t x ↦ u t x * deriv (fun s ↦ χ s x) t)
          (Icc 0 T ×ˢ Icc (-R) R) :=
        (h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).mul
          hdt_χ_cont.continuousOn
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap1 := integral_integral_swap h_int_lhs
    have hswap2 := integral_integral_swap h_int_rhs
    calc (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x)
        = ∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, deriv (fun s ↦ u s x) t * χ t x := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      _ = ∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, deriv (fun s ↦ u s x) t * χ t x := hswap1
      _ = ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * χ t x := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = ∫ x in (-R)..R, -(∫ t in (0 : ℝ)..T, u t x * deriv (fun s ↦ χ s x) t) := hcongr
      _ = -(∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, u t x * deriv (fun s ↦ χ s x) t) :=
            intervalIntegral.integral_neg
      _ = -(∫ x in Ioc (-R) R, ∫ t in Ioc 0 T, u t x * deriv (fun s ↦ χ s x) t) := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
            simp_rw [intervalIntegral.integral_of_le hT.le]
      _ = -(∫ t in Ioc 0 T, ∫ x in Ioc (-R) R, u t x * deriv (fun s ↦ χ s x) t) := by
            rw [hswap2]
      _ = -(∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * deriv (fun s ↦ χ s x) t) := by
            rw [intervalIntegral.integral_of_le hT.le]
            simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hibp_x : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, deriv (deriv (u t)) x * χ t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * deriv (deriv (χ t)) x) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hχ_lo : χ t (-R) = 0 :=
      (test_boundary_vanish hsupp t (-R) fun hm ↦ lt_irrefl (-R) hm.2.1).1
    have hχ_hi : χ t R = 0 :=
      (test_boundary_vanish hsupp t R fun hm ↦ lt_irrefl R hm.2.2).1
    have hdχ_lo : deriv (χ t) (-R) = 0 :=
      (test_boundary_vanish hsupp t (-R) fun hm ↦ lt_irrefl (-R) hm.2.1).2.2.1
    have hdχ_hi : deriv (χ t) R = 0 :=
      (test_boundary_vanish hsupp t R fun hm ↦ lt_irrefl R hm.2.2).2.2.1
    have hu_cd2 : ContDiff ℝ 2 (u t) := h.2.1 t ht.1
    have hχt_cd2 : ContDiff ℝ 2 (χ t) :=
      hχ_cd.comp (contDiff_const.prodMk contDiff_id)
    have hdu_deriv : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x := fun x _ ↦
      (((contDiff_succ_iff_deriv (n := 1)).mp hu_cd2).2.2.differentiable
        one_ne_zero).differentiableAt.hasDerivAt
    have hχ_deriv1 : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (χ t) (deriv (χ t) x) x := fun x _ ↦
      ((hχt_cd2.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hu_deriv1 : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (u t) (deriv (u t) x) x := fun x _ ↦
      ((hu_cd2.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hdχ_deriv2 : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (deriv (χ t)) (deriv (deriv (χ t)) x) x := fun x _ ↦
      (((contDiff_succ_iff_deriv (n := 1)).mp hχt_cd2).2.2.differentiable
        one_ne_zero).differentiableAt.hasDerivAt
    have hd2u_int : IntervalIntegrable (deriv (deriv (u t))) volume (-R) R :=
      (contDiff_zero.mp (contDiff_succ_iff_deriv.mp
        (((contDiff_succ_iff_deriv (n := 1)).mp hu_cd2).2.2)).2.2).intervalIntegrable (-R) R
    have hdχ_int : IntervalIntegrable (deriv (χ t)) volume (-R) R :=
      (hχt_cd2.continuous_deriv (by norm_num)).intervalIntegrable (-R) R
    have hdu_int : IntervalIntegrable (deriv (u t)) volume (-R) R :=
      (hu_cd2.continuous_deriv (by norm_num)).intervalIntegrable (-R) R
    have hd2χ_int : IntervalIntegrable (deriv (deriv (χ t))) volume (-R) R :=
      (contDiff_zero.mp (contDiff_succ_iff_deriv.mp
        (((contDiff_succ_iff_deriv (n := 1)).mp hχt_cd2).2.2)).2.2).intervalIntegrable (-R) R
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hdu_deriv hχ_deriv1 hd2u_int hdχ_int
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_deriv1 hdχ_deriv2 hdu_int hd2χ_int
    rw [hχ_hi, hχ_lo, mul_zero, mul_zero, sub_self] at hibp1
    rw [hdχ_hi, hdχ_lo, mul_zero, mul_zero, sub_self] at hibp2
    linarith
  have hpde_int : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x) =
      μ * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * χ t x) +
      ε * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x) -
      ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, deriv (deriv (u t)) x * χ t x) := by
    have hslice_x : ∀ t ∈ Ioc (0 : ℝ) T,
        (∫ x in (-R)..R, u t x * v t x * χ t x) =
        μ * (∫ x in (-R)..R, u t x * χ t x) +
        ε * (∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x) -
        ε ^ 2 * (∫ x in (-R)..R, deriv (deriv (u t)) x * χ t x) := by
      intro t ht
      have hu_cd2 : ContDiff ℝ 2 (u t) := h.2.1 t ht.1.le
      have hu_c : Continuous (u t) := hu_cd2.continuous
      have hv_c : Continuous (v t) :=
        h.1.continuousOn_v.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht.1.le, mem_univ x⟩
      have hdtu_c : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) :=
        h.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht.1, mem_univ x⟩
      have hd2u_c : Continuous (deriv (deriv (u t))) :=
        contDiff_zero.mp
          (contDiff_succ_iff_deriv.mp (((contDiff_succ_iff_deriv (n := 1)).mp hu_cd2).2.2)).2.2
      have hχt_c : Continuous (χ t) :=
        hχ_cont.comp (continuous_const.prodMk continuous_id)
      have hi1 : IntervalIntegrable (fun x ↦ μ * (u t x * χ t x)) volume (-R) R :=
        (continuous_const.mul (hu_c.mul hχt_c)).intervalIntegrable (-R) R
      have hi2 : IntervalIntegrable (fun x ↦ ε * (deriv (fun s ↦ u s x) t * χ t x)) volume (-R) R :=
        (continuous_const.mul (hdtu_c.mul hχt_c)).intervalIntegrable (-R) R
      have hi3 :
          IntervalIntegrable (fun x ↦ ε ^ 2 * (deriv (deriv (u t)) x * χ t x)) volume (-R) R :=
        (continuous_const.mul (hd2u_c.mul hχt_c)).intervalIntegrable (-R) R
      have hcongr_x : (∫ x in (-R)..R, u t x * v t x * χ t x) =
          ∫ x in (-R)..R, (μ * (u t x * χ t x) + ε * (deriv (fun s ↦ u s x) t * χ t x) -
            ε ^ 2 * (deriv (deriv (u t)) x * χ t x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hpde := congr_arg (fun z ↦ ε * z) (h.1.u_pde ht.1 x)
        have hmul : ε * (ε⁻¹ * u t x * (v t x - μ)) = u t x * (v t x - μ) := by
          field_simp [hε.ne']
        rw [hmul] at hpde
        linear_combination -(χ t x) * hpde
      rw [hcongr_x, intervalIntegral.integral_sub (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have ht_i1 : IntervalIntegrable (fun t ↦ ∫ x in (-R)..R, u t x * χ t x) volume 0 T := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * χ p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R) :=
        (h.1.continuousOn_u.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
          hχ_cont.continuousOn
      have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * χ p.1 p.2)
          (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
        (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hint2' : Integrable (fun p : ℝ × ℝ ↦ u p.1 p.2 * χ p.1 p.2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint2
      have hon : IntegrableOn (fun t ↦ ∫ x in Ioc (-R) R, u t x * χ t x) (Ioc 0 T) volume :=
        Integrable.integral_prod_left hint2'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact hon.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]) measurableSet_Ioc
    have ht_i2 : IntervalIntegrable
        (fun t ↦ ∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x) volume 0 T := by
      have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1 * χ p.1 p.2)
          (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
        (h_dtu_chi_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hint2' : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1 * χ p.1 p.2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint2
      have hon : IntegrableOn
          (fun t ↦ ∫ x in Ioc (-R) R, deriv (fun s ↦ u s x) t * χ t x) (Ioc 0 T) volume :=
        Integrable.integral_prod_left hint2'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact hon.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]) measurableSet_Ioc
    have ht_i3 : IntervalIntegrable
        (fun t ↦ ∫ x in (-R)..R, deriv (deriv (u t)) x * χ t x) volume 0 T := by
      have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2 * χ p.1 p.2)
          (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
        (h_dxxu_chi_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hint2' : Integrable (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2 * χ p.1 p.2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint2
      have hon : IntegrableOn
          (fun t ↦ ∫ x in Ioc (-R) R, deriv (deriv (u t)) x * χ t x) (Ioc 0 T) volume :=
        Integrable.integral_prod_left hint2'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact hon.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]) measurableSet_Ioc
    have hcongr_t : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, u t x * v t x * χ t x) =
        ∫ t in (0 : ℝ)..T, (μ * (∫ x in (-R)..R, u t x * χ t x) +
          ε * (∫ x in (-R)..R, deriv (fun s ↦ u s x) t * χ t x) -
          ε ^ 2 * (∫ x in (-R)..R, deriv (deriv (u t)) x * χ t x)) :=
      intervalIntegral.integral_congr_ae
        (by rw [Set.uIoc_of_le hT.le]; exact ae_of_all _ fun t ht ↦ hslice_x t ht)
    rw [hcongr_t, intervalIntegral.integral_sub
      ((ht_i1.const_mul μ).add (ht_i2.const_mul ε)) (ht_i3.const_mul (ε ^ 2)),
      intervalIntegral.integral_add (ht_i1.const_mul μ) (ht_i2.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hpde_int, hibp_t, hibp_x]
  ring

/-! ### Support localization of $\nu$ on $\{\varphi_{\mathrm{lim}} = 0\}$ -/

/-- Support localization: the limit measure $\nu$ assigns zero mass to the open
sublevel set $\{(t, x) \in (0, \infty) \times \mathbb{R} : \varphi_{\mathrm{lim}}(t, x) < 0\}$. -/
lemma nu_null_of_phiLim_neg {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    (hε0 : Tendsto ε atTop (𝓝 0))
    {μ C₀ : ℝ}
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    (hsol : ∀ n, IsClassicalFullSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    {φ_lim : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ))
    (hφ_unif : ∀ T R : ℝ, 0 < T → 0 < R →
      TendstoUniformlyOn
        (fun n ↦ Function.uncurry (fullHopfCole (ε n) (u n)))
        (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R))
    {ν : Measure (ℝ × ℝ)} (hν_bf : IsBoundedlyFinite ν)
    (hν_lim : TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u n)) ν) :
    ν {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} := by
    have heq : {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} =
        ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ (Function.uncurry φ_lim ⁻¹' Iio 0)) := by
      ext ⟨t, x⟩
      simp [Set.mem_ofPred_eq]
    have hopen_ioi : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    rw [heq]
    exact ContinuousOn.isOpen_inter_preimage
      (hφ_cont.mono (Set.prod_mono Ioi_subset_Ici_self (subset_univ _)))
      hopen_ioi isOpen_Iio
  let Q_ball : Set (ℚ × ℚ × ℚ) :=
    {q : ℚ × ℚ × ℚ | 0 < q.2.2 ∧
      Metric.closedBall ((q.1 : ℝ), (q.2.1 : ℝ)) (q.2.2 : ℝ) ⊆
        {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0}}
  have hunion : {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} =
      ⋃ q : Q_ball, Metric.ball ((q.1.1 : ℝ), (q.1.2.1 : ℝ)) (q.1.2.2 : ℝ) := by
    ext p₀
    refine ⟨fun hp₀ ↦ ?_, ?_⟩
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (half_pos hr_pos)
      have hδ_r : (δ : ℝ) > 0 := by exact_mod_cast hδ_pos
      have hδ_q : (0 : ℚ) < δ := by exact_mod_cast hδ_r
      obtain ⟨q₁, hq₁⟩ := exists_rat_near p₀.1 (half_pos hδ_r)
      obtain ⟨q₂, hq₂⟩ := exists_rat_near p₀.2 (half_pos hδ_r)
      have hp₀_in : p₀ ∈ Metric.ball ((q₁ : ℝ), (q₂ : ℝ)) (δ : ℝ) := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hq₁.trans (half_lt_self hδ_r), hq₂.trans (half_lt_self hδ_r)⟩
      have hcl_sub : Metric.closedBall ((q₁ : ℝ), (q₂ : ℝ)) (δ : ℝ) ⊆
          {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} := by
        intro p hp
        refine hr_sub ?_
        rw [Metric.mem_ball]
        have hd1 : dist p ((q₁ : ℝ), (q₂ : ℝ)) ≤ (δ : ℝ) := Metric.mem_closedBall.mp hp
        have hd2 : dist ((q₁ : ℝ), (q₂ : ℝ)) p₀ < (δ : ℝ) := by
          rw [dist_comm]; exact Metric.mem_ball.mp hp₀_in
        linarith [dist_triangle p ((q₁ : ℝ), (q₂ : ℝ)) p₀]
      exact mem_iUnion.mpr ⟨⟨(q₁, q₂, δ), hδ_q, hcl_sub⟩, hp₀_in⟩
    · rintro ⟨_, ⟨⟨q, hq_pos, hq_sub⟩, rfl⟩, hp_mem⟩
      exact hq_sub (Metric.ball_subset_closedBall hp_mem)
  rw [hunion, measure_iUnion_null_iff]
  rintro ⟨⟨q₁, q₂, δ⟩, hδ_pos, hcl_sub⟩
  have hδ_r : (δ : ℝ) > 0 := by exact_mod_cast hδ_pos
  let c : ℝ × ℝ := ((q₁ : ℝ), (q₂ : ℝ))
  have hcomp_cl : IsCompact (Metric.closedBall c (δ : ℝ)) := isCompact_closedBall c (δ : ℝ)
  have hne_cl : (Metric.closedBall c (δ : ℝ)).Nonempty :=
    ⟨c, Metric.mem_closedBall_self hδ_r.le⟩
  have hcont_cl : ContinuousOn (Function.uncurry φ_lim) (Metric.closedBall c (δ : ℝ)) :=
    hφ_cont.mono fun p hp ↦ ⟨(hcl_sub hp).1.le, mem_univ _⟩
  obtain ⟨p_max, hp_max_in, hp_max_ge⟩ := hcomp_cl.exists_isMaxOn hne_cl hcont_cl
  let η : ℝ := -(φ_lim p_max.1 p_max.2) / 2
  have hη_pos : 0 < η := by
    have hlt := (hcl_sub hp_max_in).2
    dsimp only [η]
    linarith
  let T_b : ℝ := max ((q₁ : ℝ) + (δ : ℝ)) 1 + 1
  let R_b : ℝ := max |(q₂ : ℝ)| 1 + (δ : ℝ) + 1
  have hT_b : 0 < T_b := by dsimp only [T_b]; positivity
  have hR_b : 0 < R_b := by dsimp only [R_b]; positivity
  have hcl_sub_box : Metric.closedBall c (δ : ℝ) ⊆ Icc 0 T_b ×ˢ Icc (-R_b) R_b := by
    rintro ⟨t, x⟩ hp
    have ht_pos : 0 < t := (hcl_sub hp).1
    have hd := Metric.mem_closedBall.mp hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
    have ht_le : t ≤ T_b := by
      dsimp only [T_b]
      linarith [(abs_le.mp hd.1).2, le_max_left ((q₁ : ℝ) + (δ : ℝ)) 1]
    have hx_abs : |x| ≤ R_b := by
      have h1 := abs_sub_abs_le_abs_sub x (q₂ : ℝ)
      dsimp only [R_b]
      linarith [le_max_left |(q₂ : ℝ)| 1]
    exact ⟨⟨ht_pos.le, ht_le⟩, abs_le.mp hx_abs⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hφ_unif T_b R_b hT_b hR_b) η hη_pos)
  have hν_bf_seq : ∀ n, IsBoundedlyFinite (spaceTimeDensityMeasure (u n)) := by
    intro n S hS
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ)) |>.mp hS
    let T_s : ℝ := max R₀ 1 + 1
    let R_s : ℝ := max R₀ 1 + 1
    have hT_s : 0 < T_s := by dsimp only [T_s]; positivity
    have hR_s : 0 < R_s := by dsimp only [R_s]; positivity
    obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc 0 T_s ×ˢ Icc (-R_s) R_s)).exists_bound_of_continuousOn
      ((hsol n).1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    rw [spaceTimeDensityMeasure_def]
    have hcl_sub : spaceTimeDensityMeasure (u n) S ≤
        ((volume.restrict (Ioi 0 ×ˢ univ)).withDensity (fun p ↦ ENNReal.ofReal (u n p.1 p.2)))
          (closure S) :=
      measure_mono subset_closure
    rw [spaceTimeDensityMeasure_def] at hcl_sub
    refine lt_of_le_of_lt hcl_sub ?_
    rw [withDensity_apply _ isClosed_closure.measurableSet,
      Measure.restrict_restrict isClosed_closure.measurableSet]
    have hsub : closure S ∩ (Ioi 0 ×ˢ univ) ⊆ Ioc 0 T_s ×ˢ Ioc (-R_s) R_s := by
      rintro ⟨t, x⟩ ⟨hp, ht_pos, _⟩
      have hcb : closure S ⊆ Metric.closedBall ((0 : ℝ), (0 : ℝ)) R₀ :=
        isClosed_closedBall.closure_subset_iff.mpr hR₀
      have hb := mem_closedBall.mp (hcb hp)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_le_iff] at hb
      dsimp only [T_s, R_s]
      exact ⟨⟨ht_pos, by linarith [le_abs_self t, le_max_left R₀ 1]⟩,
        ⟨by linarith [(abs_le.mp hb.2).1, le_max_left R₀ 1],
         by linarith [(abs_le.mp hb.2).2, le_max_left R₀ 1]⟩⟩
    have hvol_ne : volume (Ioc 0 T_s ×ˢ Ioc (-R_s) R_s) ≠ ∞ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_Ioc_lt_top (a := 0) (b := T_s)).ne
        (measure_Ioc_lt_top (a := -R_s) (b := R_s)).ne
    have hnnreal_bd : ∃ y : ℝ≥0, ∀ p ∈ Ioc 0 T_s ×ˢ Ioc (-R_s) R_s,
        ENNReal.ofReal (u n p.1 p.2) ≤ (y : ℝ≥0∞) := by
      let y₀ : ℝ≥0 := ⟨|M_u| + 1, by positivity⟩
      refine ⟨y₀, fun p ⟨ht, hx⟩ ↦ ?_⟩
      have hm := hM_u p ⟨⟨ht.1.le, ht.2⟩, ⟨hx.1.le, hx.2⟩⟩
      rw [Real.norm_eq_abs, Function.uncurry_def] at hm
      exact (ENNReal.ofReal_le_ofReal (by
        have hy : (y₀ : ℝ) = |M_u| + 1 := rfl
        rw [hy]
        linarith [le_abs_self (u n p.1 p.2), le_abs_self M_u])).trans_eq
        (ENNReal.ofReal_coe_nnreal (p := y₀))
    exact lt_of_le_of_lt (lintegral_mono_set hsub)
      (setLIntegral_lt_top_of_le_nnreal hvol_ne hnnreal_bd)
  let vol_b : ℝ := (2 * (δ : ℝ)) * (2 * (δ : ℝ))
  have hvol_nn : 0 ≤ vol_b := by dsimp only [vol_b]; positivity
  have hlim_ball : Tendsto
      (fun n ↦ spaceTimeDensityMeasure (u n) (Metric.ball c (δ : ℝ))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n ↦ ENNReal.ofReal (vol_b * Real.exp (-η / ε n))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun n ↦ Real.exp (-η / ε n)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hinv : Tendsto (fun n ↦ (ε n)⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hε0 (Eventually.of_forall fun n ↦ (hε n).1))
        simpa [div_eq_mul_inv, mul_comm] using hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr hη_pos)
      have hmul0 : Tendsto (fun n ↦ vol_b * Real.exp (-η / ε n)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hexp0
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul0).trans (by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [spaceTimeDensityMeasure_def]
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
    let B_δ : Set (ℝ × ℝ) := Ioc ((q₁ : ℝ) - (δ : ℝ)) ((q₁ : ℝ) + (δ : ℝ)) ×ˢ
      Ioc ((q₂ : ℝ) - (δ : ℝ)) ((q₂ : ℝ) + (δ : ℝ))
    have hBδ_meas : MeasurableSet B_δ := measurableSet_Ioc.prod measurableSet_Ioc
    have hball_sub_Bδ : Metric.ball c (δ : ℝ) ∩ (Ioi 0 ×ˢ univ) ⊆ B_δ := by
      rintro ⟨t, x⟩ ⟨hp, _⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp
      exact ⟨⟨by linarith [(abs_lt.mp hp.1).1], by linarith [(abs_lt.mp hp.1).2]⟩,
        ⟨by linarith [(abs_lt.mp hp.2).1], by linarith [(abs_lt.mp hp.2).2]⟩⟩
    refine (lintegral_mono_set hball_sub_Bδ).trans ?_
    have hpt_u_Bδ : ∀ p ∈ B_δ,
        ENNReal.ofReal (u n p.1 p.2) ≤ ENNReal.ofReal (Real.exp (-η / ε n)) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hp_cl : (t, x) ∈ Metric.closedBall c (δ : ℝ) := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
        exact ⟨abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
      have hdist := hN₀ n hn (t, x) (hcl_sub_box hp_cl)
      simp only [Function.uncurry_apply_pair, Real.dist_eq] at hdist
      have hφ_max : φ_lim t x ≤ φ_lim p_max.1 p_max.2 := hp_max_ge hp_cl
      have hφ_le : fullHopfCole (ε n) (u n) t x ≤ -η := by
        have h1 := (abs_lt.mp hdist).1
        dsimp only [η] at h1 ⊢
        linarith
      have hu_eq : u n t x = Real.exp (fullHopfCole (ε n) (u n) t x / ε n) := by
        rw [fullHopfCole_def, mul_div_cancel_left₀ _ (hε n).1.ne',
          Real.exp_log ((hsol n).1.pos_u (hε n).1 (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1)
            t (hcl_sub hp_cl).1.le x)]
      rw [hu_eq]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right hφ_le (hε n).1.le))
    refine (setLIntegral_mono' hBδ_meas hpt_u_Bδ).trans ?_
    rw [setLIntegral_const]
    have hvol_Bδ : volume B_δ = ENNReal.ofReal vol_b := by
      dsimp only [B_δ, vol_b]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [hvol_Bδ, mul_comm, ← ENNReal.ofReal_mul hvol_nn]
  have hliminf := hν_lim.measure_ball_le_liminf hν_bf_seq hν_bf
    (tendsto_const_nhds (x := c)) hδ_r
  have h0 : Filter.liminf (fun n ↦ spaceTimeDensityMeasure (u n) (Metric.ball c (δ : ℝ)))
      atTop = 0 := hlim_ball.liminf_eq
  change ν (Metric.ball c (δ : ℝ)) ≤ _ at hliminf
  rw [h0] at hliminf
  exact le_antisymm hliminf bot_le

end

end Papers.arxiv_2209_00100
