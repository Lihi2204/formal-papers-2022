module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.GrowthMBt

import Mathlib.Analysis.Convex.Continuous

/-!
# Lavrentiev Gap Avoidance Under Growth Condition `(M_B^t)`

This module formalizes Claim 2 of Theorem 3.2 directly assuming Growth Condition `(M_B^t)`
(`HasGrowthConditionMBt`) from Section 6, Remark 6.1(1)
(`\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`, `Lavrentiev_1DIM_CONVEX2.tex:1573–1586`) of Carlo
Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with
state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».noLavrentievGapAt_twoEndpointTraj_of_hasGrowthConditionMBt`:
  absence of the Lavrentiev gap at `y ∈ twoEndpointTraj p t T X Y S` directly under Growth
  Condition `(M_B^t)` for a perspective subgradient selection `P` (Section 6, Remark 6.1(1)).

## Source correspondence

* Section 6 (Remark 6.1(1), `\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`,
  `Lavrentiev_1DIM_CONVEX2.tex:1573–1586`):
  `noLavrentievGapAt_twoEndpointTraj_of_hasGrowthConditionMBt`.

## Formalization notes

In Remark 6.1(1) (`Lavrentiev_1DIM_CONVEX2.tex:1573`), the printed condition writes `‖y‖₁` for
`‖y'‖₁`, prints `∂_r Λ(s, z, r v)_{r=1}` (`radialSubdiff`) for `perspectiveSubdiff`
`∂_μ [μ Λ(s, z, v / μ)]_{μ=1}`, and requires `∀ ρ > 0` in `HasGrowthConditionMBt` so that
well-inside slowdown slices admit uniform perspective subgradient lower bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Lavrentiev Gap Avoidance Directly Under Growth Condition `(M_B^t)` -/

section GrowthConditionMBtGap

private lemma measure_sublevel_norm_ge {t T lam₁ μ₀ θ μ : ℝ} {n : ℕ}
    {u_mk : ℝ → EuclideanSpace ℝ (Fin n)} (hlt : t < T)
    (hu_sm : StronglyMeasurable u_mk) (hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume)
    (hlam₁_pos : 0 < lam₁) (hμ₀_pos : 0 < μ₀)
    (hθ_eq : (∫ τ in Icc t T, ‖u_mk τ‖) / (μ₀ * lam₁) = θ * (T - t)) (hμ : μ₀ ≤ μ) :
    (1 - θ) * (T - t) ≤ (volume {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}).toReal := by
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ
  let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
  let Ac := {τ ∈ Icc t T | μ * lam₁ ≤ ‖u_mk τ‖}
  have hAc_meas : MeasurableSet Ac :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hu_sm.norm.measurable)
  have hAc_sub : Ac ⊆ Icc t T := fun _ h ↦ h.1
  have hAc_fin : volume Ac ≠ ⊤ := ((measure_mono hAc_sub).trans_lt measure_Icc_lt_top).ne
  have hA_fin : volume A ≠ ⊤ :=
    ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt measure_Icc_lt_top).ne
  have hmarkov : μ * lam₁ * (volume Ac).toReal ≤ ∫ τ in Icc t T, ‖u_mk τ‖ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hAc_fin))
      (hu_int.mono_set hAc_sub) hAc_meas fun _ h ↦ h.2
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hAc_sub))
  have hAc_le : (volume Ac).toReal ≤ θ * (T - t) :=
    ((le_div_iff₀' (mul_pos hμ_pos hlam₁_pos)).mpr hmarkov).trans
      ((div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ norm_nonneg _)
        (mul_pos hμ₀_pos hlam₁_pos) (mul_le_mul_of_nonneg_right hμ hlam₁_pos.le)).trans_eq hθ_eq)
  have hunion : Icc t T = A ∪ Ac := by
    ext τ; simp only [A, Ac, mem_union, mem_ofPred_eq]
    exact ⟨fun hτ ↦ (lt_or_ge ‖u_mk τ‖ (μ * lam₁)).imp (fun h ↦ ⟨hτ, h⟩) (fun h ↦ ⟨hτ, h⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hvol : volume (Icc t T) = volume A + volume Ac := by
    rw [hunion, measure_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.2).false) hAc_meas]
  have hreal := congrArg ENNReal.toReal hvol
  rw [Real.volume_Icc, ENNReal.toReal_ofReal hT_pos.le, ENNReal.toReal_add hA_fin hAc_fin] at hreal
  linarith

private lemma exists_nat_sublevel_pos_measure {t T : ℝ} {Ω₀ : Set ℝ} {h_fn : ℝ → ℝ≥0∞}
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_sub : Ω₀ ⊆ Icc t T) (hΩ₀_pos : 0 < (volume Ω₀).toReal)
    (hh_meas : Measurable h_fn) (hh_fin : ∀ τ ∈ Ω₀, h_fn τ < ⊤) :
    ∃ k : ℕ, MeasurableSet {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)} ∧
      {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)} ⊆ Icc t T ∧
      0 < (volume {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}).toReal := by
  let E : ℕ → Set ℝ := fun k ↦ {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}
  have hΩ₀_cov : Ω₀ ⊆ ⋃ k : ℕ, E k := fun τ hτ ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hh_fin τ hτ).ne
    exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
  obtain ⟨k, hk_ne0⟩ : ∃ k : ℕ, volume (E k) ≠ 0 := by
    by_contra! hall
    have h0 := measure_mono_null hΩ₀_cov (measure_iUnion_null hall)
    rw [h0, ENNReal.toReal_zero] at hΩ₀_pos; exact lt_irrefl 0 hΩ₀_pos
  have hsub : E k ⊆ Icc t T := fun _ h ↦ hΩ₀_sub h.1
  exact ⟨k, hΩ₀_meas.inter (measurableSet_le hh_meas measurable_const), hsub,
    ENNReal.toReal_pos hk_ne0 ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne⟩

private lemma continuousOn_perspective_ray_toReal {t T τ μ_low μ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {z v : EuclideanSpace ℝ (Fin n)} (hτI : τ ∈ Icc t T)
    (hstar : HasStarShapedVelDom t T Λ) (hconv : IsRadiallyConvexAtTime Λ τ)
    (hμ_low_pos : 0 < μ_low) (hμ_low_lt_μ : μ_low < μ) (hμ_lt1 : μ < 1)
    (hray : ∀ s_r ∈ Icc μ_low 1, Λ (τ, z, s_r⁻¹ • v) < ⊤) :
    ContinuousOn (fun q : ℝ ↦ (Λ (τ, z, q⁻¹ • v)).toReal) (Icc μ 1) := by
  have hμ_pos : 0 < μ := hμ_low_pos.trans hμ_low_lt_μ
  have h1_dom : Λ (τ, z, v) < ⊤ := by
    simpa using hray 1 ⟨(hμ_low_lt_μ.trans hμ_lt1).le, le_rfl⟩
  have hfin_seg : ∀ x ∈ Icc (1 / 2 : ℝ) (μ_low⁻¹), Λ (τ, z, x • v) < ⊤ := fun x hx ↦ by
    by_cases hx1 : x ≤ 1
    · exact hasStarShapedVelDom_iff.mp hstar τ hτI z v x h1_dom (by linarith [hx.1]) hx1
    · push Not at hx1
      have hx_pos : 0 < x := by linarith [hx.1]
      simpa only [inv_inv] using hray x⁻¹
        ⟨(le_inv_comm₀ hx_pos hμ_low_pos).mp hx.2, (inv_le_one₀ hx_pos).mpr hx1.le⟩
  have hconv_g : ConvexOn ℝ (Icc (1 / 2 : ℝ) (μ_low⁻¹))
      (fun x ↦ (Λ (τ, z, x • v)).toReal) := by
    refine ⟨convex_Icc (1 / 2) (μ_low⁻¹), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hle_enn := isRadiallyConvexAtTime_iff.mp hconv z v
      x₁ (by linarith [hx₁.1]) x₂ (by linarith [hx₂.1]) a ha b hb hab
    have ht₁ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal a < ⊤) (hfin_seg x₁ hx₁)
    have ht₂ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal b < ⊤) (hfin_seg x₂ hx₂)
    have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ht₁, ht₂⟩).ne hle_enn
    rwa [ENNReal.toReal_add ht₁.ne ht₂.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hreal
  have hg_cont : ContinuousOn (fun x ↦ (Λ (τ, z, x • v)).toReal) (Ioo (1 / 2 : ℝ) (μ_low⁻¹)) := by
    rw [← interior_Icc]; exact hconv_g.continuousOn_interior
  exact hg_cont.comp (continuousOn_inv₀.mono fun q hq ↦ (hμ_pos.trans_le hq.1).ne')
    fun q hq ↦ ⟨by linarith [(one_le_inv₀ (hμ_pos.trans_le hq.1)).mpr hq.2],
      (inv_anti₀ hμ_pos hq.1).trans_lt (inv_strictAnti₀ hμ_low_pos hμ_low_lt_μ)⟩

private lemma twoEndpoint_slowdown_set_of_hasGrowthConditionMBt {p t T lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hStruct : HasStructurePropsOn t T Λ) (hd : IsDistanceLikeOn t T d)
    (hyW : MemW1pInterval p t T y)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hlam_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam)
    (hP_sel : ∀ᵐ s ∂volume.restrict (Icc t T), ∀ z ∈ y '' Icc t T, ∀ v,
      (perspectiveSubdiff Λ s z v).Nonempty → P (s, z, v) ∈ perspectiveSubdiff Λ s z v)
    (hinf : ∀ ρ : ℝ, 0 < ρ → ∃ m_inf : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ < lam → (s, z, v) ∈ effectiveDom t T Λ →
        ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) →
        m_inf ≤ P (s, z, v))
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    ∃ (lam₁ μ m_inf M_b : ℝ) (Ω : Set ℝ),
      0 < lam₁ ∧ lam₁ < lam ∧ 0 < μ ∧ μ < 1 ∧ 0 ≤ M_b ∧
      MeasurableSet Ω ∧ Ω ⊆ Icc t T ∧ 0 < (volume Ω).toReal ∧
      ∀ τ ∈ Ω, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ ∧
        (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M_b ∧
        P (τ, y τ, μ⁻¹ • deriv y τ) ∈ perspectiveSubdiff Λ τ (y τ) (μ⁻¹ • deriv y τ) ∧
        m_inf ≤ P (τ, y τ, μ⁻¹ • deriv y τ) := by
  obtain ⟨hstar, hrad⟩ := hasStructurePropsOn_iff.mp hStruct
  have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hrad
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  have hy_cont := hyW.continuousOn hlt.le
  have hy_int := hyW.integrableOn_deriv hp hlt.le
  let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
  have hI_nn : 0 ≤ I_norm := integral_nonneg fun _ ↦ norm_nonneg _
  let lam₁ : ℝ := (I_norm / (T - t) + lam) / 2
  have hlam₁_gt_avg : I_norm / (T - t) < lam₁ := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_pos : 0 < lam₁ := (div_nonneg hI_nn hT_pos.le).trans_lt hlam₁_gt_avg
  let μ₀ : ℝ := (I_norm / (lam₁ * (T - t)) + 1) / 2
  have hμ₀_pos : 0 < μ₀ := by
    have : 0 ≤ I_norm / (lam₁ * (T - t)) := div_nonneg hI_nn (mul_pos hlam₁_pos hT_pos).le
    dsimp [μ₀]; linarith
  have hI_lt1 : I_norm / (lam₁ * (T - t)) < 1 :=
    (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr ((div_lt_iff₀ hT_pos).mp hlam₁_gt_avg)
  have hμ₀_lt1 : μ₀ < 1 := by dsimp [μ₀]; linarith
  let θ : ℝ := I_norm / (μ₀ * lam₁ * (T - t))
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity : 0 < μ₀ * lam₁ * (T - t))]
    have h1 : I_norm / (lam₁ * (T - t)) < μ₀ := by dsimp [μ₀]; linarith
    have h2 : I_norm < μ₀ * (lam₁ * (T - t)) := (div_lt_iff₀ (mul_pos hlam₁_pos hT_pos)).mp h1
    linarith [show μ₀ * (lam₁ * (T - t)) = μ₀ * lam₁ * (T - t) by ring]
  have h1θ_pos : 0 < (1 - θ) * (T - t) := mul_pos (sub_pos.mpr hθ_lt1) hT_pos
  have hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume :=
    hy_int.norm.congr (hu_ae.mono fun _ h ↦ congrArg norm h)
  have hθ_eq : (∫ τ in Icc t T, ‖u_mk τ‖) / (μ₀ * lam₁) = θ * (T - t) := by
    have hI_eq : ∫ τ in Icc t T, ‖u_mk τ‖ = I_norm :=
      integral_congr_ae (hu_ae.symm.mono fun _ h ↦ congrArg norm h)
    rw [hI_eq]; dsimp [θ]; field_simp [hT_pos.ne', hμ₀_pos.ne', hlam₁_pos.ne']
  have hae_null : volume ({τ ∈ Icc t T | deriv y τ ≠ u_mk τ} ∪
      {τ ∈ Icc t T | ¬ IsRadiallyConvexAtTime Λ τ} ∪ {τ ∈ Icc t T | ¬ (∀ z ∈ y '' Icc t T, ∀ v,
      (perspectiveSubdiff Λ τ z v).Nonempty → P (τ, z, v) ∈ perspectiveSubdiff Λ τ z v)}) = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_ <;>
      [have h0 := ae_iff.mp hu_ae; have h0 := ae_iff.mp hconv_ae; have h0 := ae_iff.mp hP_sel] <;>
      rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
  have hΛ_meas := (isFactoredLagrangianOn_iff.mp hBasic).1
  let y_cut : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ y (max t (min T τ))
  have hy_cut_cont : Continuous y_cut :=
    hy_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun τ ↦ ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩
  have hy_cut_eq : ∀ τ ∈ Icc t T, y_cut τ = y τ := fun τ hτ ↦ by
    dsimp [y_cut]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  rcases hDom with hReal | hL
  · obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hae_null
    obtain ⟨m_inf, hm_inf⟩ := hinf 1 zero_lt_one
    have hemp : ambientDomCompl t T Λ = ∅ := by
      ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ (hReal ω.1 h1 ω.2.1 ω.2.2).ne h2
    let Ω₀ := {τ ∈ Icc t T | ‖u_mk τ‖ < μ₀ * lam₁} \ N
    have hΩ₀_meas : MeasurableSet Ω₀ :=
      (measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)).diff
        hN_meas
    have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal :=
      h1θ_pos.trans_le ((measure_sdiff_null hN_vol).symm ▸
        measure_sublevel_norm_ge hlt hu_sm hu_int hlam₁_pos hμ₀_pos hθ_eq le_rfl)
    let h_fn : ℝ → ℝ≥0∞ := fun τ ↦ Λ (τ, y_cut τ, μ₀⁻¹ • u_mk τ)
    obtain ⟨k, hΩ_meas, hΩ_sub, hΩ_vol_pos⟩ := exists_nat_sublevel_pos_measure hΩ₀_meas
      (fun _ h ↦ h.1.1) hΩ₀_vol_pos (hΛ_meas.comp (measurable_id.prodMk
        (hy_cut_cont.measurable.prodMk (hu_sm.measurable.const_smul μ₀⁻¹))))
      fun τ hτ ↦ hReal τ hτ.1.1 _ _
    refine ⟨lam₁, μ₀, m_inf, (k : ℝ), {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}, hlam₁_pos, hlam₁_lt,
      hμ₀_pos, hμ₀_lt1, Nat.cast_nonneg k, hΩ_meas, hΩ_sub, hΩ_vol_pos, fun τ hτ ↦ ?_⟩
    have hτI : τ ∈ Icc t T := hΩ_sub hτ
    have hτ_eq : deriv y τ = u_mk τ := by
      by_contra hne; exact hτ.1.2 (hN_sub (Or.inl (Or.inl ⟨hτI, hne⟩)))
    have hconv_τ : IsRadiallyConvexAtTime Λ τ := by
      by_contra hnc; exact hτ.1.2 (hN_sub (Or.inl (Or.inr ⟨hτI, hnc⟩)))
    have hsel_τ : ∀ z ∈ y '' Icc t T, ∀ v,
        (perspectiveSubdiff Λ τ z v).Nonempty → P (τ, z, v) ∈ perspectiveSubdiff Λ τ z v := by
      by_contra hns; exact hτ.1.2 (hN_sub (Or.inr ⟨hτI, hns⟩))
    have hle_k : Λ (τ, y τ, μ₀⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
      have h1 := hτ.2; dsimp [h_fn] at h1; rw [← hy_cut_eq τ hτI, hτ_eq]
      simpa only [ENNReal.ofReal_natCast] using h1
    have hr_norm : ‖μ₀⁻¹ • deriv y τ‖ < lam := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ₀_pos), hτ_eq]
      have h1 := mul_lt_mul_of_pos_left hτ.1.1.2 (inv_pos.mpr hμ₀_pos)
      rw [inv_mul_cancel_left₀ hμ₀_pos.ne'] at h1; exact h1.trans hlam₁_lt
    exact ⟨hτ_eq, hτ.1.1.2, hReal τ hτI _ _,
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) hle_k,
      hsel_τ (y τ) ⟨τ, hτI, rfl⟩ _ (nonempty_perspectiveSubdiff_of_lt_top hτI hstar hconv_τ
        (hReal τ hτI _ _) (Or.inr ⟨1, zero_lt_one, hReal τ hτI _ _⟩)),
      hm_inf τ hτI (y τ) ⟨τ, hτI, rfl⟩ (μ₀⁻¹ • deriv y τ) hr_norm
        (mem_effectiveDom_iff.mpr ⟨hτI, hReal τ hτI _ _⟩)
        (by rw [setDistLike_apply, hemp, image_empty, sInf_empty]; exact le_top)⟩
  · have hLu := hL.to_velDistLike hd
    have hΛy_aem : AEMeasurable (fun τ ↦ Λ (τ, y τ, deriv y τ)) (volume.restrict (Icc t T)) :=
      hΛ_meas.comp_aemeasurable (aemeasurable_id.prodMk
        (((hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable).prodMk
          hy_int.aestronglyMeasurable.aemeasurable))
    let f_mk : ℝ → ℝ≥0∞ := hΛy_aem.mk (fun τ ↦ Λ (τ, y τ, deriv y τ))
    have hf_ae := hΛy_aem.ae_eq_mk
    have hf_ne_null : volume {τ ∈ Icc t T | Λ (τ, y τ, deriv y τ) ≠ f_mk τ} = 0 := by
      have h0 := ae_iff.mp hf_ae; rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
    obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ :=
      exists_measurable_superset_of_null (measure_union_null hae_null hf_ne_null)
    let L_val : ℝ := (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)).toReal
    let r : ℝ := (L_val + 1) / (((1 - θ) / 2) * (T - t)) + 1
    have hhalf_pos : 0 < ((1 - θ) / 2) * (T - t) := by linarith
    have hr_pos : 0 < r := by
      have : 0 ≤ L_val := ENNReal.toReal_nonneg; dsimp [r]; positivity
    have hL_div_r : L_val / r < ((1 - θ) / 2) * (T - t) := by
      rw [div_lt_iff₀ hr_pos]
      linarith [(div_lt_iff₀ hhalf_pos).mp (by dsimp [r]; linarith :
        (L_val + 1) / (((1 - θ) / 2) * (T - t)) < r)]
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_bound⟩ := tendstoTopAtDomBoundary_iff.mp hLu r hr_pos
    let μ_low : ℝ := max μ₀ (lam₁ / (lam₁ + ρ₀ / 2))
    have hμ_low_pos : 0 < μ_low := hμ₀_pos.trans_le (le_max_left _ _)
    have hμ_low_lt1 : μ_low < 1 :=
      max_lt hμ₀_lt1 ((div_lt_one (by positivity)).mpr (by linarith))
    have hμ_low_shift : (μ_low⁻¹ - 1) * lam₁ ≤ ρ₀ / 2 := by
      have h1 : lam₁ ≤ μ_low * (lam₁ + ρ₀ / 2) :=
        (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
      linarith [(inv_mul_le_iff₀ hμ_low_pos).mpr h1]
    let μ : ℝ := min ((1 + μ_low) / 2) (μ_low * (lam / lam₁))
    have hμ_low_lt_μ : μ_low < μ := lt_min (by linarith)
      ((lt_mul_iff_one_lt_right hμ_low_pos).mpr ((one_lt_div hlam₁_pos).mpr hlam₁_lt))
    have hμ_ge_μ₀ : μ₀ ≤ μ := (le_max_left _ _).trans hμ_low_lt_μ.le
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ_ge_μ₀
    have hμ_lt1 : μ < 1 := (min_le_left _ _).trans_lt (by linarith)
    let J := {τ ∈ Icc t T | f_mk τ < ENNReal.ofReal r}
    let Jc := {τ ∈ Icc t T | ENNReal.ofReal r ≤ f_mk τ}
    have hJc_meas : MeasurableSet Jc :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hΛy_aem.measurable_mk)
    have hJc_vol_lt : (volume Jc).toReal < ((1 - θ) / 2) * (T - t) := by
      have hmark : ENNReal.ofReal r * volume Jc ≤ ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) :=
        calc ENNReal.ofReal r * volume Jc
            = ∫⁻ _ in Jc, ENNReal.ofReal r := by rw [setLIntegral_const]
          _ ≤ ∫⁻ τ in Jc, f_mk τ := setLIntegral_mono' hJc_meas fun _ h ↦ h.2
          _ ≤ ∫⁻ τ in Icc t T, f_mk τ := lintegral_mono_set fun _ h ↦ h.1
          _ = ∫⁻ τ in Icc t T, Λ (τ, y τ, deriv y τ) := lintegral_congr_ae hf_ae.symm
      have hreal := ENNReal.toReal_mono hΛ_int.ne hmark
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le] at hreal
      exact ((le_div_iff₀' hr_pos).mpr hreal).trans_lt hL_div_r
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ω₀ := (A ∩ J) \ N
    have hΩ₀_meas : MeasurableSet Ω₀ :=
      ((measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)).inter
        (measurableSet_Icc.inter (measurableSet_lt hΛy_aem.measurable_mk measurable_const))).diff
        hN_meas
    have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal := by
      have hA_fin : volume A ≠ ⊤ :=
        ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt measure_Icc_lt_top).ne
      have hAJ_fin : volume (A ∩ J) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt hA_fin.lt_top).ne
      have hJc_fin : volume Jc ≠ ⊤ :=
        ((measure_mono (fun _ h ↦ h.1 : Jc ⊆ Icc t T)).trans_lt measure_Icc_lt_top).ne
      have hsub_le : volume (A \ N) ≤ volume (A ∩ J) + volume Jc :=
        (measure_mono (fun τ (hτ : τ ∈ A \ N) ↦ by
          by_cases hf : f_mk τ < ENNReal.ofReal r
          · exact Or.inl ⟨hτ.1, hτ.1.1, hf⟩
          · exact Or.inr ⟨hτ.1.1, not_lt.mp hf⟩)).trans (measure_union_le _ _)
      have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAJ_fin, hJc_fin⟩) hsub_le
      rw [ENNReal.toReal_add hAJ_fin hJc_fin, measure_sdiff_null hN_vol] at hle_real
      have hA_le : (1 - θ) * (T - t) ≤ (volume A).toReal :=
        measure_sublevel_norm_ge hlt hu_sm hu_int hlam₁_pos hμ₀_pos hθ_eq hμ_ge_μ₀
      have hΩ₀_ge : (volume (A ∩ J)).toReal ≤ (volume Ω₀).toReal := by
        rw [show Ω₀ = (A ∩ J) \ N from rfl, measure_sdiff_null hN_vol]
      linarith
    have hΩ₀_ray : ∀ τ ∈ Ω₀, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        IsRadiallyConvexAtTime Λ τ ∧
        (∀ z ∈ y '' Icc t T, ∀ v,
          (perspectiveSubdiff Λ τ z v).Nonempty → P (τ, z, v) ∈ perspectiveSubdiff Λ τ z v) ∧
        ∀ s_r ∈ Icc μ_low 1, (τ, y τ, s_r⁻¹ • deriv y τ) ∈ effectiveDom t T Λ ∧
          ‖s_r⁻¹ • deriv y τ‖ < lam := by
      intro τ hτ
      have hτI : τ ∈ Icc t T := hτ.1.1.1
      have hτ_eq : deriv y τ = u_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inl (Or.inl (Or.inl ⟨hτI, hne⟩))))
      have hconv_τ : IsRadiallyConvexAtTime Λ τ := by
        by_contra hnc; exact hτ.2 (hN_sub (Or.inl (Or.inl (Or.inr ⟨hτI, hnc⟩))))
      have hsel_τ : ∀ z ∈ y '' Icc t T, ∀ v,
          (perspectiveSubdiff Λ τ z v).Nonempty → P (τ, z, v) ∈ perspectiveSubdiff Λ τ z v := by
        by_contra hns; exact hτ.2 (hN_sub (Or.inl (Or.inr ⟨hτI, hns⟩)))
      have hτ_f : Λ (τ, y τ, deriv y τ) = f_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inr ⟨hτI, hne⟩))
      have hΛ_lt_r : Λ (τ, y τ, deriv y τ) < ENNReal.ofReal r := hτ_f.symm ▸ hτ.1.2.2
      have hdom_τ : (τ, y τ, deriv y τ) ∈ effectiveDom t T Λ :=
        mem_effectiveDom_iff.mpr ⟨hτI, hΛ_lt_r.trans ENNReal.ofReal_lt_top⟩
      have hdist_ρ₀ : ENNReal.ofReal ρ₀ ≤
          setDistLike velDistLike (τ, y τ, deriv y τ) (ambientDomCompl t T Λ) := by
        by_contra! hlt_d
        exact (hΛ_lt_r.trans_le (hρ₀_bound τ (y τ) (deriv y τ) hdom_τ hlt_d.le
          ⟨hτI, τ, hτI, rfl⟩)).false
      have hdy_le : ‖deriv y τ‖ ≤ lam₁ := by
        rw [hτ_eq]; exact hτ.1.1.2.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le)
      refine ⟨hτ_eq, hτ.1.1.2, hconv_τ, hsel_τ, fun s_r hs_r ↦ ?_⟩
      have hs_r_pos : 0 < s_r := hμ_low_pos.trans_le hs_r.1
      have hinv_le : s_r⁻¹ ≤ μ_low⁻¹ := inv_anti₀ hμ_low_pos hs_r.1
      have hshift : ‖s_r⁻¹ • deriv y τ - deriv y τ‖ ≤ ρ₀ / 2 := by
        have h1pos : 0 ≤ s_r⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hs_r_pos).mpr hs_r.2)
        rw [show s_r⁻¹ • deriv y τ - deriv y τ = (s_r⁻¹ - 1) • deriv y τ by
          rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_nonneg h1pos]
        exact (mul_le_mul_of_nonneg_left hdy_le h1pos).trans
          ((mul_le_mul_of_nonneg_right (sub_le_sub_right hinv_le 1) hlam₁_pos.le).trans
            hμ_low_shift)
      obtain ⟨hdom_sr, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
        hasVelTriangleOn_velDistLike hρ₀_pos hτI hdist_ρ₀ hshift
      have hnorm_sr : ‖s_r⁻¹ • deriv y τ‖ < lam := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_r_pos), hτ_eq]
        have h1 := mul_lt_mul_of_pos_left hτ.1.1.2 (inv_pos.mpr hs_r_pos)
        have h2 := mul_le_mul hinv_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hlam₁_pos.le)
          (mul_nonneg hμ_pos.le hlam₁_pos.le) (inv_nonneg.mpr hμ_low_pos.le)
        have h3 : μ_low⁻¹ * (μ_low * (lam / lam₁) * lam₁) = lam := by
          field_simp [hμ_low_pos.ne', hlam₁_pos.ne']
        exact h1.trans_le (h2.trans_eq h3)
      exact ⟨hdom_sr, hnorm_sr⟩
    let h_term : ℚ → ℝ → ℝ≥0∞ := fun q τ ↦
      if μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 then Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) else 0
    let h_fn : ℝ → ℝ≥0∞ := fun τ ↦ ⨆ q : ℚ, h_term q τ
    have hh_meas : Measurable h_fn := Measurable.iSup fun q ↦ by
      by_cases hq : μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
      · simp only [h_term, hq, and_self, ↓reduceIte]
        exact hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
          (hu_sm.measurable.const_smul (q : ℝ)⁻¹)))
      · simp only [h_term, hq, ↓reduceIte]; exact measurable_const
    have h_cont_ray : ∀ τ ∈ Ω₀,
        ContinuousOn (fun q : ℝ ↦ (Λ (τ, y_cut τ, q⁻¹ • u_mk τ)).toReal) (Icc μ 1) := by
      intro τ hτ; obtain ⟨hτ_eq, -, hconv_τ, -, hray⟩ := hΩ₀_ray τ hτ
      simpa only [hy_cut_eq τ hτ.1.1.1, ← hτ_eq] using
        continuousOn_perspective_ray_toReal hτ.1.1.1 hstar hconv_τ hμ_low_pos hμ_low_lt_μ hμ_lt1
          fun s_r hs_r ↦ (mem_effectiveDom_iff.mp (hray s_r hs_r).1).2
    have hΩ₀_fin : ∀ τ ∈ Ω₀, h_fn τ < ⊤ := by
      intro τ hτ; obtain ⟨hτ_eq, -, -, -, hray⟩ := hΩ₀_ray τ hτ
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h_cont_ray τ hτ)
      refine (iSup_le (a := ENNReal.ofReal (max C 0)) fun q ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      by_cases hq : μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
      · simp only [h_term, hq, and_self, ↓reduceIte]
        have hfin_q : Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) < ⊤ := by
          rw [hy_cut_eq τ hτ.1.1.1, ← hτ_eq]
          exact (mem_effectiveDom_iff.mp (hray (q : ℝ) ⟨hμ_low_lt_μ.le.trans hq.1, hq.2⟩).1).2
        rw [← ENNReal.ofReal_toReal hfin_q.ne]
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans (hC (q : ℝ) hq) |>.trans (le_max_left C 0))
      · simp only [h_term, hq, ↓reduceIte]; exact bot_le
    obtain ⟨k, hΩ_meas, hΩ_sub, hΩ_vol_pos⟩ :=
      exists_nat_sublevel_pos_measure hΩ₀_meas (fun _ h ↦ h.1.1.1) hΩ₀_vol_pos hh_meas hΩ₀_fin
    obtain ⟨ρ_k, hρ_k_pos, hρ_k_bound⟩ :=
      tendstoTopAtDomBoundary_iff.mp hL ((k : ℝ) + 1) (by positivity)
    obtain ⟨m_inf, hm_inf⟩ := hinf ρ_k hρ_k_pos
    refine ⟨lam₁, μ, m_inf, (k : ℝ), {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}, hlam₁_pos, hlam₁_lt,
      hμ_pos, hμ_lt1, Nat.cast_nonneg k, hΩ_meas, hΩ_sub, hΩ_vol_pos, fun τ hτ ↦ ?_⟩
    have hτI : τ ∈ Icc t T := hΩ_sub hτ
    obtain ⟨hτ_eq, hτ_norm, hconv_τ, hsel_τ, hray⟩ := hΩ₀_ray τ hτ.1
    have hμ_dom := (hray μ ⟨hμ_low_lt_μ.le, hμ_lt1.le⟩).1
    have hμ_fin : Λ (τ, y τ, μ⁻¹ • deriv y τ) < ⊤ := (mem_effectiveDom_iff.mp hμ_dom).2
    have hle_k : Λ (τ, y τ, μ⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
      rw [← ENNReal.ofReal_toReal hμ_fin.ne]; refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt_k
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (h_cont_ray τ hτ.1 μ ⟨le_rfl, hμ_lt1.le⟩ (isOpen_Ioi.mem_nhds (by
          simpa only [hy_cut_eq τ hτI, ← hτ_eq, mem_Ioi] using hlt_k)))
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (lt_min (by linarith : μ < μ + ε) hμ_lt1)
      have hq_mem : (q : ℝ) ∈ Icc μ 1 := ⟨hqa.le, hqb.le.trans (min_le_right _ _)⟩
      have hq_dist : dist (q : ℝ) μ < ε := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [min_le_left (μ + ε) 1]⟩
      have hle_fn : Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ) ≤ (k : ℝ≥0∞) :=
        ((by simp only [h_term, hq_mem.1, hq_mem.2, and_self, ↓reduceIte] :
          h_term q τ = Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ)) ▸
          le_iSup (fun q' ↦ h_term q' τ) q).trans hτ.2
      have hle_real := ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k)
        (by simpa only [ENNReal.ofReal_natCast] using hle_fn)
      have hgt : (k : ℝ) < (Λ (τ, y_cut τ, (q : ℝ)⁻¹ • u_mk τ)).toReal :=
        hball ⟨mem_ball.mpr hq_dist, hq_mem⟩
      linarith
    have hfin_ext : Λ (τ, y τ, (1 + (μ / μ_low - 1)) • (μ⁻¹ • deriv y τ)) < ⊤ := by
      have hsm : (1 + (μ / μ_low - 1)) • (μ⁻¹ • deriv y τ) = μ_low⁻¹ • deriv y τ := by
        rw [add_sub_cancel, smul_smul]; congr 1; field_simp [hμ_pos.ne', hμ_low_pos.ne']
      rw [hsm]; exact (mem_effectiveDom_iff.mp (hray μ_low ⟨le_rfl, hμ_low_lt1.le⟩).1).2
    have hμ_dist : ENNReal.ofReal ρ_k ≤
        setDistLike d (τ, y τ, μ⁻¹ • deriv y τ) (ambientDomCompl t T Λ) := by
      by_contra! hlt_d
      have hge := hρ_k_bound τ (y τ) (μ⁻¹ • deriv y τ) hμ_dom hlt_d.le ⟨hτI, τ, hτI, rfl⟩
      exact (hle_k.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith : (k : ℝ) < (k : ℝ) + 1))).not_ge hge
    exact ⟨hτ_eq, hτ_norm, hμ_fin, ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) hle_k,
      hsel_τ (y τ) ⟨τ, hτI, rfl⟩ _ (nonempty_perspectiveSubdiff_of_lt_top hτI hstar hconv_τ hμ_fin
        (Or.inr ⟨μ / μ_low - 1, sub_pos.mpr ((one_lt_div hμ_low_pos).mpr hμ_low_lt_μ), hfin_ext⟩)),
      hm_inf τ hτI (y τ) ⟨τ, hτI, rfl⟩ (μ⁻¹ • deriv y τ)
        (hray μ ⟨hμ_low_lt_μ.le, hμ_lt1.le⟩).2 hμ_dom hμ_dist⟩

/-- Claim 2 of Theorem 3.2 directly assuming Growth Condition `(M_B^t)` (`HasGrowthConditionMBt`)
for a perspective subgradient selection `P`: for any two-endpoint state-constrained trajectory
`y ∈ twoEndpointTraj p t T X Y S` with finite energy, bounded continuous strictly positive `Ψ`,
Growth Condition `(M_B^t)` for `P`, and either real-valued `Λ` or boundary divergence `(L_{y,Λ})`,
there is no Lavrentiev gap at `y`. -/
theorem noLavrentievGapAt_twoEndpointTraj_of_hasGrowthConditionMBt {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hd : IsDistanceLikeOn t T d)
    (hy : y ∈ twoEndpointTraj p t T X Y S)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    {P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hP_sel : ∀ᵐ s ∂volume.restrict (Icc t T), ∀ z ∈ y '' Icc t T, ∀ v,
      (perspectiveSubdiff Λ s z v).Nonempty → P (s, z, v) ∈ perspectiveSubdiff Λ s z v)
    (hMBt : HasGrowthConditionMBt t T Λ d y P)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    NoLavrentievGapAt p t T Λ Ψ (twoEndpointTraj p t T X Y S) y := by
  obtain ⟨hyW, hy_t, hy_T, hy_img⟩ := mem_twoEndpointTraj_iff.mp hy
  rcases htT.eq_or_lt with rfl | hlt
  · rw [noLavrentievGapAt_iff]
    refine ⟨fun _ _ ↦ y t, fun _ ↦ ?_, by simp [factoredEnergy_apply],
      by rw [tendstoInW1pInterval_iff]; exact ⟨by simp, by simp⟩⟩
    have hlip : IsLipschitzCurveOn t t (fun _ ↦ y t) :=
      isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const (y t)).lipschitzOnWith⟩
    exact ⟨hlip, mem_twoEndpointTraj_iff.mpr ⟨hlip.memW1pInterval le_rfl, hy_t, hy_T,
      by rintro _ ⟨s, _, rfl⟩; exact hy_img ⟨t, left_mem_Icc.mpr le_rfl, rfl⟩⟩⟩
  · obtain ⟨hstar, hrad⟩ := hasStructurePropsOn_iff.mp hStruct
    have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hrad
    obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
    have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
      (lintegral_lagrangian_le_div_of_psi_ge (Λ := Λ) hmΨ hPΨ').trans_lt
        (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
    obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
    have hy_int := hyW.integrableOn_deriv hp htT
    let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
    have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
    have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
    obtain ⟨lam, hlam_gt, hinf, ν₀, hν₀, M_sup, hMsup⟩ := hasGrowthConditionMBt_iff.mp hMBt
    obtain ⟨lam₁, μ, m_inf, M_b, Ω, hlam₁_pos, _, hμ_pos, hμ_lt1, hM_nn, hΩ_meas, hΩ_sub,
      hΩ_vol_pos, hΩ_prop⟩ := twoEndpoint_slowdown_set_of_hasGrowthConditionMBt hlt hp hBasic
        hStruct hd hyW hu_sm hu_ae hΛ_int hlam_gt hP_sel hinf hDom
    let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
    let N₀ : ℝ := max lam₁ (I_norm / ((1 - μ) * (volume Ω).toReal))
    let ν : ℕ → ℝ := fun h ↦ N₀ + (h : ℝ) + 1
    have hν_ge_lam : ∀ h, lam₁ ≤ ν h := fun h ↦ by
      dsimp [ν]; linarith [le_max_left lam₁ (I_norm / ((1 - μ) * (volume Ω).toReal)),
        (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hν_pos : ∀ h, 0 < ν h := fun h ↦ hlam₁_pos.trans_le (hν_ge_lam h)
    have hν_top : Tendsto ν atTop atTop := Filter.tendsto_atTop_mono (fun h ↦ by
      dsimp [ν]; linarith [hlam₁_pos.le.trans (le_max_left lam₁
        (I_norm / ((1 - μ) * (volume Ω).toReal)))]) tendsto_natCast_atTop_atTop
    let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
    let ε : ℕ → ℝ := fun h ↦ ∫ τ in Sh h, (‖u_mk τ‖ / ν h - 1)
    have hε_bounds : ∀ h, 0 ≤ ε h ∧ ε h ≤ I_norm / ν h := fun h ↦ by
      have hp0 := reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
        MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
      exact ⟨hp0.2.2.2.1, hp0.2.2.2.2.1⟩
    have hε_div_le : ∀ h, ε h / (1 - μ) ≤ (volume Ω).toReal := fun h ↦ by
      have h1 : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ ν h := by
        dsimp [ν]; linarith [le_max_right lam₁ (I_norm / ((1 - μ) * (volume Ω).toReal)),
          (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      have h2 := (div_le_iff₀ (hν_pos h)).mpr ((div_le_iff₀ (mul_pos h1μ_pos hΩ_vol_pos)).mp h1
        |>.trans_eq (mul_comm _ _))
      exact (div_le_iff₀ h1μ_pos).mpr ((hε_bounds h).2.trans (h2.trans_eq (mul_comm _ _)))
    choose Sig hSig_meas hSig_subΩ hSig_vol_eq using fun h ↦
      exists_measurable_subset_volume_eq htT hΩ_meas hΩ_sub
        (div_nonneg (hε_bounds h).1 h1μ_pos.le) (hε_div_le h)
    have hSig_sub : ∀ h, Sig h ⊆ Icc t T := fun h ↦ (hSig_subΩ h).trans hΩ_sub
    have hSig_disj : ∀ h, Disjoint (Sh h) (Sig h) := fun h ↦
      Set.disjoint_left.mpr fun τ hτS hτSig ↦ by
        have hlt_u := (hΩ_prop τ (hSig_subΩ h hτSig)).2.1
        have hle_ν := (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le).trans (hν_ge_lam h)
        linarith [hτS.2]
    have hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h := fun h τ hτ ↦
      (hΩ_prop τ (hSig_subΩ h hτ)).2.1.le.trans (mul_le_mul_of_nonneg_left (hν_ge_lam h) hμ_pos.le)
    have hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0) := by
      have hreal_zero : Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun h ↦ ?_)
          (by simpa only [zero_div] using
            ((tendsto_const_nhds (x := I_norm)).div_atTop hν_top).div_const (1 - μ))
        rw [hSig_vol_eq h]; exact div_le_div_of_nonneg_right (hε_bounds h).2 h1μ_pos.le
      rw [← ENNReal.ofReal_zero]
      refine ((ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero).congr' ?_
      filter_upwards with h
      exact ENNReal.ofReal_toReal ((measure_mono (hSig_sub h)).trans_lt measure_Icc_lt_top).ne
    let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) (Sig h) μ (ν h)
    let φ : ℕ → ℝ → ℝ := fun h ↦ reparamFromLeft t (w h)
    have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
      (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
    have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
    have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T :=
      fun h ↦ absolutelyContinuousOnInterval_reparamFromLeft htT (hw_int h)
    have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
      fun h ↦ ae_deriv_reparamFromLeft htT (hw_int h)
    have hφ_ge : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ := fun h ↦
      (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
    have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
      (hφ_ge h).mono fun _ hμτ ↦ hμ_pos.trans_le hμτ
    have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
      fun h ↦ by filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2
                 exact h2 ▸ h1
    have hφ_t : ∀ h, φ h t = t := fun h ↦ reparamFromLeft_self t (w h)
    have hφ_T : ∀ h, φ h T = T := fun h ↦ by
      dsimp [φ]; rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT,
        ← integral_Icc_eq_integral_Ioc, (hprops h).2.2.2.2.2.2.1, hSig_vol_eq h]
      field_simp [h1μ_pos.ne']; ring
    have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by rw [hφ_t h, hφ_T h]
    let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
    rw [noLavrentievGapAt_iff]
    refine ⟨ySeq, fun h ↦ ?_, ?_, ?_⟩
    · have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) hμ_pos
        (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)
      obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
      have hψt := hinv.1 (left_mem_Icc.mpr htT); rw [hφ_t h] at hψt
      have hψT := hinv.1 (right_mem_Icc.mpr htT); rw [hφ_T h] at hψT
      exact ⟨hW.1, mem_twoEndpointTraj_iff.mpr ⟨hW.2.1,
        show y (reparamInvOn (φ h) t T t) = X by rw [hψt, hy_t],
        show y (reparamInvOn (φ h) t T T) = Y by rw [hψT, hy_T], hW.2.2.2.trans hy_img⟩⟩
    · refine factoredEnergy_reparam_bound_of_mul_bounds htT hp hBasic hS hstar hyW hu_sm hu_ae
        hΛ_int hBΨ hCΨ hν₀ (le_max_right M_sup 0) (le_max_right (-m_inf) 0) hμ_pos hμ_lt1.le hM_nn
        hlam₁_pos hν_ge_lam hν_top hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol
        (fun hμ1 ↦ (hμ_lt1.ne hμ1).elim) (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.1)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.2.1)
        (fun h τ hτ ↦ by
          have hpτ := hΩ_prop τ (hSig_subΩ h hτ); rw [hpτ.1]
          exact hpτ.2.1.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le))
        ?_ ?_ hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)
      · filter_upwards [ae_restrict_mem measurableSet_Icc, hP_sel, hconv_ae] with
          s₂ hs₂ hsel_s₂ hconv_s₂ z hz v νh hνh hgt hfin
        have hνh_pos : 0 < νh := hν₀.trans_le hνh
        have hv_pos : 0 < ‖v‖ := hνh_pos.trans hgt
        let w_v : EuclideanSpace ℝ (Fin n) := (νh / ‖v‖) • v
        have hw_fin : Λ (s₂, z, w_v) < ⊤ :=
          hasStarShapedVelDom_iff.mp hstar s₂ hs₂ z v (νh / ‖v‖) hfin
            (div_pos hνh_pos hv_pos) (div_le_one_of_le₀ hgt.le (norm_nonneg v))
        have hm_gt1 : 1 < ‖v‖ / νh := (one_lt_div hνh_pos).mpr hgt
        have hsmul_v : (1 + (‖v‖ / νh - 1)) • w_v = v := by
          dsimp [w_v]; rw [add_sub_cancel, smul_smul]
          rw [show (‖v‖ / νh) * (νh / ‖v‖) = 1 by field_simp [hνh_pos.ne', hv_pos.ne'], one_smul]
        have hP_mem := hsel_s₂ z hz w_v (nonempty_perspectiveSubdiff_of_lt_top hs₂ hstar hconv_s₂
          hw_fin (Or.inr ⟨‖v‖ / νh - 1, sub_pos.mpr hm_gt1, by rwa [hsmul_v]⟩))
        have hw_norm : ν₀ ≤ ‖w_v‖ := by
          dsimp [w_v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hνh_pos hv_pos),
            div_mul_cancel₀ _ hv_pos.ne']; exact hνh
        have hP_le := (hMsup s₂ hs₂ z hz w_v hw_norm (mem_effectiveDom_iff.mpr ⟨hs₂, hw_fin⟩)).trans
          (le_max_left M_sup 0)
        have hinv_eq : (‖v‖ / νh)⁻¹ • v = w_v := by dsimp [w_v]; rw [inv_div]
        have hrescaled := mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul
          (zero_lt_one.trans hm_gt1) hfin (hinv_eq.symm ▸ hP_mem)
        rw [hinv_eq] at hrescaled
        have hmul_le := mul_le_mul_of_nonneg_right hP_le (sub_pos.mpr hm_gt1).le
        linarith [mul_comm (‖v‖ / νh) (Λ (s₂, z, w_v)).toReal]
      · intro h
        refine Filter.Eventually.of_forall fun τ hτSig hμ_lt hΛ_fin _ ↦ ?_
        have hpτ := hΩ_prop τ (hSig_subΩ h hτSig)
        have hrescaled := mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul
          hμ_pos hΛ_fin hpτ.2.2.2.2.1
        have h1μ_nn : 0 ≤ 1 - μ := sub_nonneg.mpr hμ_lt.le
        have hprod : P (τ, y τ, μ⁻¹ • deriv y τ) * (μ - 1) ≤ max (-m_inf) 0 * (1 - μ) :=
          calc P (τ, y τ, μ⁻¹ • deriv y τ) * (μ - 1)
              = (-P (τ, y τ, μ⁻¹ • deriv y τ)) * (1 - μ) := by ring
            _ ≤ (-m_inf) * (1 - μ) :=
                mul_le_mul_of_nonneg_right (neg_le_neg hpτ.2.2.2.2.2) h1μ_nn
            _ ≤ max (-m_inf) 0 * (1 - μ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h1μ_nn
        linarith
    · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae hμ_pos hμ_lt1.le hν_pos hν_top
        hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_ac hφ_deriv hφ_surj
        (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)

end GrowthConditionMBtGap

end Papers.arxiv_2201_07222
