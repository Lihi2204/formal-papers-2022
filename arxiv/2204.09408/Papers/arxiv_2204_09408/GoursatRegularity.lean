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

public import Papers.arxiv_2204_09408.GoursatLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# `C²` Regularity for the Linear Second-Order Hyperbolic Goursat Problem

This module completes Section 5.3 (Eqs. (5.9)–(5.10)) of
`char_pal_gen.tex`: upgrading `C¹` solutions of the linear
Goursat Volterra integral system to `C²` on `goursatQuad x₁₀ x₂₀` when `a, b, c, f` are `C¹` on
`goursatQuad x₁₀ x₂₀` and the characteristic data `φ, ψ` are `C²` on `[x₂₀, ∞)` and `[x₁₀, ∞)`.

## Main declarations

* `goursatLinear_c2_regularity`: `C²` regularity upgrade for `C¹` solutions of Eq. (5.10).
* `goursatLinear_c2_regularity_of_classicalSol`: `C²` regularity for `IsGoursatClassicalSol`.
* `goursatLinear_exists_c2_solution`: global existence and uniqueness of the `C²` solution to
  Eqs. (5.9)–(5.10) on `goursatQuad x₁₀ x₂₀`, under standard Lean axioms.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.3, Eqs. (5.9)–(5.10), lines 481–503.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral Real

/-! ### Parametric 1D Volterra differentiation via Bielecki contraction and Grönwall -/

section VolterraParametricDerivative

private abbrev BoxCarrier (a₀ a₁ b₀ b₁ : ℝ) : Type := ↥(Icc a₀ a₁) × ↥(Icc b₀ b₁)

private def projBox (a₀ a₁ b₀ b₁ : ℝ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (x : ℝ × ℝ) :
    BoxCarrier a₀ a₁ b₀ b₁ :=
  (Set.projIcc a₀ a₁ ha x.1, Set.projIcc b₀ b₁ hb x.2)

private lemma box_abs_bound {a₀ a₁ b₀ b₁ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc a₀ a₁ ×ˢ Icc b₀ b₁)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc a₀ a₁ ×ˢ Icc b₀ b₁, |g y| ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  exact ⟨max 0 K₀, le_max_left _ _, fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hK₀ y hy : |g y| ≤ K₀).trans (le_max_right _ _)⟩

private lemma exp_integral_bound_box {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b) :
    (∫ t in a..b, Real.exp (M * (t - a))) ≤ M⁻¹ * Real.exp (M * (b - a)) := by
  have hder : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ M⁻¹ * Real.exp (M * (s - a))) (Real.exp (M * (t - a))) t := fun t _ ↦
    ((((hasDerivAt_id' t).sub_const a).const_mul M).exp.const_mul M⁻¹).congr_deriv
      (by simp only [mul_one]; rw [mul_left_comm, inv_mul_cancel₀ hM.ne', mul_one])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hab)]
  linarith [mul_nonneg (inv_nonneg.mpr hM.le) (Real.exp_pos (M * (a - a))).le]

private lemma box_abs_integral_sub_le {a b : ℝ} (hab : a ≤ b) {g₁ g₂ h : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hbd : ∀ t ∈ Icc a b, |g₁ t - g₂ t| ≤ h t) :
    |(∫ t in a..b, g₁ t) - ∫ t in a..b, g₂ t| ≤ ∫ t in a..b, h t := by
  rw [← intervalIntegral.integral_sub (hg₁.intervalIntegrable_of_Icc hab)
    (hg₂.intervalIntegrable_of_Icc hab)]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab ((hg₁.sub hg₂).norm.intervalIntegrable_of_Icc hab)
      (hh.intervalIntegrable_of_Icc hab) fun t ht ↦ by simpa [Real.norm_eq_abs] using hbd t ht)

private lemma uniform_slice_diff_bound {a₀ a₁ b₀ b₁ : ℝ} {g gt : ℝ × ℝ → ℝ}
    (hgt : ContinuousOn gt (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hd : ∀ y ∈ Icc b₀ b₁, ∀ t ∈ Icc a₀ a₁,
      HasDerivWithinAt (fun τ ↦ g (τ, y)) (gt (t, y)) (Icc a₀ a₁) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₁ ∈ Icc a₀ a₁, ∀ t ∈ Icc a₀ a₁, |t - x₁| < δ → ∀ y ∈ Icc b₀ b₁,
      |(g (t, y) - g (x₁, y)) - (t - x₁) * gt (x₁, y)| ≤ ε * |t - x₁| := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hgt
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ, fun x₁ hx₁ t ht htx₁ y hy ↦ ?_⟩
  have hsub : uIcc x₁ t ⊆ Icc a₀ a₁ := (convex_Icc a₀ a₁).ordConnected.uIcc_subset hx₁ ht
  have hmvt := (convex_uIcc x₁ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ g (τ, y) - τ * gt (x₁, y)) (f' := fun τ ↦ gt (τ, y) - gt (x₁, y))
    (fun τ hτ ↦ ((hd y hy τ (hsub hτ)).mono hsub).sub
      ((((hasDerivAt_id' τ).mul_const (gt (x₁, y))).congr_deriv (one_mul _)).hasDerivWithinAt))
    (fun τ hτ ↦ by
      have hdist : dist (τ, y) (x₁, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hτ).trans_lt htx₁
      simpa [Real.norm_eq_abs, Real.dist_eq] using
        (hδ_unif (τ, y) ⟨hsub hτ, hy⟩ (x₁, y) ⟨hx₁, hy⟩ hdist).le)
    left_mem_uIcc right_mem_uIcc
  have heq : (g (t, y) - t * gt (x₁, y)) - (g (x₁, y) - x₁ * gt (x₁, y)) =
      (g (t, y) - g (x₁, y)) - (t - x₁) * gt (x₁, y) := by ring
  simpa [Real.norm_eq_abs, heq] using hmvt

private lemma bielecki_gronwall_1d {b₀ b₁ C₀ K : ℝ} (hb : b₀ < b₁) (hC₀ : 0 ≤ C₀)
    (hK : 0 ≤ K) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc b₀ b₁))
    (hbound : ∀ s ∈ Icc b₀ b₁, |φ s| ≤ C₀ + K * ∫ y in b₀..s, |φ y|) :
    ∀ s ∈ Icc b₀ b₁,
      |φ s| ≤ 2 * C₀ * Real.exp (max (1 : ℝ) (2 * (K + 1)) * (b₁ - b₀)) := by
  let M₁ : ℝ := max 1 (2 * (K + 1))
  have hM : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : K * M₁⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith [le_max_right (1 : ℝ) (2 * (K + 1))]
  let w : ℝ → ℝ := fun s ↦ |φ s| * Real.exp (-M₁ * (s - b₀))
  obtain ⟨p, hp_mem, hp_max⟩ := isCompact_Icc.exists_isMaxOn ⟨b₀, left_mem_Icc.mpr hb.le⟩
    (hφ.abs.fun_mul (Continuous.continuousOn (by fun_prop)) : ContinuousOn w (Icc b₀ b₁))
  let W : ℝ := w p
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hpt : ∀ y ∈ Icc b₀ b₁, |φ y| ≤ W * Real.exp (M₁ * (y - b₀)) := fun y hy ↦ by
    have hm := mul_le_mul_of_nonneg_right (hp_max hy) (Real.exp_pos (M₁ * (y - b₀))).le
    rw [mul_assoc, ← Real.exp_add] at hm; simpa [W, w, neg_mul] using hm
  have hI_bd : (∫ y in b₀..p, |φ y|) ≤ W * M₁⁻¹ * Real.exp (M₁ * (p - b₀)) := by
    have hmono := intervalIntegral.integral_mono_on hp_mem.1
      ((hφ.abs.mono (Icc_subset_Icc_right hp_mem.2)).intervalIntegrable_of_Icc
        (μ := volume) hp_mem.1)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc
        (μ := volume) hp_mem.1) fun y hy ↦ hpt y ⟨hy.1, hy.2.trans hp_mem.2⟩
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left (exp_integral_bound_box hM hp_mem.1)
      hW_nn).trans_eq (by ring))
  have hcomb : |φ p| ≤ C₀ + (1 / 2) * W * Real.exp (M₁ * (p - b₀)) := by
    have h1 := (mul_le_mul_of_nonneg_left hI_bd hK).trans_eq (by ring :
      K * (W * M₁⁻¹ * Real.exp (M₁ * (p - b₀))) = (K * M₁⁻¹) * (W * Real.exp (M₁ * (p - b₀))))
    have h2 := (mul_le_mul_of_nonneg_right hKM
      (mul_nonneg hW_nn (Real.exp_pos (M₁ * (p - b₀))).le)).trans_eq (by ring :
      (1 / 2) * (W * Real.exp (M₁ * (p - b₀))) = (1 / 2) * W * Real.exp (M₁ * (p - b₀)))
    exact (hbound p hp_mem).trans (add_le_add le_rfl (h1.trans h2))
  have hW_two : W ≤ 2 * C₀ := by
    have hm := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-M₁ * (p - b₀))).le
    rw [add_mul, mul_assoc ((1 / 2 : ℝ) * W), ← Real.exp_add] at hm
    have hC_le : C₀ * Real.exp (-M₁ * (p - b₀)) ≤ C₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hp_mem.1]))
        hC₀).trans_eq (mul_one _)
    have hW_eq : |φ p| * Real.exp (-M₁ * (p - b₀)) = W := rfl
    have hhalf : (1 / 2) * W * Real.exp (M₁ * (p - b₀) + -M₁ * (p - b₀)) = (1 / 2) * W := by
      norm_num [neg_mul]
    linarith
  intro s hs
  exact (hpt s hs).trans (mul_le_mul hW_two
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM.le))
    (Real.exp_pos _).le (by linarith))

private lemma volterra_param_fixed_point {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁)
    {α' : ℝ → ℝ} {A At Bt G : ℝ × ℝ → ℝ}
    (hα' : ContinuousOn α' (Icc a₀ a₁))
    (hA : ContinuousOn A (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hAt : ContinuousOn At (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hBt : ContinuousOn Bt (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hG : ContinuousOn G (Icc a₀ a₁ ×ˢ Icc b₀ b₁)) :
    ∃ q : ℝ × ℝ → ℝ, ContinuousOn q (Icc a₀ a₁ ×ˢ Icc b₀ b₁) ∧
      ∀ t ∈ Icc a₀ a₁, ∀ s ∈ Icc b₀ b₁,
        q (t, s) = α' t +
          ∫ y in b₀..s, (A (t, y) * q (t, y) + At (t, y) * G (t, y) + Bt (t, y)) := by
  let I := Icc a₀ a₁; let J := Icc b₀ b₁
  have hIi : (interior I).Nonempty :=
    ⟨(a₀ + a₁) / 2, by rw [interior_Icc]; constructor <;> linarith⟩
  have hJi : (interior J).Nonempty :=
    ⟨(b₀ + b₁) / 2, by rw [interior_Icc]; constructor <;> linarith⟩
  obtain ⟨K, hK, hbd⟩ := box_abs_bound hA
  let M : ℝ := max 1 (2 * (K + 1))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : K * M⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith [le_max_right (1 : ℝ) (2 * (K + 1))]
  let pr := projBox a₀ a₁ b₀ b₁ ha.le hb.le
  let X := C(BoxCarrier a₀ a₁ b₀ b₁, ℝ)
  let lift : X → ℝ × ℝ → ℝ := fun v y ↦ Real.exp (M * (y.2 - b₀)) * v (pr y)
  let Fq : X → ℝ × ℝ → ℝ := fun v y ↦ A y * lift v y + At y * G y + Bt y
  have hpr_cont : Continuous pr :=
    (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hlift_cont : ∀ v : X, Continuous (lift v) := fun v ↦
    (continuous_exp.comp (by fun_prop)).mul (v.continuous.comp hpr_cont)
  have hFq_cont : ∀ v : X, ContinuousOn (Fq v) (I ×ˢ J) := fun v ↦
    ((hA.mul (hlift_cont v).continuousOn).add (hAt.mul hG)).add hBt
  let Φ : X → X := fun v ↦
    ⟨fun z ↦ Real.exp (-M * (z.2.1 - b₀)) * (α' z.1.1 + ∫ y in b₀..z.2.1, Fq v (z.1.1, y)), by
      have hι : Continuous (fun z : BoxCarrier a₀ a₁ b₀ b₁ ↦ (z.1.1, z.2.1)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      have hint_cont := continuousOn_rectIntegral_fst_partial (convex_Icc a₀ a₁) hIi
        (convex_Icc b₀ b₁) hJi (left_mem_Icc.mpr hb.le) (hFq_cont v)
      have hsum : ContinuousOn (fun p : ℝ × ℝ ↦ α' p.1 + ∫ y in b₀..p.2, Fq v (p.1, y))
          (I ×ˢ J) := (hα'.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).add hint_cont
      exact (Continuous.comp continuous_exp (by fun_prop)).mul
        (hsum.comp_continuous hι fun z ↦ ⟨z.1.2, z.2.2⟩)⟩
  have hΦ_apply : ∀ v z, Φ v z =
      Real.exp (-M * (z.2.1 - b₀)) * (α' z.1.1 + ∫ y in b₀..z.2.1, Fq v (z.1.1, y)) :=
    fun _ _ ↦ rfl
  have hLip : LipschitzWith (1 / 2 : NNReal) Φ := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le (Φ v₁ - Φ v₂) (by positivity)).mpr fun z ↦ ?_
    have hz : (z.1.1, z.2.1) ∈ I ×ˢ J := ⟨z.1.2, z.2.2⟩
    have hsub : Icc b₀ z.2.1 ⊆ J := Icc_subset_Icc_right hz.2.2
    have hF_bd : ∀ y ∈ Icc b₀ z.2.1,
        |Fq v₁ (z.1.1, y) - Fq v₂ (z.1.1, y)| ≤ K * ‖v₁ - v₂‖ * Real.exp (M * (y - b₀)) := by
      intro y hy
      have heq : Fq v₁ (z.1.1, y) - Fq v₂ (z.1.1, y) =
          A (z.1.1, y) * (Real.exp (M * (y - b₀)) * (v₁ (pr (z.1.1, y)) - v₂ (pr (z.1.1, y)))) :=
        by dsimp only [Fq, lift]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hvn : |v₁ (pr (z.1.1, y)) - v₂ (pr (z.1.1, y))| ≤ ‖v₁ - v₂‖ := by
        rw [← ContinuousMap.sub_apply v₁ v₂, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (v₁ - v₂) (pr (z.1.1, y))
      have h1 : |A (z.1.1, y)| ≤ K := hbd (z.1.1, y) ⟨hz.1, hsub hy⟩
      have h2 : Real.exp (M * (y - b₀)) * |v₁ (pr (z.1.1, y)) - v₂ (pr (z.1.1, y))| ≤
          Real.exp (M * (y - b₀)) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_left hvn (Real.exp_pos _).le
      exact (mul_le_mul h1 h2 (by positivity) hK).trans_eq (by ring)
    have hI : ∀ v : X, ContinuousOn (fun y ↦ Fq v (z.1.1, y)) (Icc b₀ z.2.1) := fun v ↦
      (hFq_cont v).comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hz.1, hsub hy⟩
    have hint_bd := box_abs_integral_sub_le hz.2.1 (hI v₁) (hI v₂)
      (Continuous.continuousOn (by fun_prop)) hF_bd
    rw [intervalIntegral.integral_const_mul] at hint_bd
    have h1 := (mul_le_mul_of_nonneg_left (exp_integral_bound_box hM hz.2.1)
      (mul_nonneg hK (norm_nonneg (v₁ - v₂)))).trans_eq (by ring :
      K * ‖v₁ - v₂‖ * (M⁻¹ * Real.exp (M * (z.2.1 - b₀))) =
        (K * M⁻¹) * (‖v₁ - v₂‖ * Real.exp (M * (z.2.1 - b₀))))
    have h2 := (mul_le_mul_of_nonneg_right hKM
      (mul_nonneg (norm_nonneg (v₁ - v₂)) (Real.exp_pos (M * (z.2.1 - b₀))).le)).trans_eq
      (by ring : (1 / 2) * (‖v₁ - v₂‖ * Real.exp (M * (z.2.1 - b₀))) =
        (1 / 2) * ‖v₁ - v₂‖ * Real.exp (M * (z.2.1 - b₀)))
    have hdiff : (Φ v₁ - Φ v₂) z = Real.exp (-M * (z.2.1 - b₀)) *
        ((∫ y in b₀..z.2.1, Fq v₁ (z.1.1, y)) - ∫ y in b₀..z.2.1, Fq v₂ (z.1.1, y)) := by
      rw [ContinuousMap.sub_apply, hΦ_apply, hΦ_apply]; ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hint_bd.trans (h1.trans h2))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp (-M * _)), mul_assoc, ← Real.exp_add]
    norm_num [neg_mul]
  have hContr : ContractingWith (1 / 2 : NNReal) Φ := ⟨by norm_num, hLip⟩
  obtain ⟨v, hv_fp, _⟩ := hContr.exists_fixedPoint (0 : X) (edist_ne_top _ _)
  refine ⟨lift v, (hlift_cont v).continuousOn, fun t ht s hs ↦ ?_⟩
  have hpr1 : (pr (t, s)).1.1 = t := congrArg Subtype.val (Set.projIcc_of_mem ha.le ht)
  have hpr2 : (pr (t, s)).2.1 = s := congrArg Subtype.val (Set.projIcc_of_mem hb.le hs)
  have hv_at : Φ v (pr (t, s)) = v (pr (t, s)) := DFunLike.congr_fun hv_fp (pr (t, s))
  dsimp only [lift]
  rw [← hv_at, hΦ_apply, hpr1, hpr2, ← mul_assoc, ← Real.exp_add]
  simp [neg_mul, Fq, lift]

private lemma volterra_param_hasDerivWithinAt {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁)
    {α α' : ℝ → ℝ} {A At B Bt G : ℝ × ℝ → ℝ}
    (hα' : ContinuousOn α' (Icc a₀ a₁))
    (hα_der : ∀ t ∈ Icc a₀ a₁, HasDerivWithinAt α (α' t) (Icc a₀ a₁) t)
    (hA : ContinuousOn A (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hAt : ContinuousOn At (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hB : ContinuousOn B (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hBt : ContinuousOn Bt (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hG : ContinuousOn G (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hAd : ∀ y ∈ Icc b₀ b₁, ∀ t ∈ Icc a₀ a₁,
      HasDerivWithinAt (fun τ ↦ A (τ, y)) (At (t, y)) (Icc a₀ a₁) t)
    (hBd : ∀ y ∈ Icc b₀ b₁, ∀ t ∈ Icc a₀ a₁,
      HasDerivWithinAt (fun τ ↦ B (τ, y)) (Bt (t, y)) (Icc a₀ a₁) t)
    (hG_eq : ∀ t ∈ Icc a₀ a₁, ∀ s ∈ Icc b₀ b₁,
      G (t, s) = α t + ∫ y in b₀..s, (A (t, y) * G (t, y) + B (t, y))) :
    ∃ q : ℝ × ℝ → ℝ, ContinuousOn q (Icc a₀ a₁ ×ˢ Icc b₀ b₁) ∧
      ∀ x ∈ Icc a₀ a₁ ×ˢ Icc b₀ b₁,
        HasDerivWithinAt (fun t ↦ G (t, x.2)) (q x) (Icc a₀ a₁) x.1 := by
  let I := Icc a₀ a₁; let J := Icc b₀ b₁
  obtain ⟨q, hq_cont, hq_eq⟩ := volterra_param_fixed_point ha hb hα' hA hAt hBt hG
  refine ⟨q, hq_cont, fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ↦ ?_⟩
  obtain ⟨K_A, hKA, hA_bd⟩ := box_abs_bound hA
  obtain ⟨K_G, _, hG_bd⟩ := box_abs_bound hG
  obtain ⟨K_q, _, hq_bd⟩ := box_abs_bound hq_cont
  let M₁ : ℝ := max 1 (2 * (K_A + 1))
  have hC_pos : 0 < 2 * (b₁ - b₀ + 1) * Real.exp (M₁ * (b₁ - b₀)) := by positivity
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let η : ℝ := c / (2 * (b₁ - b₀ + 1) * Real.exp (M₁ * (b₁ - b₀)))
  have hη : 0 < η := div_pos hc hC_pos
  obtain ⟨δ₁, hδ₁, hα_bd⟩ := Metric.mem_nhdsWithin_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hα_der x₁ hx₁)) hη)
  obtain ⟨δ₂, hδ₂, hB_bd⟩ :=
    uniform_slice_diff_bound hBt hBd (div_pos hη (by norm_num : (0 : ℝ) < 3))
  obtain ⟨δ₃, hδ₃, hA_bd_diff⟩ :=
    uniform_slice_diff_bound hAt hAd (div_pos hη (by positivity : 0 < 3 * (K_G + 1)))
  have huc_A := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hA
  obtain ⟨δ₄, hδ₄, hA_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_A (η / (3 * (K_q + 1))) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ (min δ₃ δ₄))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x₁ hδ)]
    with t ht hball
  have htx₁ : |t - x₁| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hball
  let R : ℝ → ℝ := fun s ↦ (G (t, s) - G (x₁, s)) - (t - x₁) * q (x₁, s)
  have hsc : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (I ×ˢ J) → ∀ {z : ℝ}, z ∈ I → ∀ {s : ℝ},
      Icc b₀ s ⊆ J → ContinuousOn (fun y ↦ F (z, y)) (Icc b₀ s) := fun {F} hF {z} hzI {s} hsub ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hzI, hsub hy⟩
  have hR_cont : ContinuousOn R J :=
    ((hsc hG ht (Subset.refl _)).sub (hsc hG hx₁ (Subset.refl _))).sub
      (continuousOn_const.mul (hsc hq_cont hx₁ (Subset.refl _)))
  have hR_bd : ∀ s ∈ J, |R s| ≤ η * |t - x₁| * (b₁ - b₀ + 1) + K_A * ∫ y in b₀..s, |R y| := by
    intro s hs
    have hsubJ : Icc b₀ s ⊆ J := Icc_subset_Icc_right hs.2
    have hf1 : ContinuousOn (fun y ↦ A (t, y) * G (t, y) + B (t, y)) (Icc b₀ s) :=
      ((hsc hA ht hsubJ).mul (hsc hG ht hsubJ)).add (hsc hB ht hsubJ)
    have hf2 : ContinuousOn (fun y ↦ A (x₁, y) * G (x₁, y) + B (x₁, y)) (Icc b₀ s) :=
      ((hsc hA hx₁ hsubJ).mul (hsc hG hx₁ hsubJ)).add (hsc hB hx₁ hsubJ)
    have hf3 : ContinuousOn (fun y ↦
        (t - x₁) * (A (x₁, y) * q (x₁, y) + At (x₁, y) * G (x₁, y) + Bt (x₁, y))) (Icc b₀ s) :=
      continuousOn_const.mul (((hsc hA hx₁ hsubJ).mul (hsc hq_cont hx₁ hsubJ)).add
        ((hsc hAt hx₁ hsubJ).mul (hsc hG hx₁ hsubJ)) |>.add (hsc hBt hx₁ hsubJ))
    let g_err : ℝ → ℝ := fun y ↦
      A (t, y) * R y + (t - x₁) * (A (t, y) - A (x₁, y)) * q (x₁, y) +
      (A (t, y) - A (x₁, y) - (t - x₁) * At (x₁, y)) * G (x₁, y) +
      (B (t, y) - B (x₁, y) - (t - x₁) * Bt (x₁, y))
    have hR_eq : R s = (α t - α x₁ - (t - x₁) * α' x₁) + ∫ y in b₀..s, g_err y := by
      have hsub_int : (∫ y in b₀..s, (A (t, y) * G (t, y) + B (t, y))) -
          (∫ y in b₀..s, (A (x₁, y) * G (x₁, y) + B (x₁, y))) -
          (t - x₁) * (∫ y in b₀..s,
            (A (x₁, y) * q (x₁, y) + At (x₁, y) * G (x₁, y) + Bt (x₁, y))) =
          ∫ y in b₀..s, g_err y := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hf1.intervalIntegrable_of_Icc (μ := volume) hs.1)
            (hf2.intervalIntegrable_of_Icc (μ := volume) hs.1),
          ← intervalIntegral.integral_sub ((hf1.fun_sub hf2).intervalIntegrable_of_Icc
            (μ := volume) hs.1) (hf3.intervalIntegrable_of_Icc (μ := volume) hs.1)]
        exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [g_err, R]; ring
      dsimp only [R]; rw [hG_eq t ht s hs, hG_eq x₁ hx₁ s hs, hq_eq x₁ hx₁ s hs]; linarith
    have hα_piece : |α t - α x₁ - (t - x₁) * α' x₁| ≤ η * |t - x₁| := by
      have hmem := hα_bd ⟨Metric.mem_ball.mpr
        (by simpa [Real.dist_eq] using htx₁.trans_le (min_le_left _ _)), ht⟩
      simpa [Real.norm_eq_abs, smul_eq_mul] using hmem
    have hg_err_bd : ∀ y ∈ Icc b₀ s, |g_err y - (0 : ℝ)| ≤ η * |t - x₁| + K_A * |R y| := by
      intro y hy
      have hyJ : y ∈ J := hsubJ hy
      have hb1 : |A (t, y) * R y| ≤ K_A * |R y| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA_bd _ ⟨ht, hyJ⟩) (abs_nonneg _)
      have hb2 : |(t - x₁) * (A (t, y) - A (x₁, y)) * q (x₁, y)| ≤ (η / 3) * |t - x₁| := by
        have hdist : dist (t, y) (x₁, y) < δ₄ := by
          simpa [Prod.dist_eq, Real.dist_eq] using
            htx₁.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hAu : |A (t, y) - A (x₁, y)| ≤ η / (3 * (K_q + 1)) := by
          simpa [Real.dist_eq] using (hA_unif (t, y) ⟨ht, hyJ⟩ (x₁, y) ⟨hx₁, hyJ⟩ hdist).le
        have hKq1 : (0 : ℝ) < K_q + 1 := by positivity
        rw [abs_mul, abs_mul, mul_assoc]
        calc |t - x₁| * (|A (t, y) - A (x₁, y)| * |q (x₁, y)|)
            ≤ |t - x₁| * (η / (3 * (K_q + 1)) * K_q) := mul_le_mul_of_nonneg_left
              (mul_le_mul hAu (hq_bd _ ⟨hx₁, hyJ⟩) (abs_nonneg _) (by positivity)) (abs_nonneg _)
          _ ≤ |t - x₁| * (η / (3 * (K_q + 1)) * (K_q + 1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (abs_nonneg _)
          _ = (η / 3) * |t - x₁| := by field_simp [hKq1.ne']
      have hb3 : |(A (t, y) - A (x₁, y) - (t - x₁) * At (x₁, y)) * G (x₁, y)| ≤
          (η / 3) * |t - x₁| := by
        have hAd1 := hA_bd_diff x₁ hx₁ t ht
          (htx₁.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          y hyJ
        have hKG1 : (0 : ℝ) < K_G + 1 := by positivity
        rw [abs_mul]
        calc |A (t, y) - A (x₁, y) - (t - x₁) * At (x₁, y)| * |G (x₁, y)|
            ≤ (η / (3 * (K_G + 1)) * |t - x₁|) * K_G :=
              mul_le_mul hAd1 (hG_bd _ ⟨hx₁, hyJ⟩) (abs_nonneg _) (by positivity)
          _ ≤ (η / (3 * (K_G + 1)) * |t - x₁|) * (K_G + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (η / 3) * |t - x₁| := by field_simp [hKG1.ne']
      have hb4 : |B (t, y) - B (x₁, y) - (t - x₁) * Bt (x₁, y)| ≤ (η / 3) * |t - x₁| :=
        hB_bd x₁ hx₁ t ht (htx₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y hyJ
      have htri : |g_err y| ≤ |A (t, y) * R y| +
          |(t - x₁) * (A (t, y) - A (x₁, y)) * q (x₁, y)| +
          |(A (t, y) - A (x₁, y) - (t - x₁) * At (x₁, y)) * G (x₁, y)| +
          |B (t, y) - B (x₁, y) - (t - x₁) * Bt (x₁, y)| := by
        dsimp only [g_err]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      rw [sub_zero]; linarith
    have hKR : ContinuousOn (fun y ↦ K_A * |R y|) (Icc b₀ s) :=
      continuousOn_const.mul (hR_cont.abs.mono hsubJ)
    have hbi := box_abs_integral_sub_le hs.1
      (((hf1.fun_sub hf2).fun_sub hf3).congr fun y _ ↦ by dsimp only [g_err, R]; ring)
      continuousOn_const (continuousOn_const.fun_add hKR) hg_err_bd
    simp only [intervalIntegral.integral_zero, sub_zero] at hbi
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hKR.intervalIntegrable_of_Icc (μ := volume) hs.1),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hbi
    have hsle : (s - b₀) * (η * |t - x₁|) ≤ (b₁ - b₀) * (η * |t - x₁|) :=
      mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)
    have hbi_bd : |∫ y in b₀..s, g_err y| ≤
        (b₁ - b₀) * (η * |t - x₁|) + K_A * ∫ y in b₀..s, |R y| := by linarith
    rw [hR_eq]
    exact (abs_add_le _ _).trans ((add_le_add hα_piece hbi_bd).trans_eq (by ring))
  have hgron := bielecki_gronwall_1d hb (by positivity) hKA hR_cont hR_bd x₂ hx₂
  have hfinal : |R x₂| ≤ c * |t - x₁| := by
    refine hgron.trans_eq ?_; dsimp only [η, M₁]; field_simp [hC_pos.ne']
  simpa [Real.norm_eq_abs, smul_eq_mul, R] using hfinal

end VolterraParametricDerivative

/-! ### `C²` regularity upgrade and global `C²` existence for the linear Goursat problem -/

private lemma contDiffOn_two_Ici_derivWithin {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici x₀)) :
    ContinuousOn (derivWithin (derivWithin g (Ici x₀)) (Ici x₀)) (Ici x₀) ∧
      ∀ t ∈ Ici x₀, HasDerivWithinAt (derivWithin g (Ici x₀))
        (derivWithin (derivWithin g (Ici x₀)) (Ici x₀) t) (Ici x₀) t := by
  have hg1 : ContDiffOn ℝ 1 (derivWithin g (Ici x₀)) (Ici x₀) := by
    have hfd := hg.fderivWithin (uniqueDiffOn_Ici x₀) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    refine (hfd.clm_apply (contDiffOn_const (c := (1 : ℝ)))).congr fun t ht ↦ ?_
    exact ((hg.differentiableOn (by norm_num) t ht).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici x₀ t ht)).symm
  refine ⟨((hg1.continuousOn_fderivWithin (uniqueDiffOn_Ici x₀) le_rfl).clm_apply
    continuousOn_const).congr fun t ht ↦
      ((hg1.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici x₀ t ht)).symm, fun t ht ↦ ?_⟩
  have h := (hg1.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
  rw [h.derivWithin (uniqueDiffOn_Ici x₀ t ht)]; exact h

/-- **Section 5.3 `C²` regularity upgrade**: any `C¹` solution `u` of Eq. (5.10) on
`goursatQuad x₁₀ x₂₀` with `C¹` coefficients `a, b, c`, `C¹` forcing `f`, and `C²` characteristic
data `φ, ψ` (`φ x₂₀ = ψ x₁₀`) belongs to `ContDiffOn ℝ 2 u (goursatQuad x₁₀ x₂₀)`. -/
theorem goursatLinear_c2_regularity {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {u : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (goursatQuad x₁₀ x₂₀))
    (hb : ContDiffOn ℝ 1 b (goursatQuad x₁₀ x₂₀))
    (hc : ContDiffOn ℝ 1 c (goursatQuad x₁₀ x₂₀))
    (hf : ContDiffOn ℝ 1 f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 2 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 2 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hu_c1 : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀))
    (hint : SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u) :
    ContDiffOn ℝ 2 u (goursatQuad x₁₀ x₂₀) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  obtain ⟨hp1_eq, hp2_eq, _⟩ := goursatLinear_pde_of_intEq ha.continuousOn hb.continuousOn
    hc.continuousOn hf.continuousOn (hφ.of_le h12) (hψ.of_le h12) hcompat hu_c1 hint
  let p₁ : ℝ × ℝ → ℝ := goursatDeriv₁ x₁₀ x₂₀ u
  let p₂ : ℝ × ℝ → ℝ := goursatDeriv₂ x₁₀ x₂₀ u
  let W : ℝ × ℝ → ℝ := fun y ↦ f y - a y * p₁ y - b y * p₂ y - c y * u y
  have hp1_cont : ContinuousOn p₁ (goursatQuad x₁₀ x₂₀) := continuousOn_goursatDeriv₁ hu_c1
  have hp2_cont : ContinuousOn p₂ (goursatQuad x₁₀ x₂₀) := continuousOn_goursatDeriv₂ hu_c1
  have hW_cont : ContinuousOn W (goursatQuad x₁₀ x₂₀) :=
    ((hf.continuousOn.sub (ha.continuousOn.mul hp1_cont)).sub
      (hb.continuousOn.mul hp2_cont)).sub (hc.continuousOn.mul hu_c1.continuousOn)
  obtain ⟨hψ''_cont, hψ'_der⟩ := contDiffOn_two_Ici_derivWithin hψ
  obtain ⟨hφ''_cont, hφ'_der⟩ := contDiffOn_two_Ici_derivWithin hφ
  intro x hx
  have hx' := (mem_goursatQuad_iff _ _ _).mp hx
  let R : ℝ := max (x.1 - x₁₀) (x.2 - x₂₀) + 1
  have hR : 0 < R := by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀), hx'.1]
  let I : Set ℝ := Icc x₁₀ (x₁₀ + R); let J : Set ℝ := Icc x₂₀ (x₂₀ + R)
  have hS_rect : I ×ˢ J = goursatQuadRect x₁₀ x₂₀ R := (goursatQuadRect_def x₁₀ x₂₀ R).symm
  have hS_sub : I ×ˢ J ⊆ goursatQuad x₁₀ x₂₀ :=
    hS_rect ▸ goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R
  have hS_nhds : I ×ˢ J ∈ 𝓝[goursatQuad x₁₀ x₂₀] x := hS_rect ▸
    goursatQuadRect_mem_nhdsWithin (by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)])
      (by linarith [le_max_right (x.1 - x₁₀) (x.2 - x₂₀)])
  have hx_S : x ∈ I ×ˢ J := (hS_rect ▸ mem_goursatQuadRect_iff _ _ _ _).mpr ⟨hx'.1,
    by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)], hx'.2,
    by linarith [le_max_right (x.1 - x₁₀) (x.2 - x₂₀)]⟩
  have hIi : (interior I).Nonempty := ⟨x₁₀ + R / 2, by rw [interior_Icc]; constructor <;> linarith⟩
  have hJi : (interior J).Nonempty := ⟨x₂₀ + R / 2, by rw [interior_Icc]; constructor <;> linarith⟩
  have hp1_vert : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun s ↦ p₁ (q.1, s)) (W q) J q.2 := by
    intro q hq
    have hftc := intervalIntegral_hasDerivWithinAt_of_convex (convex_Icc x₂₀ (x₂₀ + R)) hJi
      (left_mem_Icc.mpr (by linarith)) hq.2 ((hW_cont.mono hS_sub).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hq.1, hs⟩)
    exact (((hasDerivWithinAt_const q.2 J (derivWithin ψ (Ici x₁₀) q.1)).fun_add hftc).congr
      (fun s hs ↦ hp1_eq (q.1, s) (hS_sub ⟨hq.1, hs⟩)) (hp1_eq q (hS_sub hq))).congr_deriv (by simp)
  have hp2_horiz : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun t ↦ p₂ (t, q.2)) (W q) I q.1 := by
    intro q hq
    have hftc := intervalIntegral_hasDerivWithinAt_of_convex (convex_Icc x₁₀ (x₁₀ + R)) hIi
      (left_mem_Icc.mpr (by linarith)) hq.1 ((hW_cont.mono hS_sub).comp
        (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hq.2⟩)
    exact (((hasDerivWithinAt_const q.1 I (derivWithin φ (Ici x₂₀) q.2)).fun_add hftc).congr
      (fun t ht ↦ hp2_eq (t, q.2) (hS_sub ⟨ht, hq.2⟩)) (hp2_eq q (hS_sub hq))).congr_deriv (by simp)
  let B₁ : ℝ × ℝ → ℝ := fun z ↦ f z - b z * p₂ z - c z * u z
  let B₁t : ℝ × ℝ → ℝ := fun z ↦
    goursatDeriv₁ x₁₀ x₂₀ f z - (goursatDeriv₁ x₁₀ x₂₀ b z * p₂ z + b z * W z) -
      (goursatDeriv₁ x₁₀ x₂₀ c z * u z + c z * p₁ z)
  have hB1_cont : ContinuousOn B₁ (I ×ˢ J) :=
    ((hf.continuousOn.sub (hb.continuousOn.mul hp2_cont)).sub
      (hc.continuousOn.mul hu_c1.continuousOn)).mono hS_sub
  have hB1t_cont : ContinuousOn B₁t (I ×ˢ J) :=
    (((continuousOn_goursatDeriv₁ hf).sub (((continuousOn_goursatDeriv₁ hb).mul hp2_cont).add
      (hb.continuousOn.mul hW_cont))).sub (((continuousOn_goursatDeriv₁ hc).mul
      hu_c1.continuousOn).add (hc.continuousOn.mul hp1_cont))).mono hS_sub
  have hB1_der : ∀ y ∈ J, ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ B₁ (τ, y)) (B₁t (t, y)) I t :=
    fun y hy t ht ↦
      have hqQ := hS_sub ⟨ht, hy⟩
      (((hasDerivWithinAt_slice_x₁_goursatQuad hf hqQ).mono Icc_subset_Ici_self).sub
        (((hasDerivWithinAt_slice_x₁_goursatQuad hb hqQ).mono Icc_subset_Ici_self).mul
          (hp2_horiz (t, y) ⟨ht, hy⟩))).sub
        (((hasDerivWithinAt_slice_x₁_goursatQuad hc hqQ).mono Icc_subset_Ici_self).mul
          ((hasDerivWithinAt_slice_x₁_goursatQuad hu_c1 hqQ).mono Icc_subset_Ici_self))
  obtain ⟨q₁, hq1_cont, hq1_der⟩ := volterra_param_hasDerivWithinAt
    (by linarith : x₁₀ < x₁₀ + R) (by linarith : x₂₀ < x₂₀ + R) (hψ''_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hψ'_der t (Icc_subset_Ici_self ht)).mono Icc_subset_Ici_self)
    (A := fun z ↦ -a z) (At := fun z ↦ -goursatDeriv₁ x₁₀ x₂₀ a z) (ha.continuousOn.neg.mono hS_sub)
    ((continuousOn_goursatDeriv₁ ha).neg.mono hS_sub) hB1_cont hB1t_cont (hp1_cont.mono hS_sub)
    (fun y hy t ht ↦ by simpa using ((hasDerivWithinAt_slice_x₁_goursatQuad ha (x := (t, y))
      (hS_sub ⟨ht, hy⟩)).fun_neg).mono Icc_subset_Ici_self)
    hB1_der (fun t ht s hs ↦ by
      dsimp only [p₁]; rw [hp1_eq (t, s) (hS_sub ⟨ht, hs⟩)]
      congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [B₁, p₁]; ring)
  have hp1_c1 : ContDiffOn ℝ 1 p₁ (I ×ˢ J) :=
    contDiffOn_one_of_slice_derivWithin_rect (convex_Icc _ _) hIi (convex_Icc _ _) hJi
      hq1_der hp1_vert hq1_cont (hW_cont.mono hS_sub)
  let swap : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.2, z.1)
  have hcs : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (goursatQuad x₁₀ x₂₀) →
      ContinuousOn (fun z ↦ g (swap z)) (J ×ˢ I) := fun hg ↦
    (hg.mono hS_sub).comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hz ↦ ⟨hz.2, hz.1⟩
  let B₂ : ℝ × ℝ → ℝ := fun z ↦ f (swap z) - a (swap z) * p₁ (swap z) - c (swap z) * u (swap z)
  let B₂t : ℝ × ℝ → ℝ := fun z ↦ goursatDeriv₂ x₁₀ x₂₀ f (swap z) -
    (goursatDeriv₂ x₁₀ x₂₀ a (swap z) * p₁ (swap z) + a (swap z) * W (swap z)) -
    (goursatDeriv₂ x₁₀ x₂₀ c (swap z) * u (swap z) + c (swap z) * p₂ (swap z))
  have hB2_cont : ContinuousOn B₂ (J ×ˢ I) :=
    ((hcs hf.continuousOn).sub ((hcs ha.continuousOn).mul (hcs hp1_cont))).sub
      ((hcs hc.continuousOn).mul (hcs hu_c1.continuousOn))
  have hB2t_cont : ContinuousOn B₂t (J ×ˢ I) :=
    ((hcs (continuousOn_goursatDeriv₂ hf)).sub (((hcs (continuousOn_goursatDeriv₂ ha)).mul
      (hcs hp1_cont)).add ((hcs ha.continuousOn).mul (hcs hW_cont)))).sub
      (((hcs (continuousOn_goursatDeriv₂ hc)).mul (hcs hu_c1.continuousOn)).add
        ((hcs hc.continuousOn).mul (hcs hp2_cont)))
  have hB2_der : ∀ y ∈ I, ∀ s ∈ J, HasDerivWithinAt (fun σ ↦ B₂ (σ, y)) (B₂t (s, y)) J s :=
    fun y hy s hs ↦
      have hqQ := hS_sub ⟨hy, hs⟩
      (((hasDerivWithinAt_slice_x₂_goursatQuad hf hqQ).mono Icc_subset_Ici_self).sub
        (((hasDerivWithinAt_slice_x₂_goursatQuad ha hqQ).mono Icc_subset_Ici_self).mul
          (hp1_vert (y, s) ⟨hy, hs⟩))).sub
        (((hasDerivWithinAt_slice_x₂_goursatQuad hc hqQ).mono Icc_subset_Ici_self).mul
          ((hasDerivWithinAt_slice_x₂_goursatQuad hu_c1 hqQ).mono Icc_subset_Ici_self))
  obtain ⟨q₂s, hq2s_cont, hq2s_der⟩ := volterra_param_hasDerivWithinAt
    (by linarith : x₂₀ < x₂₀ + R) (by linarith : x₁₀ < x₁₀ + R) (hφ''_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hφ'_der s (Icc_subset_Ici_self hs)).mono Icc_subset_Ici_self)
    (A := fun z ↦ -b (swap z)) (At := fun z ↦ -goursatDeriv₂ x₁₀ x₂₀ b (swap z))
    (hcs hb.continuousOn.neg) (hcs (continuousOn_goursatDeriv₂ hb).neg)
    hB2_cont hB2t_cont (hcs hp2_cont)
    (fun y hy s hs ↦ by simpa using ((hasDerivWithinAt_slice_x₂_goursatQuad hb (x := (y, s))
      (hS_sub ⟨hy, hs⟩)).fun_neg).mono Icc_subset_Ici_self)
    hB2_der (fun s hs t ht ↦ by
      dsimp only [swap, p₂]; rw [hp2_eq (t, s) (hS_sub ⟨ht, hs⟩)]
      congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [B₂, swap, p₂]; ring)
  have hp2_c1 : ContDiffOn ℝ 1 p₂ (I ×ˢ J) :=
    contDiffOn_one_of_slice_derivWithin_rect (convex_Icc _ _) hIi (convex_Icc _ _) hJi
      hp2_horiz (fun q hq ↦ hq2s_der (swap q) ⟨hq.2, hq.1⟩) (hW_cont.mono hS_sub)
      (hq2s_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hz ↦ ⟨hz.2, hz.1⟩)
  have hu_fd : ∀ q ∈ I ×ˢ J, HasFDerivWithinAt u
      (p₁ q • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I ×ˢ J) q := fun q hq ↦ by
    have hL : fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) q =
        p₁ q • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [p₁, p₂]
    exact hL ▸ ((hu_c1.differentiableOn one_ne_zero q (hS_sub hq)).hasFDerivWithinAt).mono hS_sub
  exact ((contDiffOn_two_of_fderivWithin_partials (hS_rect ▸ uniqueDiffOn_goursatQuadRect hR)
    hu_fd hp1_c1 hp2_c1) x hx_S).mono_of_mem_nhdsWithin hS_nhds

/-- Any classical solution (`IsGoursatClassicalSol`) of Eq. (5.9) with `C¹` coefficients/forcing
and `C²` characteristic data (`φ x₂₀ = ψ x₁₀`) belongs to `ContDiffOn ℝ 2 u (goursatQuad x₁₀ x₂₀)`.
-/
theorem goursatLinear_c2_regularity_of_classicalSol {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (goursatQuad x₁₀ x₂₀))
    (hb : ContDiffOn ℝ 1 b (goursatQuad x₁₀ x₂₀))
    (hc : ContDiffOn ℝ 1 c (goursatQuad x₁₀ x₂₀))
    (hf : ContDiffOn ℝ 1 f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 2 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 2 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hsol : IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u) :
    ContDiffOn ℝ 2 u (goursatQuad x₁₀ x₂₀) :=
  goursatLinear_c2_regularity ha hb hc hf hφ hψ hcompat
    ((isGoursatClassicalSol_iff a b c f φ ψ x₁₀ x₂₀ u).mp hsol).1
    (goursatLinear_representation ha.continuousOn hb.continuousOn hc.continuousOn hf.continuousOn
      (hψ.continuousOn x₁₀ le_rfl) hcompat hsol)

/-- **Global `C²` existence and uniqueness for the linear Goursat problem (Eqs. (5.9)–(5.10))**:
under `C¹` coefficients/forcing and `C²` Goursat data with `φ x₂₀ = ψ x₁₀`, there exists a unique
classical solution `u ∈ C²(goursatQuad x₁₀ x₂₀)` solving Eq. (5.9), Eq. (5.10), and the
characteristic boundary conditions. -/
theorem goursatLinear_exists_c2_solution {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    (ha : ContDiffOn ℝ 1 a (goursatQuad x₁₀ x₂₀))
    (hb : ContDiffOn ℝ 1 b (goursatQuad x₁₀ x₂₀))
    (hc : ContDiffOn ℝ 1 c (goursatQuad x₁₀ x₂₀))
    (hf : ContDiffOn ℝ 1 f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 2 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 2 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 u (goursatQuad x₁₀ x₂₀) ∧ SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u ∧
      IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u ∧
      (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
        partialX₁X₂ u x + a x * partialX₁ u x + b x * partialX₂ u x + c x * u x = f x) ∧
      (∀ x₂, x₂₀ ≤ x₂ → u (x₁₀, x₂) = φ x₂) ∧ (∀ x₁, x₁₀ ≤ x₁ → u (x₁, x₂₀) = ψ x₁) ∧
      (∀ v, IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ v →
        ∀ x ∈ goursatQuad x₁₀ x₂₀, v x = u x) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  obtain ⟨u, hu_c1, hint, hsol, hpde1, _, hbc1, hbc2⟩ := goursatLinear_exists_c1_solution
    ha.continuousOn hb.continuousOn hc.continuousOn hf.continuousOn (hφ.of_le h12) (hψ.of_le h12)
    hcompat
  have hu_c2 := goursatLinear_c2_regularity ha hb hc hf hφ hψ hcompat hu_c1 hint
  have hpde_eq : ∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      partialX₁X₂ u x + a x * partialX₁ u x + b x * partialX₂ u x + c x * u x = f x := by
    intro x hx
    have huc2_at : ContDiffAt ℝ 2 u x :=
      (hu_c2 x (openGoursatQuad_subset_goursatQuad _ _ hx)).contDiffAt
        (mem_interior_iff_mem_nhds.mp (interior_goursatQuad x₁₀ x₂₀ ▸ hx))
    have hp2_diff : DifferentiableAt ℝ (partialX₂ u) x :=
      (((huc2_at.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).differentiableAt
          one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall (partialX₂_apply u))
    have heq := (hasDerivAt_slice_x₁ hp2_diff).unique (hpde1 x hx)
    rw [partialX₁_apply, ← partialX₁X₂_apply] at heq; linarith
  exact ⟨u, hu_c2, hint, hsol, hpde_eq, hbc1, hbc2, fun v hv x hx ↦
    goursatLinear_unique_pde ha.continuousOn hb.continuousOn hc.continuousOn hf.continuousOn
      (hφ.of_le h12) (hψ.of_le h12) hcompat hv hsol x hx⟩

end Papers.arxiv_2204_09408

end
