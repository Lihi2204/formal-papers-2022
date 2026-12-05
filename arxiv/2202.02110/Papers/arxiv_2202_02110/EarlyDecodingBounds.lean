module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.RandomCodingDT

/-!
# Dependence-Testing Threshold Events and Single-User Expected Error Bounds

This module defines the dependence-testing (DT) threshold events for User 1, User 2 SIC Phase 1,
and User 2 SIC Phase 2 in the superposition composite-shell early-decoding scheme of Appendix C.1
(, `main.tex:553–666`) of Marcel Mross, Pin-Hsun Lin, and Eduard A.
Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`), and proves their single-codebook expected DT error
bounds over the composite-shell and i.i.d. Gaussian random codebooks.

## Main declarations

- `edUser1Threshold`, `edSic1Threshold`, `edSic2Threshold`: threshold predicates for the three
  decoders, together with joint measurability lemmas.
- `ed_user1_c1_bound`, `ed_sic1_c1_bound`, `ed_sic2_c2_bound`: expected DT error probability
  bounds over the random codebooks `compositeShellMeasure` and `iidGaussianCodebook`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix C.1 (lines 553–666): `edUser1Threshold`, `edSic1Threshold`, `edSic2Threshold`,
  `ed_user1_c1_bound`, `ed_sic1_c1_bound`, `ed_sic2_c2_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-- Measurability of `prefixVec hn`. -/
theorem measurable_prefixVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) : Measurable (prefixVec hn) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _))

/-- Measurability of `user1Normalize h₁ P_bar n₂`. -/
theorem measurable_user1Normalize (h₁ P_bar : ℝ) (n₁ n₂ : ℕ) :
    Measurable (user1Normalize h₁ P_bar n₂ (n₁ := n₁)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).div_const _)

/-- Threshold predicate `log₂ γ₁ < ĩ₁(x₁; y₁)` for User 1's DT decoder. -/
@[expose] def edUser1Threshold (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) (γ₁ : ℝ)
    (x₁ y₁ : EuclideanSpace ℝ (Fin n₁)) : Prop :=
  Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
    (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x₁ y₁

/-- Defining formula for `edUser1Threshold`. -/
theorem edUser1Threshold_def (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) (γ₁ : ℝ)
    (x₁ y₁ : EuclideanSpace ℝ (Fin n₁)) :
    edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁ ↔
      Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
        (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x₁ y₁ := Iff.rfl

/-- Threshold predicate `log₂ γ_sic1 < ĩ_sic1(x₁^{n₂}; y₂)` for User 2 SIC Phase 1. -/
@[expose] def edSic1Threshold {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (h₂ P_bar P₁ γ_sic1 : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (y₂ : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  Real.logb 2 γ_sic1 < infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
    (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂

/-- Defining formula for `edSic1Threshold`. -/
theorem edSic1Threshold_def {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (h₂ P_bar P₁ γ_sic1 : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (y₂ : EuclideanSpace ℝ (Fin n₂)) :
    edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂ ↔
      Real.logb 2 γ_sic1 < infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
        (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ := Iff.rfl

/-- Threshold predicate `log₂ γ_sic2 < ĩ_sic2(x₂; y₂)` for User 2 SIC Phase 2. -/
@[expose] def edSic2Threshold (n₂ : ℕ) (h₂ P_bar γ_sic2 : ℝ)
    (x₂ y₂ : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  Real.logb 2 γ_sic2 < infoDensityBase2 (blockAwgnDensity n₂ h₂)
    (blockAwgnRefDensity n₂ h₂ P_bar) x₂ y₂

/-- Defining formula for `edSic2Threshold`. -/
theorem edSic2Threshold_def (n₂ : ℕ) (h₂ P_bar γ_sic2 : ℝ)
    (x₂ y₂ : EuclideanSpace ℝ (Fin n₂)) :
    edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂ ↔
      Real.logb 2 γ_sic2 < infoDensityBase2 (blockAwgnDensity n₂ h₂)
        (blockAwgnRefDensity n₂ h₂ P_bar) x₂ y₂ := Iff.rfl

private lemma measurable_user1EffDensity (h₁ P_bar : ℝ) (n₁ n₂ : ℕ) :
    Measurable (Function.uncurry (user1EffDensity h₁ P_bar n₁ n₂)) := by
  refine Continuous.measurable ?_
  simp_rw [Function.uncurry_def, user1EffDensity_def, awgnDensity_def, gaussianPDFReal_def]
  fun_prop

private lemma measurable_user1EffRefDensity (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) :
    Measurable (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) := by
  suffices Continuous (fun y ↦ user1EffRefDensity h₁ P_bar P₁ n₁ n₂ y) from this.measurable
  simp_rw [user1EffRefDensity_def, awgnRefDensity_def, gaussianPDFReal_def]
  fun_prop

private lemma measurable_sic1Density {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (g₂ : ℝ) :
    Measurable (Function.uncurry fun x₁ y₂ ↦ blockAwgnDensity n₂ g₂ (prefixVec hn x₁) y₂) := by
  refine Continuous.measurable ?_
  simp_rw [Function.uncurry_def, blockAwgnDensity_def, awgnDensity_def, gaussianPDFReal_def,
    prefixVec_apply]
  fun_prop

private lemma measurable_blockAwgnRefDensity (n₂ : ℕ) (g P_ref : ℝ) :
    Measurable (blockAwgnRefDensity n₂ g P_ref) := by
  suffices Continuous (fun y ↦ blockAwgnRefDensity n₂ g P_ref y) from this.measurable
  simp_rw [blockAwgnRefDensity_def, awgnRefDensity_def, gaussianPDFReal_def]
  fun_prop

private lemma measurable_blockAwgnDensity (n₂ : ℕ) (g : ℝ) :
    Measurable (Function.uncurry (blockAwgnDensity n₂ g)) := by
  refine Continuous.measurable ?_
  simp_rw [Function.uncurry_def, blockAwgnDensity_def, awgnDensity_def, gaussianPDFReal_def]
  fun_prop

/-- Joint measurability of `edUser1Threshold`. -/
theorem measurableSet_edUser1Threshold (h₁ P_bar P₁ : ℝ) (n₁ n₂ : ℕ) (γ₁ : ℝ) :
    MeasurableSet
      {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁) |
        edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ z.1 z.2} :=
  measurableSet_lt measurable_const
    ((Real.measurable_log.comp ((measurable_user1EffDensity h₁ P_bar n₁ n₂).div
      ((measurable_user1EffRefDensity h₁ P_bar P₁ n₁ n₂).comp measurable_snd))).div_const
      (Real.log 2))

/-- Joint measurability of `edSic1Threshold`. -/
theorem measurableSet_edSic1Threshold {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (h₂ P_bar P₁ γ_sic1 : ℝ) :
    MeasurableSet
      {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
        edSic1Threshold hn h₂ P_bar P₁ γ_sic1 z.1 z.2} :=
  measurableSet_lt measurable_const
    ((Real.measurable_log.comp ((measurable_sic1Density hn (sic1EffGain h₂ P_bar)).div
      ((measurable_blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁).comp
        measurable_snd))).div_const (Real.log 2))

/-- Joint measurability of `edSic2Threshold`. -/
theorem measurableSet_edSic2Threshold (n₂ : ℕ) (h₂ P_bar γ_sic2 : ℝ) :
    MeasurableSet
      {z : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) |
        edSic2Threshold n₂ h₂ P_bar γ_sic2 z.1 z.2} :=
  measurableSet_lt measurable_const
    ((Real.measurable_log.comp ((measurable_blockAwgnDensity n₂ h₂).div
      ((measurable_blockAwgnRefDensity n₂ h₂ P_bar).comp measurable_snd))).div_const
      (Real.log 2))

/-- Expected DT error bound for User 1 over the i.i.d. composite-shell random codebook `c₁`. -/
theorem ed_user1_c1_bound {n₁ n₂ M₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) [NeZero M₁]
    {h₁ P_bar P₁ γ₁ : ℝ} (hh₁ : 0 < h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 < P₁) (hγ₁ : 0 < γ₁)
    [∀ x y, Decidable (edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x y)] (m₁ : Fin M₁) :
    let g₁ := user1EffGain h₁ P_bar
    let μ₁ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
    let V₁ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
    (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      (user1EffKernel h₁ P_bar n₁ n₂ (c₁ m₁)).real
        {y₁ | dtDecoder (edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁) c₁ y₁ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤
      gaussianQ ((μ₁ - Real.logb 2 γ₁) / Real.sqrt V₁) +
        user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ +
        user1RnConst h₁ P_bar P₁ * (M₁ : ℝ) *
          (user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁)) := by
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₁))
  let P_X1 := compositeShellMeasure n₂ n₁ hn P₁
  have : IsProbabilityMeasure P_X1 := isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have hg₁_pos : 0 < user1EffGain h₁ P_bar := by rw [user1EffGain_def]; positivity
  have hU₁ := measurableSet_edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁
  have hv1_ne : ∀ i : Fin n₁, Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁) ≠ 0 := by
    intro i
    have hg_nn : 0 ≤ user1NormGain h₁ P_bar n₂ i := by
      rw [user1NormGain_def]; split_ifs <;> [exact hg₁_pos.le; exact hh₁.le]
    exact (Real.toNNReal_pos.mpr (by have := mul_nonneg hg_nn hP₁.le; linarith)).ne'
  have hdt1 := dt_single_expectation
    (κ := user1EffKernel h₁ P_bar n₁ n₂) (Q := user1EffRefMeasure h₁ P_bar P₁ n₁ n₂)
    (measurable_user1EffDensity h₁ P_bar n₁ n₂)
    (measurable_user1EffRefDensity h₁ P_bar P₁ n₁ n₂)
    (fun x y ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun y ↦ Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ (hv1_ne i))
    (user1EffKernel_eq_withDensity h₁ P_bar n₁ n₂)
    (user1EffRefMeasure_eq_withDensity hh₁.le hP hP₁.le n₁ n₂)
    hU₁
    (one_pos.le.trans (one_le_user1RnConst hh₁.le hP hP₁.le))
    (fun y ↦ user1_eff_rn_bound hn₂ hn hh₁ hP hP₁.le y)
    m₁
  have hae_x1 : ∀ᵐ x₁ ∂P_X1, x₁ ∈ compositeShellSet n₂ n₁ hn P₁ :=
    ae_iff.mpr (compositeShellMeasure_compl_compositeShellSet n₂ n₁ hn hP₁.le)
  have hout_int : (∫ x₁, (user1EffKernel h₁ P_bar n₁ n₂ x₁).real
        {y₁ | ¬ edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
          ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) - Real.logb 2 γ₁) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
            ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁))) +
        user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ := by
    have hm_out : Measurable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (user1EffKernel h₁ P_bar n₁ n₂ x₁).real
          {y₁ | ¬ edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁}) :=
      ENNReal.measurable_toReal.comp
        ((user1EffKernel h₁ P_bar n₁ n₂).measurable_kernel_prodMk_left hU₁.compl)
    have hint_out : Integrable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (user1EffKernel h₁ P_bar n₁ n₂ x₁).real
          {y₁ | ¬ edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁}) P_X1 :=
      Integrable.of_bound hm_out.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    calc (∫ x₁, (user1EffKernel h₁ P_bar n₁ n₂ x₁).real
            {y₁ | ¬ edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1)
        ≤ ∫ _x₁, (gaussianQ (((n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
            ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) - Real.logb 2 γ₁) /
            Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
              ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁))) +
            user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁) ∂P_X1 := by
          refine integral_mono_ae hint_out (integrable_const _) (hae_x1.mono fun x₁ hx₁ ↦ ?_)
          simpa only [edUser1Threshold, not_lt] using
            (user1_outage_confusion_bounds hn₂ hn hh₁ hP hP₁ hx₁ γ₁ hγ₁).2.1
      _ = _ := by
          have huniv : P_X1.real univ = 1 := by simp [measureReal_def]
          simp [integral_const, huniv]
  have hconf_int :
      (∫ x₁, (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
        {y₁ | edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1) ≤
        user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁) := by
    have hm_conf : Measurable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
          {y₁ | edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁}) :=
      ENNReal.measurable_toReal.comp
        ((Kernel.const _ (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂)).measurable_kernel_prodMk_left hU₁)
    have hint_conf : Integrable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
          {y₁ | edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁}) P_X1 :=
      Integrable.of_bound hm_conf.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    calc (∫ x₁, (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
            {y₁ | edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1)
        ≤ ∫ _x₁, user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁) ∂P_X1 := by
          refine integral_mono_ae hint_conf (integrable_const _) (hae_x1.mono fun x₁ hx₁ ↦ ?_)
          exact (user1_outage_confusion_bounds hn₂ hn hh₁ hP hP₁ hx₁ γ₁ hγ₁).2.2
      _ = _ := by
          have huniv : P_X1.real univ = 1 := by simp [measureReal_def]
          simp [integral_const, huniv]
  have hK_nn : 0 ≤ user1RnConst h₁ P_bar P₁ * (M₁ : ℝ) :=
    mul_nonneg (one_pos.le.trans (one_le_user1RnConst hh₁.le hP hP₁.le)) hM₁_pos.le
  dsimp only
  calc (∫ c₁, (user1EffKernel h₁ P_bar n₁ n₂ (c₁ m₁)).real
          {y₁ | dtDecoder (edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁) c₁ y₁ ≠ m₁}
          ∂(Measure.pi fun _ : Fin M₁ ↦ P_X1))
      ≤ (∫ x₁, (user1EffKernel h₁ P_bar n₁ n₂ x₁).real
            {y₁ | ¬ edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1) +
          user1RnConst h₁ P_bar P₁ * (M₁ : ℝ) *
            (∫ x₁, (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
              {y₁ | edUser1Threshold h₁ P_bar P₁ n₁ n₂ γ₁ x₁ y₁} ∂P_X1) := hdt1
    _ ≤ _ := add_le_add hout_int (mul_le_mul_of_nonneg_left hconf_int hK_nn)

/-- Expected DT error bound for User 2 SIC Phase 1 over User 1's composite-shell codebook `c₁`. -/
theorem ed_sic1_c1_bound {n₁ n₂ M₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) [NeZero M₁]
    {h₂ P_bar P₁ γ_sic1 : ℝ} (hh₂ : 0 < h₂) (hP : 0 ≤ P_bar) (hP₁ : 0 < P₁) (hγ_sic1 : 0 < γ_sic1)
    [∀ x y, Decidable (edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x y)] (m₁ : Fin M₁) :
    let g₂ := sic1EffGain h₂ P_bar
    let κ_s1 : Kernel (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)) :=
      (p2pChannelKernel (awgnSingleKernel g₂) id).comap (prefixVec hn) (measurable_prefixVec hn)
    (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      (κ_s1 (c₁ m₁)).real {y₂ | dtDecoder (edSic1Threshold hn h₂ P_bar P₁ γ_sic1) c₁ y₂ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 γ_sic1) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
        sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ +
        sic1RnConst h₂ P_bar P₁ * (M₁ : ℝ) *
          (sic1ConfusionConst h₂ P_bar P₁ / (γ_sic1 * Real.sqrt n₂)) := by
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₁))
  let P_X1 := compositeShellMeasure n₂ n₁ hn P₁
  have : IsProbabilityMeasure P_X1 := isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  let g₂ := sic1EffGain h₂ P_bar
  have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; rw [sic1EffGain_def]; positivity
  let κ_s1 : Kernel (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)) :=
    (p2pChannelKernel (awgnSingleKernel g₂) id).comap (prefixVec hn) (measurable_prefixVec hn)
  have hUs1 := measurableSet_edSic1Threshold hn h₂ P_bar P₁ γ_sic1
  have hvs1_ne : Real.toNNReal (1 + g₂ * P₁) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by have := mul_nonneg hg₂_pos.le hP₁.le; linarith)).ne'
  have hdt_s1 := dt_single_expectation
    (κ := κ_s1) (Q := blockAwgnRefMeasure n₂ g₂ P₁)
    (measurable_sic1Density hn g₂) (measurable_blockAwgnRefDensity n₂ g₂ P₁)
    (fun x y ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun y ↦ Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ hvs1_ne)
    (fun x₁ ↦ p2pChannelKernel_awgn_eq_withDensity n₂ g₂ (prefixVec hn x₁))
    (blockAwgnRefMeasure_eq_withDensity n₂ hg₂_pos.le hP₁.le)
    hUs1
    (one_pos.le.trans (one_le_sic1RnConst hh₂.le hP hP₁.le))
    (fun y ↦ sic1_eff_rn_bound hn₂ hn hh₂ hP hP₁.le y)
    m₁
  have hae_x1 : ∀ᵐ x₁ ∂P_X1, x₁ ∈ compositeShellSet n₂ n₁ hn P₁ :=
    ae_iff.mpr (compositeShellMeasure_compl_compositeShellSet n₂ n₁ hn hP₁.le)
  have hout_int : (∫ x₁, (κ_s1 x₁).real
        {y₂ | ¬ edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 γ_sic1) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
        sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ := by
    have hm_out : Measurable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (κ_s1 x₁).real {y₂ | ¬ edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂}) :=
      ENNReal.measurable_toReal.comp (κ_s1.measurable_kernel_prodMk_left hUs1.compl)
    have hint_out : Integrable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (κ_s1 x₁).real {y₂ | ¬ edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂}) P_X1 :=
      Integrable.of_bound hm_out.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    calc (∫ x₁, (κ_s1 x₁).real
            {y₂ | ¬ edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1)
        ≤ ∫ _x₁, (gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 γ_sic1) /
            Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
            sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂) ∂P_X1 := by
          refine integral_mono_ae hint_out (integrable_const _) (hae_x1.mono fun x₁ hx₁ ↦ ?_)
          simpa only [edSic1Threshold, κ_s1, Kernel.comap_apply, not_lt] using
            (sic1_outage_confusion_bounds hn₂ hn hh₂ hP hP₁ hx₁ γ_sic1 hγ_sic1).2.1
      _ = _ := by
          have huniv : P_X1.real univ = 1 := by simp [measureReal_def]
          simp [integral_const, huniv]
  have hconf_int :
      (∫ x₁, (blockAwgnRefMeasure n₂ g₂ P₁).real
        {y₂ | edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1) ≤
        sic1ConfusionConst h₂ P_bar P₁ / (γ_sic1 * Real.sqrt n₂) := by
    have hm_conf : Measurable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (blockAwgnRefMeasure n₂ g₂ P₁).real
          {y₂ | edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂}) :=
      ENNReal.measurable_toReal.comp
        ((Kernel.const _ (blockAwgnRefMeasure n₂ g₂ P₁)).measurable_kernel_prodMk_left hUs1)
    have hint_conf : Integrable (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦
        (blockAwgnRefMeasure n₂ g₂ P₁).real
          {y₂ | edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂}) P_X1 :=
      Integrable.of_bound hm_conf.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    calc (∫ x₁, (blockAwgnRefMeasure n₂ g₂ P₁).real
            {y₂ | edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1)
        ≤ ∫ _x₁, sic1ConfusionConst h₂ P_bar P₁ / (γ_sic1 * Real.sqrt n₂) ∂P_X1 := by
          refine integral_mono_ae hint_conf (integrable_const _) (hae_x1.mono fun x₁ hx₁ ↦ ?_)
          exact (sic1_outage_confusion_bounds hn₂ hn hh₂ hP hP₁ hx₁ γ_sic1 hγ_sic1).2.2
      _ = _ := by
          have huniv : P_X1.real univ = 1 := by simp [measureReal_def]
          simp [integral_const, huniv]
  have hK_nn : 0 ≤ sic1RnConst h₂ P_bar P₁ * (M₁ : ℝ) :=
    mul_nonneg (one_pos.le.trans (one_le_sic1RnConst hh₂.le hP hP₁.le)) hM₁_pos.le
  dsimp only
  calc (∫ c₁, (κ_s1 (c₁ m₁)).real
          {y₂ | dtDecoder (edSic1Threshold hn h₂ P_bar P₁ γ_sic1) c₁ y₂ ≠ m₁}
          ∂(Measure.pi fun _ : Fin M₁ ↦ P_X1))
      ≤ (∫ x₁, (κ_s1 x₁).real
            {y₂ | ¬ edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1) +
          sic1RnConst h₂ P_bar P₁ * (M₁ : ℝ) *
            (∫ x₁, (blockAwgnRefMeasure n₂ g₂ P₁).real
              {y₂ | edSic1Threshold hn h₂ P_bar P₁ γ_sic1 x₁ y₂} ∂P_X1) := hdt_s1
    _ ≤ _ := add_le_add hout_int (mul_le_mul_of_nonneg_left hconf_int hK_nn)

/-- Expected DT error bound for User 2 SIC Phase 2 over User 2's i.i.d. Gaussian codebook `c₂`. -/
theorem ed_sic2_c2_bound {n₂ M₂ : ℕ} (hn₂ : 1 ≤ n₂) [NeZero M₂]
    {h₂ P_bar γ_sic2 : ℝ} (hh₂ : 0 < h₂) (hP : 0 < P_bar) (hγ_sic2 : 0 < γ_sic2)
    [∀ x y, Decidable (edSic2Threshold n₂ h₂ P_bar γ_sic2 x y)] (m₂ : Fin M₂) :
    (∫ c₂ : Fin M₂ → EuclideanSpace ℝ (Fin n₂),
      (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
        {y₂ | dtDecoder (edSic2Threshold n₂ h₂ P_bar γ_sic2) c₂ y₂ ≠ m₂}
      ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 γ_sic2) /
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) +
        sic2OutageConst h₂ P_bar / Real.sqrt n₂ +
        (M₂ : ℝ) * (sic2ConfusionConst h₂ P_bar / (γ_sic2 * Real.sqrt n₂)) := by
  have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₂))
  let P_X2 := iidGaussianCodebook n₂ P_bar
  have : IsProbabilityMeasure P_X2 := isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have hUs2 := measurableSet_edSic2Threshold n₂ h₂ P_bar γ_sic2
  have hvs2_ne : Real.toNNReal (1 + h₂ * P_bar) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by have := mul_nonneg hh₂.le hP.le; linarith)).ne'
  have hdt_s2 := dt_single_expectation
    (κ := p2pChannelKernel (awgnSingleKernel h₂) id) (Q := blockAwgnRefMeasure n₂ h₂ P_bar)
    (measurable_blockAwgnDensity n₂ h₂) (measurable_blockAwgnRefDensity n₂ h₂ P_bar)
    (fun x y ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun y ↦ Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ hvs2_ne)
    (p2pChannelKernel_awgn_eq_withDensity n₂ h₂)
    (blockAwgnRefMeasure_eq_withDensity n₂ hh₂.le hP.le)
    hUs2 zero_le_one
    (fun y ↦ by rw [one_mul]; exact (sic2_induced_output_eq_ref n₂ hh₂.le hP.le y).le)
    m₂
  have hsic2_bds := sic2_outage_confusion_bounds hn₂ hh₂ hP γ_sic2 hγ_sic2
  have hout : (∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
      {y₂ | ¬ edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂} ∂P_X2) ≤
      gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 γ_sic2) /
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) +
        sic2OutageConst h₂ P_bar / Real.sqrt n₂ := by
    simpa only [edSic2Threshold, not_lt] using hsic2_bds.2.1
  calc (∫ c₂, (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
          {y₂ | dtDecoder (edSic2Threshold n₂ h₂ P_bar γ_sic2) c₂ y₂ ≠ m₂}
          ∂(Measure.pi fun _ : Fin M₂ ↦ P_X2))
      ≤ (∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
            {y₂ | ¬ edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂} ∂P_X2) +
          1 * (M₂ : ℝ) *
            (∫ x₂, (blockAwgnRefMeasure n₂ h₂ P_bar).real
              {y₂ | edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂} ∂P_X2) := hdt_s2
    _ = (∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
            {y₂ | ¬ edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂} ∂P_X2) +
          (M₂ : ℝ) *
            (∫ x₂, (blockAwgnRefMeasure n₂ h₂ P_bar).real
              {y₂ | edSic2Threshold n₂ h₂ P_bar γ_sic2 x₂ y₂} ∂P_X2) := by rw [one_mul]
    _ ≤ _ := add_le_add hout (mul_le_mul_of_nonneg_left hsic2_bds.2.2 hM₂_pos.le)

end Papers.arxiv_2202_02110
