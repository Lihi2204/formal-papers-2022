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

public import Papers.arxiv_2202_02110.EarlyDecodingBounds

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Blocklength Dependence-Testing Achievability for Early Decoding

This module formalizes the joint random-coding and successive-interference-cancellation (SIC)
finite-blocklength dependence-testing (DT) error analysis for superposition composite-shell coding
over the two-user HB-GBC under the individual power constraint `ipcSet n₁ n₂ hn P₁ P₂`, following
Appendix C.1 (, `main.tex:535–666`) of Marcel Mross, Pin-Hsun Lin,
and Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with
Heterogeneous Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- `earlyDecoding_fe_dt_bound`: general threshold finite-blocklength bound establishing existence
  of a deterministic `HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂)` whose `sysErrProb` is bounded by
  the User 1 DT outage/confusion sum, User 2 SIC Phase 1 DT outage/confusion sum, User 2
  SIC Phase 2 DT outage/confusion sum, and User 2 Chebyshev power-violation probability.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix C.1 (lines 535–666): `earlyDecoding_fe_dt_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

private lemma measurable_patchFun {α : Type*} [MeasurableSpace α] {M : ℕ}
    {F : Set α} [∀ x, Decidable (x ∈ F)] (hF : MeasurableSet F) (x₀ : α) (m : Fin M) :
    Measurable (fun c : Fin M → α ↦ if c m ∈ F then c m else x₀) :=
  Measurable.ite (hF.preimage (measurable_pi_apply (X := fun _ : Fin M ↦ α) m))
    (measurable_pi_apply m) measurable_const

private lemma dt_integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dt_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (dt_integrable_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma dt_integral_add4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂μ) =
      (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) + (∫ ω, f₄ ω ∂μ) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma ed_pointwise_sysErr_le {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    [NeZero M₁] [NeZero M₂] {h₁ h₂ P₁ P₂ P_bar : ℝ}
    {x₁₀ : EuclideanSpace ℝ (Fin n₁)} (hx₁₀ : x₁₀ ∈ compositeShellSet n₂ n₁ hn P₁)
    (hP₂ : 0 ≤ P₂)
    (U₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → Prop)
    [∀ x y, Decidable (U₁ x y)]
    (U_s1 : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s1 x y)]
    (hUs1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
      U_s1 z.1 z.2})
    (U_s2 : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s2 x y)]
    (hUs2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) |
      U_s2 z.1 z.2})
    [∀ x, Decidable (x ∈ compositeShellSet n₂ n₁ hn P₁)]
    [∀ x, Decidable (x ∈ spcSet n₂ P₂)]
    (c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁))
    (c₂ : Fin M₂ → EuclideanSpace ℝ (Fin n₂)) :
    let F₁ := compositeShellSet n₂ n₁ hn P₁
    let F₂ := spcSet n₂ P₂
    let patch₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁) :=
      fun m₁ ↦ if c₁ m₁ ∈ F₁ then c₁ m₁ else x₁₀
    let patch₂ : Fin M₂ → EuclideanSpace ℝ (Fin n₂) :=
      fun m₂ ↦ if c₂ m₂ ∈ F₂ then c₂ m₂ else 0
    let dec₁ : EuclideanSpace ℝ (Fin n₁) → Fin M₁ :=
      fun y₁ ↦ dtDecoder U₁ c₁ (user1Normalize h₁ P_bar n₂ y₁)
    let dec_sic1 : EuclideanSpace ℝ (Fin n₂) → Fin M₁ :=
      fun y₂ ↦ dtDecoder U_s1 c₁ (sic1Normalize h₂ P_bar y₂)
    let dec₂ : EuclideanSpace ℝ (Fin n₂) → Fin M₂ :=
      fun y₂ ↦ dtDecoder U_s2 c₂ (WithLp.toLp 2 fun j : Fin n₂ ↦
        y₂ j - Real.sqrt h₂ * patch₁ (dec_sic1 y₂) (Fin.castLE hn j))
    ∀ (hdec₁_m : Measurable dec₁) (hdec₂_m : Measurable dec₂),
      let code : HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂) :=
        { enc := fun m₁ m₂ ↦ patch₁ m₁ + zeroPadRight hn (patch₂ m₂)
          enc_mem := fun m₁ m₂ ↦ add_mem_ipcSet hn
            (compositeShellSet_subset_spcSet hn P₁
              (by dsimp [patch₁]; split_ifs <;> assumption))
            (by
              dsimp [patch₂]
              split_ifs with h
              · exact h
              · exact zero_mem_spcSet hP₂)
          dec₁ := dec₁
          dec₁_measurable := hdec₁_m
          dec₂ := dec₂
          dec₂_measurable := hdec₂_m }
      sysErrProb (hbgbcSingleKernel h₁ h₂) hn code ≤
        (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          (F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (c₂ m₂) +
            (p2pChannelKernel (awgnSingleKernel h₁) id
              (patch₁ m₁ + zeroPadRight hn (c₂ m₂))).real {y₁ | dec₁ y₁ ≠ m₁} +
            (p2pChannelKernel (awgnSingleKernel h₂) id
              (prefixVec hn (patch₁ m₁) + c₂ m₂)).real {y₂ | dec_sic1 y₂ ≠ m₁} +
            (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
              {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂})) /
          ((M₁ : ℝ) * (M₂ : ℝ)) := by
  intro F₁ F₂ patch₁ patch₂ dec₁ dec_sic1 dec₂ hdec₁_m hdec₂_m code
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₂))
  have hdecs1_m : Measurable dec_sic1 :=
    ((measurable_dtDecoder_uncurry (M := M₁) U_s1 hUs1).comp
      (measurable_const.prodMk measurable_id)).comp (measurable_sic1Normalize h₂ P_bar n₂)
  have hdt_s2_m : Measurable (fun z₂ ↦ dtDecoder U_s2 c₂ z₂) :=
    (measurable_dtDecoder_uncurry (M := M₂) U_s2 hUs2).comp
      (measurable_const.prodMk measurable_id)
  rw [sysErrProb_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m₁ _ ↦
    Finset.sum_le_sum fun m₂ _ ↦ ?_) (mul_nonneg hM₁_pos.le hM₂_pos.le)
  by_cases hcm₂ : c₂ m₂ ∈ F₂
  · have hind : F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (c₂ m₂) = 0 :=
      Set.indicator_of_notMem (by simpa using hcm₂) _
    have hp2 : patch₂ m₂ = c₂ m₂ := by simp [patch₂, hcm₂]
    have henc_eq : code.enc m₁ m₂ = patch₁ m₁ + zeroPadRight hn (c₂ m₂) := by
      simp [code, hp2]
    change ((hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
        (code.enc m₁ m₂)).real {y | dec₁ y.1 ≠ m₁ ∨ dec₂ y.2 ≠ m₂}) ≤ _
    rw [hind, zero_add, henc_eq]
    let shift : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) := fun y₂ ↦
      WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j - Real.sqrt h₂ * patch₁ m₁ (Fin.castLE hn j)
    have hshift_m : Measurable shift :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).sub_const _)
    have hsub : {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
          dec₁ y.1 ≠ m₁ ∨ dec₂ y.2 ≠ m₂} ⊆
        (Prod.fst ⁻¹' {y₁ | dec₁ y₁ ≠ m₁}) ∪
          ((Prod.snd ⁻¹' {y₂ | dec_sic1 y₂ ≠ m₁}) ∪
            (Prod.snd ⁻¹' (shift ⁻¹' {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂}))) := by
      rintro ⟨y₁, y₂⟩ (h1 | h2)
      · exact Or.inl h1
      · right
        by_cases hs1 : dec_sic1 y₂ = m₁
        · right
          change dtDecoder U_s2 c₂ (shift y₂) ≠ m₂
          have heq_y : shift y₂ = WithLp.toLp 2 fun j : Fin n₂ ↦
              y₂ j - Real.sqrt h₂ * patch₁ (dec_sic1 y₂) (Fin.castLE hn j) := by rw [hs1]
          rwa [heq_y]
        · exact Or.inl hs1
    let κ := hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
      (patch₁ m₁ + zeroPadRight hn (c₂ m₂))
    have hfst_eq : κ.real (Prod.fst ⁻¹' {y₁ | dec₁ y₁ ≠ m₁}) =
        (p2pChannelKernel (awgnSingleKernel h₁) id
          (patch₁ m₁ + zeroPadRight hn (c₂ m₂))).real {y₁ | dec₁ y₁ ≠ m₁} := by
      have hS₁ : MeasurableSet {y₁ | dec₁ y₁ ≠ m₁} :=
        (MeasurableSet.singleton m₁).compl.preimage hdec₁_m
      rw [measureReal_def, ← Measure.map_apply measurable_fst hS₁,
        hbChannelKernel_hbgbc_map_fst, ← measureReal_def]
    have hs1_eq : κ.real (Prod.snd ⁻¹' {y₂ | dec_sic1 y₂ ≠ m₁}) =
        (p2pChannelKernel (awgnSingleKernel h₂) id
          (prefixVec hn (patch₁ m₁) + c₂ m₂)).real {y₂ | dec_sic1 y₂ ≠ m₁} := by
      have hSs1 : MeasurableSet {y₂ | dec_sic1 y₂ ≠ m₁} :=
        (MeasurableSet.singleton m₁).compl.preimage hdecs1_m
      rw [measureReal_def, ← Measure.map_apply measurable_snd hSs1,
        hbChannelKernel_hbgbc_map_snd_add, ← measureReal_def]
    have hs2_eq : κ.real (Prod.snd ⁻¹' (shift ⁻¹'
          {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂})) =
        (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
          {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂} := by
      have hSs2 : MeasurableSet {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂} :=
        (MeasurableSet.singleton m₂).compl.preimage hdt_s2_m
      rw [measureReal_def, ← Measure.map_apply measurable_snd (hSs2.preimage hshift_m),
        hbChannelKernel_hbgbc_map_snd_add, ← Measure.map_apply hshift_m hSs2]
      have hshift_eq : shift = fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
          WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j - Real.sqrt h₂ * (prefixVec hn (patch₁ m₁)) j := rfl
      rw [hshift_eq, p2pChannelKernel_awgn_map_sub, ← measureReal_def]
    calc κ.real {y | dec₁ y.1 ≠ m₁ ∨ dec₂ y.2 ≠ m₂}
        ≤ κ.real ((Prod.fst ⁻¹' {y₁ | dec₁ y₁ ≠ m₁}) ∪
            ((Prod.snd ⁻¹' {y₂ | dec_sic1 y₂ ≠ m₁}) ∪
              (Prod.snd ⁻¹' (shift ⁻¹' {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂})))) :=
          measureReal_mono hsub
      _ ≤ κ.real (Prod.fst ⁻¹' {y₁ | dec₁ y₁ ≠ m₁}) +
            κ.real ((Prod.snd ⁻¹' {y₂ | dec_sic1 y₂ ≠ m₁}) ∪
              (Prod.snd ⁻¹' (shift ⁻¹' {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂}))) :=
          measureReal_union_le _ _
      _ ≤ κ.real (Prod.fst ⁻¹' {y₁ | dec₁ y₁ ≠ m₁}) +
            (κ.real (Prod.snd ⁻¹' {y₂ | dec_sic1 y₂ ≠ m₁}) +
              κ.real (Prod.snd ⁻¹' (shift ⁻¹' {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂}))) := by
          gcongr; exact measureReal_union_le _ _
      _ = _ := by rw [hfst_eq, hs1_eq, hs2_eq]; ring
  · change ((hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
        (code.enc m₁ m₂)).real {y | dec₁ y.1 ≠ m₁ ∨ dec₂ y.2 ≠ m₂}) ≤ _
    have hind : F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (c₂ m₂) = 1 :=
      Set.indicator_of_mem (by simpa using hcm₂) _
    have h1 : (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
        (code.enc m₁ m₂)).real {y | dec₁ y.1 ≠ m₁ ∨ dec₂ y.2 ≠ m₂} ≤ 1 := measureReal_le_one
    have hnn1 : 0 ≤ (p2pChannelKernel (awgnSingleKernel h₁) id
        (patch₁ m₁ + zeroPadRight hn (c₂ m₂))).real {y₁ | dec₁ y₁ ≠ m₁} := measureReal_nonneg
    have hnn2 : 0 ≤ (p2pChannelKernel (awgnSingleKernel h₂) id
        (prefixVec hn (patch₁ m₁) + c₂ m₂)).real {y₂ | dec_sic1 y₂ ≠ m₁} := measureReal_nonneg
    have hnn3 : 0 ≤ (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
        {z₂ | dtDecoder U_s2 c₂ z₂ ≠ m₂} := measureReal_nonneg
    rw [hind]
    linarith

private lemma ed_pigeonhole_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
    {B : ℝ} (havg : (∫ ω, f ω ∂μ) ≤ B) :
    ∃ ω, f ω ≤ B := by
  by_contra hnot
  push Not at hnot
  have hdiff_pos : 0 < ∫ ω, (f ω - B) ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hnot ω).le)
      (hf.sub (integrable_const B))]
    have hsupp : Function.support (fun ω ↦ f ω - B) = Set.univ := by
      ext ω; simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_univ, iff_true]
      linarith [hnot ω]
    rw [hsupp, measure_univ]; exact zero_lt_one
  rw [integral_sub hf (integrable_const B), integral_const] at hdiff_pos
  have huniv : μ.real univ = 1 := by simp [measureReal_def]
  rw [huniv, one_smul] at hdiff_pos
  linarith

private lemma ed_ae_mem_compositeShellSet {n₁ n₂ M₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    {P₁ : ℝ} (hP₁ : 0 ≤ P₁) (m₁ : Fin M₁) :
    ∀ᵐ c₁ ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁),
      c₁ m₁ ∈ compositeShellSet n₂ n₁ hn P₁ := by
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have hF₁ : MeasurableSet (compositeShellSet n₂ n₁ hn P₁) :=
    measurableSet_compositeShellSet n₂ n₁ hn P₁
  have hmp := measurePreserving_eval
    (fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁) m₁
  rw [ae_iff, show {a : Fin M₁ → EuclideanSpace ℝ (Fin n₁) |
      a m₁ ∉ compositeShellSet n₂ n₁ hn P₁} =
      Function.eval m₁ ⁻¹' (compositeShellSet n₂ n₁ hn P₁)ᶜ from rfl,
    ← Measure.map_apply hmp.measurable hF₁.compl, hmp.map_eq]
  exact compositeShellMeasure_compl_compositeShellSet n₂ n₁ hn hP₁

private lemma ed_viol_bound {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    {P₁ P₂ δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ P₂) (m₂ : Fin M₂) :
    let P_bar : ℝ := P₂ - δ
    let F₂ : Set (EuclideanSpace ℝ (Fin n₂)) := spcSet n₂ P₂
    let μ_code := (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
    Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂))
      μ_code ∧
      (∫ p, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) ∂μ_code) ≤
        2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) := by
  intro P_bar F₂ μ_code
  have hP_bar_nn : 0 ≤ P_bar := sub_nonneg.mpr hδ₂
  have hF₂ : MeasurableSet F₂ := measurableSet_spcSet n₂ P₂
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have : IsProbabilityMeasure (iidGaussianCodebook n₂ P_bar) :=
    isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have hint : Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂))
      μ_code :=
    Integrable.of_bound
      (((measurable_const.indicator hF₂.compl).comp
        ((measurable_pi_apply (X := fun _ : Fin M₂ ↦ EuclideanSpace ℝ (Fin n₂)) m₂).comp
          measurable_snd)).aestronglyMeasurable)
      1 (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        by_cases h : p.2 m₂ ∈ F₂ᶜ <;> simp [h])
  refine ⟨hint, ?_⟩
  have hprod_eq : (∫ p, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) ∂μ_code) =
      ∫ c₂, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (c₂ m₂)
        ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) := by
    rw [show μ_code = (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) from rfl,
      integral_prod_symm _ hint]
    simp [integral_const]
  have hmp := measurePreserving_eval (fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) m₂
  rw [hprod_eq]
  calc ∫ c₂, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (c₂ m₂)
          ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
      = ∫ x₂, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) x₂
          ∂((Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar).map
            (Function.eval m₂)) :=
        (integral_map hmp.measurable.aemeasurable
          (measurable_const.indicator hF₂.compl).aestronglyMeasurable).symm
    _ = (iidGaussianCodebook n₂ P_bar).real F₂ᶜ := by
        rw [hmp.map_eq, integral_indicator hF₂.compl, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
    _ ≤ 2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) :=
        iidGaussianCodebook_real_compl_spcSet hn₂ hP_bar_nn hδ₀

private lemma ed_err1_bound {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    [NeZero M₁] {h₁ P₁ P_bar B₁ : ℝ} (hh₁ : 0 ≤ h₁) (hP₁ : 0 ≤ P₁)
    (hP_bar_nn : 0 ≤ P_bar) (x₁₀ : EuclideanSpace ℝ (Fin n₁))
    (U₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → Prop)
    [∀ x y, Decidable (U₁ x y)]
    (hU₁ : MeasurableSet {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁) | U₁ z.1 z.2})
    [∀ x, Decidable (x ∈ compositeShellSet n₂ n₁ hn P₁)]
    (hB₁ : ∀ m₁ : Fin M₁, (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      (user1EffKernel h₁ P_bar n₁ n₂ (c₁ m₁)).real {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤ B₁)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    let F₁ := compositeShellSet n₂ n₁ hn P₁
    let patch₁ : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → Fin M₁ → EuclideanSpace ℝ (Fin n₁) :=
      fun c₁ k ↦ if c₁ k ∈ F₁ then c₁ k else x₁₀
    let err1Term : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → EuclideanSpace ℝ (Fin n₂) → ℝ :=
      fun c₁ x₂ ↦ (p2pChannelKernel (awgnSingleKernel h₁) id
        (patch₁ c₁ m₁ + zeroPadRight hn x₂)).real
        {y₁ | dtDecoder U₁ c₁ (user1Normalize h₁ P_bar n₂ y₁) ≠ m₁}
    let μ_code := (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
    Integrable (fun p ↦ err1Term p.1 (p.2 m₂)) μ_code ∧
      (∫ p, err1Term p.1 (p.2 m₂) ∂μ_code) ≤ B₁ := by
  classical
  intro F₁ patch₁ err1Term μ_code
  have hF₁ : MeasurableSet F₁ := measurableSet_compositeShellSet n₂ n₁ hn P₁
  have hdt1_m := measurable_dtDecoder_uncurry (M := M₁) U₁ hU₁
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have : IsProbabilityMeasure (iidGaussianCodebook n₂ P_bar) :=
    isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have herr1_m : Measurable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
      (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ err1Term p.1 (p.2 m₂)) := by
    have hin_m : Measurable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂)) :=
      ((measurable_patchFun hF₁ x₁₀ m₁).comp measurable_fst).add
        ((measurable_zeroPadRight hn).comp
          ((measurable_pi_apply (X := fun _ : Fin M₂ ↦ EuclideanSpace ℝ (Fin n₂)) m₂).comp
            measurable_snd))
    have hE_m : MeasurableSet
        {w : ((Fin M₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin M₂ → EuclideanSpace ℝ (Fin n₂))) ×
            EuclideanSpace ℝ (Fin n₁) |
          dtDecoder U₁ w.1.1 (user1Normalize h₁ P_bar n₂ w.2) ≠ m₁} :=
      (MeasurableSet.singleton m₁).compl.preimage
        (hdt1_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_user1Normalize h₁ P_bar n₁ n₂).comp measurable_snd)))
    exact ENNReal.measurable_toReal.comp
      (((p2pChannelKernel (awgnSingleKernel h₁) id).comap _ hin_m).measurable_kernel_prodMk_left
        hE_m)
  have hint : Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ err1Term p.1 (p.2 m₂)) μ_code :=
    Integrable.of_bound herr1_m.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨hint, ?_⟩
  rw [show μ_code = (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
    (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) from rfl, integral_prod _ hint]
  have hinner_eq : ∀ c₁, (∫ c₂, err1Term c₁ (c₂ m₂)
        ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)) =
      (user1EffKernel h₁ P_bar n₁ n₂ (patch₁ c₁ m₁)).real {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁} := by
    intro c₁
    have hmp := measurePreserving_eval (fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) m₂
    have hE₁ : MeasurableSet {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁} :=
      (MeasurableSet.singleton m₁).compl.preimage
        (hdt1_m.comp (measurable_const.prodMk measurable_id))
    have hm_x2 : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ err1Term c₁ x₂) :=
      ENNReal.measurable_toReal.comp
        (((p2pChannelKernel (awgnSingleKernel h₁) id).comap _
          (measurable_const.add (measurable_zeroPadRight hn))).measurable_kernel_prodMk_left
          ((hE₁.preimage (measurable_user1Normalize h₁ P_bar n₁ n₂)).preimage measurable_snd))
    calc ∫ c₂, err1Term c₁ (c₂ m₂)
            ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
        = ∫ x₂, err1Term c₁ x₂
            ∂((Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar).map
              (Function.eval m₂)) :=
          (integral_map hmp.measurable.aemeasurable hm_x2.aestronglyMeasurable).symm
      _ = ∫ x₂, err1Term c₁ x₂ ∂(iidGaussianCodebook n₂ P_bar) := by rw [hmp.map_eq]
      _ = (user1EffKernel h₁ P_bar n₁ n₂ (patch₁ c₁ m₁)).real
            {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁} :=
          integral_user1_interference_prob hn hh₁ hP_bar_nn (patch₁ c₁ m₁) hE₁
  simp_rw [hinner_eq]
  rw [show (∫ c₁, (user1EffKernel h₁ P_bar n₁ n₂ (patch₁ c₁ m₁)).real
        {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁}
        ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) =
      ∫ c₁, (user1EffKernel h₁ P_bar n₁ n₂ (c₁ m₁)).real
        {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁}
        ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁) from
    integral_congr_ae ((ed_ae_mem_compositeShellSet hn₂ hn hP₁ m₁).mono fun c₁ hc₁ ↦ by
      dsimp only [patch₁, F₁]
      split_ifs
      rfl)]
  exact hB₁ m₁

private lemma ed_errs1_bound {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    [NeZero M₁] {h₂ P₁ P_bar B_s1 : ℝ} (hh₂ : 0 ≤ h₂) (hP₁ : 0 ≤ P₁)
    (hP_bar_nn : 0 ≤ P_bar) (x₁₀ : EuclideanSpace ℝ (Fin n₁))
    (U_s1 : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s1 x y)]
    (hUs1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
      U_s1 z.1 z.2})
    [∀ x, Decidable (x ∈ compositeShellSet n₂ n₁ hn P₁)]
    (hBs1 : ∀ m₁ : Fin M₁, (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      ((p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id).comap
        (prefixVec hn) (measurable_prefixVec hn) (c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤ B_s1)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    let F₁ := compositeShellSet n₂ n₁ hn P₁
    let patch₁ : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → Fin M₁ → EuclideanSpace ℝ (Fin n₁) :=
      fun c₁ k ↦ if c₁ k ∈ F₁ then c₁ k else x₁₀
    let errs1Term : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → EuclideanSpace ℝ (Fin n₂) → ℝ :=
      fun c₁ x₂ ↦ (p2pChannelKernel (awgnSingleKernel h₂) id
        (prefixVec hn (patch₁ c₁ m₁) + x₂)).real
        {y₂ | dtDecoder U_s1 c₁ (sic1Normalize h₂ P_bar y₂) ≠ m₁}
    let μ_code := (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
    Integrable (fun p ↦ errs1Term p.1 (p.2 m₂)) μ_code ∧
      (∫ p, errs1Term p.1 (p.2 m₂) ∂μ_code) ≤ B_s1 := by
  classical
  intro F₁ patch₁ errs1Term μ_code
  have hF₁ : MeasurableSet F₁ := measurableSet_compositeShellSet n₂ n₁ hn P₁
  have hdts1_m := measurable_dtDecoder_uncurry (M := M₁) U_s1 hUs1
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have : IsProbabilityMeasure (iidGaussianCodebook n₂ P_bar) :=
    isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have herrs1_m : Measurable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
      (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ errs1Term p.1 (p.2 m₂)) := by
    have hin_m : Measurable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ prefixVec hn (patch₁ p.1 m₁) + p.2 m₂) :=
      ((measurable_prefixVec hn).comp
        ((measurable_patchFun hF₁ x₁₀ m₁).comp measurable_fst)).add
        ((measurable_pi_apply (X := fun _ : Fin M₂ ↦ EuclideanSpace ℝ (Fin n₂)) m₂).comp
          measurable_snd)
    have hE_m : MeasurableSet
        {w : ((Fin M₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin M₂ → EuclideanSpace ℝ (Fin n₂))) ×
            EuclideanSpace ℝ (Fin n₂) |
          dtDecoder U_s1 w.1.1 (sic1Normalize h₂ P_bar w.2) ≠ m₁} :=
      (MeasurableSet.singleton m₁).compl.preimage
        (hdts1_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_sic1Normalize h₂ P_bar n₂).comp measurable_snd)))
    exact ENNReal.measurable_toReal.comp
      (((p2pChannelKernel (awgnSingleKernel h₂) id).comap _ hin_m).measurable_kernel_prodMk_left
        hE_m)
  have hint : Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ errs1Term p.1 (p.2 m₂)) μ_code :=
    Integrable.of_bound herrs1_m.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨hint, ?_⟩
  rw [show μ_code = (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
    (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) from rfl, integral_prod _ hint]
  let κ_s1 := (p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id).comap
    (prefixVec hn) (measurable_prefixVec hn)
  have hinner_eq : ∀ c₁, (∫ c₂, errs1Term c₁ (c₂ m₂)
        ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)) =
      (κ_s1 (patch₁ c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁} := fun c₁ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) m₂
    have hEs1 : MeasurableSet {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁} :=
      (MeasurableSet.singleton m₁).compl.preimage
        (hdts1_m.comp (measurable_const.prodMk measurable_id))
    have hm_x2 : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ errs1Term c₁ x₂) :=
      ENNReal.measurable_toReal.comp
        (((p2pChannelKernel (awgnSingleKernel h₂) id).comap _
          (measurable_const.add measurable_id)).measurable_kernel_prodMk_left
          ((hEs1.preimage (measurable_sic1Normalize h₂ P_bar n₂)).preimage measurable_snd))
    calc ∫ c₂, errs1Term c₁ (c₂ m₂)
            ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
        = ∫ x₂, errs1Term c₁ x₂
            ∂((Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar).map
              (Function.eval m₂)) :=
          (integral_map hmp.measurable.aemeasurable hm_x2.aestronglyMeasurable).symm
      _ = ∫ x₂, errs1Term c₁ x₂ ∂(iidGaussianCodebook n₂ P_bar) := by rw [hmp.map_eq]
      _ = (κ_s1 (patch₁ c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁} :=
          integral_sic1_interference_prob hn hh₂ hP_bar_nn (patch₁ c₁ m₁) hEs1
  simp_rw [hinner_eq]
  rw [show (∫ c₁, (κ_s1 (patch₁ c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁}
        ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) =
      ∫ c₁, (κ_s1 (c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁}
        ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁) from
    integral_congr_ae ((ed_ae_mem_compositeShellSet hn₂ hn hP₁ m₁).mono fun c₁ hc₁ ↦ by
      dsimp only [patch₁, F₁]
      split_ifs
      rfl)]
  exact hBs1 m₁

private lemma ed_errs2_bound {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    [NeZero M₂] {h₂ P₁ P_bar B_s2 : ℝ}
    (U_s2 : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s2 x y)]
    (hUs2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) |
      U_s2 z.1 z.2})
    (hBs2 : ∀ m₂ : Fin M₂, (∫ c₂ : Fin M₂ → EuclideanSpace ℝ (Fin n₂),
      (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
        {y₂ | dtDecoder U_s2 c₂ y₂ ≠ m₂}
      ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)) ≤ B_s2)
    (m₂ : Fin M₂) :
    let errs2Term : (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) → ℝ :=
      fun c₂ ↦ (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
        {y₂ | dtDecoder U_s2 c₂ y₂ ≠ m₂}
    let μ_code := (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar)
    Integrable (fun p ↦ errs2Term p.2) μ_code ∧ (∫ p, errs2Term p.2 ∂μ_code) ≤ B_s2 := by
  classical
  intro errs2Term μ_code
  have hdts2_m := measurable_dtDecoder_uncurry (M := M₂) U_s2 hUs2
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have : IsProbabilityMeasure (iidGaussianCodebook n₂ P_bar) :=
    isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have herrs2_m : Measurable errs2Term :=
    ENNReal.measurable_toReal.comp
      (((p2pChannelKernel (awgnSingleKernel h₂) id).comap _
        (measurable_pi_apply (X := fun _ : Fin M₂ ↦ EuclideanSpace ℝ (Fin n₂)) m₂)
          ).measurable_kernel_prodMk_left
        ((MeasurableSet.singleton m₂).compl.preimage hdts2_m))
  have hint : Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦ errs2Term p.2) μ_code :=
    Integrable.of_bound (herrs2_m.comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨hint, ?_⟩
  have hprod_eq : (∫ p, errs2Term p.2 ∂μ_code) =
      ∫ c₂, errs2Term c₂ ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) := by
    rw [show μ_code = (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
      (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ P_bar) from rfl,
      integral_prod_symm _ hint]
    simp [integral_const]
  rw [hprod_eq]
  exact hBs2 m₂

private lemma ed_fe_dt_abstract {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    [NeZero M₁] [NeZero M₂] {h₁ h₂ P₁ P₂ δ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hδ₀ : 0 < δ) (hδ₂ : δ ≤ P₂)
    (U₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → Prop)
    [∀ x y, Decidable (U₁ x y)]
    (hU₁ : MeasurableSet {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁) | U₁ z.1 z.2})
    (U_s1 : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s1 x y)]
    (hUs1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
      U_s1 z.1 z.2})
    (U_s2 : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) → Prop)
    [∀ x y, Decidable (U_s2 x y)]
    (hUs2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) |
      U_s2 z.1 z.2})
    {B₁ B_s1 B_s2 : ℝ} (hB₁_nn : 0 ≤ B₁) (hBs1_nn : 0 ≤ B_s1) (hBs2_nn : 0 ≤ B_s2)
    (hB₁ : ∀ m₁ : Fin M₁, (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      (user1EffKernel h₁ (P₂ - δ) n₁ n₂ (c₁ m₁)).real {y₁ | dtDecoder U₁ c₁ y₁ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤ B₁)
    (hBs1 : ∀ m₁ : Fin M₁, (∫ c₁ : Fin M₁ → EuclideanSpace ℝ (Fin n₁),
      ((p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ (P₂ - δ))) id).comap
        (prefixVec hn) (measurable_prefixVec hn) (c₁ m₁)).real {y₂ | dtDecoder U_s1 c₁ y₂ ≠ m₁}
      ∂(Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁)) ≤ B_s1)
    (hBs2 : ∀ m₂ : Fin M₂, (∫ c₂ : Fin M₂ → EuclideanSpace ℝ (Fin n₂),
      (p2pChannelKernel (awgnSingleKernel h₂) id (c₂ m₂)).real
        {y₂ | dtDecoder U_s2 c₂ y₂ ≠ m₂}
      ∂(Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ (P₂ - δ))) ≤ B_s2) :
    ∃ code : HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂),
      sysErrProb (hbgbcSingleKernel h₁ h₂) hn code ≤
        B₁ + B_s1 + B_s2 + 2 * (P₂ - δ) ^ 2 / ((n₂ : ℝ) * δ ^ 2) := by
  classical
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₂))
  have hP_bar_nn : 0 ≤ P₂ - δ := sub_nonneg.mpr hδ₂
  rcases exists_mem_compositeShellSet hn₂ hn hP₁ with ⟨x₁₀, hx₁₀⟩
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  have : IsProbabilityMeasure (iidGaussianCodebook n₂ (P₂ - δ)) :=
    isProbabilityMeasure_iidGaussianCodebook n₂ (P₂ - δ)
  let μ_code := (Measure.pi fun _ : Fin M₁ ↦ compositeShellMeasure n₂ n₁ hn P₁).prod
    (Measure.pi fun _ : Fin M₂ ↦ iidGaussianCodebook n₂ (P₂ - δ))
  let F₁ := compositeShellSet n₂ n₁ hn P₁
  let F₂ := spcSet n₂ P₂
  let patch₁ : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → Fin M₁ → EuclideanSpace ℝ (Fin n₁) :=
    fun c₁ m₁ ↦ if c₁ m₁ ∈ F₁ then c₁ m₁ else x₁₀
  let patch₂ : (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) → Fin M₂ → EuclideanSpace ℝ (Fin n₂) :=
    fun c₂ m₂ ↦ if c₂ m₂ ∈ F₂ then c₂ m₂ else 0
  have hdt1_m := measurable_dtDecoder_uncurry (M := M₁) U₁ hU₁
  have hdts1_m := measurable_dtDecoder_uncurry (M := M₁) U_s1 hUs1
  have hdts2_m := measurable_dtDecoder_uncurry (M := M₂) U_s2 hUs2
  have hdec₁_m : ∀ c₁, Measurable (fun y₁ ↦
      dtDecoder U₁ c₁ (user1Normalize h₁ (P₂ - δ) n₂ y₁)) := fun c₁ ↦
    (hdt1_m.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_user1Normalize h₁ (P₂ - δ) n₁ n₂)
  have hdecs1_m : ∀ c₁, Measurable (fun y₂ ↦
      dtDecoder U_s1 c₁ (sic1Normalize h₂ (P₂ - δ) y₂)) := fun c₁ ↦
    (hdts1_m.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_sic1Normalize h₂ (P₂ - δ) n₂)
  have hdec₂_m : ∀ c₁ c₂, Measurable (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
      dtDecoder U_s2 c₂ (WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j -
        Real.sqrt h₂ * patch₁ c₁ (dtDecoder U_s1 c₁ (sic1Normalize h₂ (P₂ - δ) y₂))
          (Fin.castLE hn j))) := fun c₁ c₂ ↦ by
    have hsub_m : Measurable (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
        WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j - Real.sqrt h₂ *
          patch₁ c₁ (dtDecoder U_s1 c₁ (sic1Normalize h₂ (P₂ - δ) y₂)) (Fin.castLE hn j)) := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
      have hm_j : Measurable (fun m : Fin M₁ ↦ patch₁ c₁ m (Fin.castLE hn j)) :=
        measurable_of_countable _
      exact ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).sub
        (measurable_const.mul (hm_j.comp (hdecs1_m c₁)))
    exact (hdts2_m.comp (measurable_const.prodMk measurable_id)).comp hsub_m
  let mkCode : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) → (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) →
      HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂) := fun c₁ c₂ ↦
    { enc := fun m₁ m₂ ↦ patch₁ c₁ m₁ + zeroPadRight hn (patch₂ c₂ m₂)
      enc_mem := fun m₁ m₂ ↦ add_mem_ipcSet hn
        (compositeShellSet_subset_spcSet hn P₁
          (by dsimp [patch₁]; split_ifs <;> assumption))
        (by
          dsimp [patch₂]
          split_ifs with h
          · exact h
          · exact zero_mem_spcSet hP₂)
      dec₁ := fun y₁ ↦ dtDecoder U₁ c₁ (user1Normalize h₁ (P₂ - δ) n₂ y₁)
      dec₁_measurable := hdec₁_m c₁
      dec₂ := fun y₂ ↦ dtDecoder U_s2 c₂ (WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j -
        Real.sqrt h₂ * patch₁ c₁ (dtDecoder U_s1 c₁ (sic1Normalize h₂ (P₂ - δ) y₂))
          (Fin.castLE hn j))
      dec₂_measurable := hdec₂_m c₁ c₂ }
  let errUpper : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) →
      ℝ := fun p ↦ (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    (F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) +
      (p2pChannelKernel (awgnSingleKernel h₁) id
        (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
        {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} +
      (p2pChannelKernel (awgnSingleKernel h₂) id
        (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
        {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} +
      (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
        {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂})) / ((M₁ : ℝ) * (M₂ : ℝ))
  have hpoint : ∀ p, sysErrProb (hbgbcSingleKernel h₁ h₂) hn (mkCode p.1 p.2) ≤ errUpper p :=
    fun ⟨c₁, c₂⟩ ↦ ed_pointwise_sysErr_le hn hx₁₀ hP₂ U₁ U_s1 hUs1 U_s2 hUs2
      c₁ c₂ (hdec₁_m c₁) (hdec₂_m c₁ c₂)
  have hviol := fun m₂ : Fin M₂ ↦ ed_viol_bound (M₁ := M₁) hn₂ hn (P₁ := P₁) hδ₀ hδ₂ m₂
  have herr1 := fun m₁ : Fin M₁ ↦ fun m₂ : Fin M₂ ↦
    ed_err1_bound (M₂ := M₂) hn₂ hn hh₁ hP₁ hP_bar_nn x₁₀ U₁ hU₁ hB₁ m₁ m₂
  have herrs1 := fun m₁ : Fin M₁ ↦ fun m₂ : Fin M₂ ↦
    ed_errs1_bound (M₂ := M₂) hn₂ hn hh₂ hP₁ hP_bar_nn x₁₀ U_s1 hUs1 hBs1 m₁ m₂
  have herrs2 := fun m₂ : Fin M₂ ↦
    ed_errs2_bound (M₁ := M₁) (P₁ := P₁) (P_bar := P₂ - δ) hn₂ hn U_s2 hUs2 hBs2 m₂
  have hterm_int : ∀ m₁ m₂, Integrable (fun p : (Fin M₁ → EuclideanSpace ℝ (Fin n₁)) ×
        (Fin M₂ → EuclideanSpace ℝ (Fin n₂)) ↦
      F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) +
        (p2pChannelKernel (awgnSingleKernel h₁) id
          (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
          {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} +
        (p2pChannelKernel (awgnSingleKernel h₂) id
          (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
          {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} +
        (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
          {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂}) μ_code := fun m₁ m₂ ↦
    (((hviol m₂).1.add (herr1 m₁ m₂).1).add (herrs1 m₁ m₂).1).add (herrs2 m₂).1
  have herrUpper_int : Integrable errUpper μ_code :=
    (dt_integrable_finset_sum Finset.univ _ fun m₁ _ ↦
      dt_integrable_finset_sum Finset.univ _ fun m₂ _ ↦ hterm_int m₁ m₂).div_const _
  let B_tot : ℝ := B₁ + B_s1 + B_s2 + 2 * (P₂ - δ) ^ 2 / ((n₂ : ℝ) * δ ^ 2)
  have herr_avg : (∫ p, errUpper p ∂μ_code) ≤ B_tot := by
    dsimp only [errUpper]
    rw [integral_div, dt_integral_finset_sum Finset.univ _ fun m₁ _ ↦
      dt_integrable_finset_sum Finset.univ _ fun m₂ _ ↦ hterm_int m₁ m₂]
    refine div_le_of_le_mul₀ (mul_nonneg hM₁_pos.le hM₂_pos.le) (by positivity) ?_
    have hinner_sum : ∀ m₁ : Fin M₁, (∫ p, ∑ m₂ : Fin M₂,
          (F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) +
            (p2pChannelKernel (awgnSingleKernel h₁) id
              (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
              {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} +
            (p2pChannelKernel (awgnSingleKernel h₂) id
              (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
              {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} +
            (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
              {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂}) ∂μ_code) ≤ (M₂ : ℝ) * B_tot := fun m₁ ↦ by
      rw [dt_integral_finset_sum Finset.univ _ fun m₂ _ ↦ hterm_int m₁ m₂]
      calc ∑ m₂ : Fin M₂, ∫ p, (F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) +
              (p2pChannelKernel (awgnSingleKernel h₁) id
                (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
                {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} +
              (p2pChannelKernel (awgnSingleKernel h₂) id
                (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
                {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} +
              (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
                {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂}) ∂μ_code
          = ∑ m₂ : Fin M₂, ((∫ p, F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) ∂μ_code) +
              (∫ p, (p2pChannelKernel (awgnSingleKernel h₁) id
                (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
                {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} ∂μ_code) +
              (∫ p, (p2pChannelKernel (awgnSingleKernel h₂) id
                (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
                {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} ∂μ_code) +
              (∫ p, (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
                {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂} ∂μ_code)) := by
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            exact dt_integral_add4 (hviol m₂).1 (herr1 m₁ m₂).1 (herrs1 m₁ m₂).1 (herrs2 m₂).1
        _ ≤ ∑ _m₂ : Fin M₂, B_tot := Finset.sum_le_sum fun m₂ _ ↦ by
            linarith [(hviol m₂).2, (herr1 m₁ m₂).2, (herrs1 m₁ m₂).2, (herrs2 m₂).2]
        _ = (M₂ : ℝ) * B_tot := by simp
    calc ∑ m₁ : Fin M₁, ∫ p, ∑ m₂ : Fin M₂,
            (F₂ᶜ.indicator (fun _ ↦ (1 : ℝ)) (p.2 m₂) +
              (p2pChannelKernel (awgnSingleKernel h₁) id
                (patch₁ p.1 m₁ + zeroPadRight hn (p.2 m₂))).real
                {y₁ | dtDecoder U₁ p.1 (user1Normalize h₁ (P₂ - δ) n₂ y₁) ≠ m₁} +
              (p2pChannelKernel (awgnSingleKernel h₂) id
                (prefixVec hn (patch₁ p.1 m₁) + p.2 m₂)).real
                {y₂ | dtDecoder U_s1 p.1 (sic1Normalize h₂ (P₂ - δ) y₂) ≠ m₁} +
              (p2pChannelKernel (awgnSingleKernel h₂) id (p.2 m₂)).real
                {y₂ | dtDecoder U_s2 p.2 y₂ ≠ m₂}) ∂μ_code
        ≤ ∑ _m₁ : Fin M₁, (M₂ : ℝ) * B_tot := Finset.sum_le_sum fun m₁ _ ↦ hinner_sum m₁
      _ = B_tot * ((M₁ : ℝ) * (M₂ : ℝ)) := by simp; ring
  rcases ed_pigeonhole_of_integral_le μ_code errUpper herrUpper_int herr_avg with ⟨⟨c₁, c₂⟩, hc⟩
  exact ⟨mkCode c₁ c₂, (hpoint (c₁, c₂)).trans hc⟩

/-- **Finite-blocklength dependence-testing bound for superposition composite-shell early
decoding**:
for any `1 ≤ n₂ ≤ n₁`, `1 ≤ M₁`, `1 ≤ M₂`, channel gains `0 < h₁, 0 < h₂`, powers `0 < P₁, 0 < P₂`,
power backoff `0 < δ < P₂` (`P_bar := P₂ - δ`), and DT thresholds `γ₁, γ_sic1, γ_sic2 > 0`, there
exists a deterministic `HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂)` whose average system error
probability is at most the sum of User 1's DT outage/confusion bound, User 2 SIC Phase 1's DT
outage/confusion bound, User 2 SIC Phase 2's DT outage/confusion bound, and User 2's Chebyshev
power-violation probability. -/
theorem earlyDecoding_fe_dt_bound {n₁ n₂ M₁ M₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {h₁ h₂ P₁ P₂ δ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ₀ : 0 < δ) (hδ₂ : δ < P₂)
    {γ₁ γ_sic1 γ_sic2 : ℝ} (hγ₁ : 0 < γ₁) (hγ_sic1 : 0 < γ_sic1) (hγ_sic2 : 0 < γ_sic2) :
    let P_bar := P₂ - δ
    let g₁ := user1EffGain h₁ P_bar
    let g₂ := sic1EffGain h₂ P_bar
    let μ₁ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
    let V₁ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
    ∃ code : HBCode n₁ n₂ M₁ M₂ (ipcSet n₁ n₂ hn P₁ P₂),
      sysErrProb (hbgbcSingleKernel h₁ h₂) hn code ≤
        (gaussianQ ((μ₁ - Real.logb 2 γ₁) / Real.sqrt V₁) +
          user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ +
          user1RnConst h₁ P_bar P₁ * (M₁ : ℝ) *
            (user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁))) +
        (gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 γ_sic1) /
            Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
          sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ +
          sic1RnConst h₂ P_bar P₁ * (M₁ : ℝ) *
            (sic1ConfusionConst h₂ P_bar P₁ / (γ_sic1 * Real.sqrt n₂))) +
        (gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 γ_sic2) /
            Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) +
          sic2OutageConst h₂ P_bar / Real.sqrt n₂ +
          (M₂ : ℝ) * (sic2ConfusionConst h₂ P_bar / (γ_sic2 * Real.sqrt n₂))) +
        2 * P_bar ^ 2 / ((n₂ : ℝ) * δ ^ 2) := by
  classical
  have : NeZero M₁ := ⟨Nat.pos_iff_ne_zero.mp hM₁⟩
  have : NeZero M₂ := ⟨Nat.pos_iff_ne_zero.mp hM₂⟩
  have hP_bar_nn : 0 ≤ P₂ - δ := (sub_pos.mpr hδ₂).le
  have hB1_nn : 0 ≤ gaussianQ (((n₂ : ℝ) * gaussianCap (user1EffGain h₁ (P₂ - δ) * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) - Real.logb 2 γ₁) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ (P₂ - δ) * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁))) +
      user1OutageConst h₁ (P₂ - δ) P₁ / Real.sqrt n₁ +
      user1RnConst h₁ (P₂ - δ) P₁ * (M₁ : ℝ) *
        (user1ConfusionConst h₁ (P₂ - δ) P₁ / (γ₁ * Real.sqrt n₁)) := by
    have := gaussianQ_nonneg (((n₂ : ℝ) * gaussianCap (user1EffGain h₁ (P₂ - δ) * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) - Real.logb 2 γ₁) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ (P₂ - δ) * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)))
    have := user1OutageConst_nonneg hh₁.le hP_bar_nn hP₁.le
    have := user1ConfusionConst_nonneg hh₁.le hP_bar_nn hP₁.le
    have := one_pos.le.trans (one_le_user1RnConst hh₁.le hP_bar_nn hP₁.le)
    positivity
  have hBs1_nn : 0 ≤ gaussianQ (((n₂ : ℝ) * gaussianCap (sic1EffGain h₂ (P₂ - δ) * P₁) -
        Real.logb 2 γ_sic1) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ (P₂ - δ) * P₁))) +
      sic1OutageConst h₂ (P₂ - δ) P₁ / Real.sqrt n₂ +
      sic1RnConst h₂ (P₂ - δ) P₁ * (M₁ : ℝ) *
        (sic1ConfusionConst h₂ (P₂ - δ) P₁ / (γ_sic1 * Real.sqrt n₂)) := by
    have := gaussianQ_nonneg (((n₂ : ℝ) * gaussianCap (sic1EffGain h₂ (P₂ - δ) * P₁) -
        Real.logb 2 γ_sic1) /
      Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ (P₂ - δ) * P₁)))
    have := sic1OutageConst_nonneg hh₂.le hP_bar_nn hP₁.le
    have := sic1ConfusionConst_nonneg hh₂.le hP_bar_nn hP₁.le
    have := one_pos.le.trans (one_le_sic1RnConst hh₂.le hP_bar_nn hP₁.le)
    positivity
  have hBs2_nn : 0 ≤ gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * (P₂ - δ)) -
        Real.logb 2 γ_sic2) /
      Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * (P₂ - δ)))) +
      sic2OutageConst h₂ (P₂ - δ) / Real.sqrt n₂ +
      (M₂ : ℝ) * (sic2ConfusionConst h₂ (P₂ - δ) / (γ_sic2 * Real.sqrt n₂)) := by
    have := gaussianQ_nonneg (((n₂ : ℝ) * gaussianCap (h₂ * (P₂ - δ)) - Real.logb 2 γ_sic2) /
      Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * (P₂ - δ))))
    have := sic2OutageConst_nonneg hh₂.le hP_bar_nn
    have := sic2ConfusionConst_nonneg hh₂.le hP_bar_nn
    positivity
  exact ed_fe_dt_abstract hn₂ hn hh₁.le hh₂.le hP₁.le hP₂.le hδ₀ hδ₂.le
    (edUser1Threshold h₁ (P₂ - δ) P₁ n₁ n₂ γ₁)
    (measurableSet_edUser1Threshold h₁ (P₂ - δ) P₁ n₁ n₂ γ₁)
    (edSic1Threshold hn h₂ (P₂ - δ) P₁ γ_sic1)
    (measurableSet_edSic1Threshold hn h₂ (P₂ - δ) P₁ γ_sic1)
    (edSic2Threshold n₂ h₂ (P₂ - δ) γ_sic2)
    (measurableSet_edSic2Threshold n₂ h₂ (P₂ - δ) γ_sic2)
    hB1_nn hBs1_nn hBs2_nn
    (fun m₁ ↦ ed_user1_c1_bound hn₂ hn hh₁ hP_bar_nn hP₁ hγ₁ m₁)
    (fun m₁ ↦ ed_sic1_c1_bound hn₂ hn hh₂ hP_bar_nn hP₁ hγ_sic1 m₁)
    (fun m₂ ↦ ed_sic2_c2_bound hn₂ hh₂ (sub_pos.mpr hδ₂) hγ_sic2 m₂)

end Papers.arxiv_2202_02110
