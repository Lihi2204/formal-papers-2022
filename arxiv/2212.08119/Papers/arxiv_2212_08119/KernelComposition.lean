module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.BoundaryInversion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini Kernel Composition for PDE-to-PIE Conversion

This module proves the generator composition identity
$$\mathcal{P}_{\{A_0, A_1, A_2\}}(\mathcal{R}_D \hat{\mathbf{x}}) = \mathcal{A}\hat{\mathbf{x}} =
\mathcal{P}_{\{\hat{A}_0, \hat{A}_1, \hat{A}_2\}}\hat{\mathbf{x}}$$
for all $\hat{\mathbf{x}} \in L_2^{n_{\mathbf{x}}}[a, b]$, via Fubini interchange on the six
triangular and rectangular subdomains of $[a, b]^2$.

## Main declarations

- **Generator composition**: `threePIOp_comp_rdOp_eq_piAOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section V (`\label{thm:equivalence}`, Theorem 1) and Appendix:
    composition of the PDE spatial operator $\mathcal{P}_{\{A_i\}}$ with $\mathcal{R}_D$ equals
    the PIE generator $\mathcal{A}$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### Fubini composition lemmas for Volterra kernels -/

private lemma lp_top_ae_norm_le_param {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hmeas := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_ne_top f
  exact ENNReal.toReal_mono hne hx

private lemma ae_prod_fst_param {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : α → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂μ.prod ν, P z.1 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.1} = {x : α | ¬P x} ×ˢ Set.univ := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, zero_mul]

private lemma slice_ae_norm_le_param {a b : ℝ} {p q : ℕ}
    (K : IntervalLinfty2 a b p q) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K (s, θ)‖ ≤ ‖K‖ :=
  Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le_param K)

private lemma kernelIteratedIntegralRaw_eq_Ioo {a b : ℝ} {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ) (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q)
    {s θ : ℝ} (hs : s ∈ Set.Ioo a b) (hθ : θ ∈ Set.Ioo a b)
    (hau : a ≤ u s θ) (huv : u s θ ≤ v s θ) (hvb : v s θ ≤ b) :
    kernelIteratedIntegralRaw a b u v A R (s, θ) =
      ∫ β in u s θ..v s θ, (A (s, β)).comp (R (β, θ)) := by
  rw [kernelIteratedIntegralRaw_def, intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with β hβ
  have hβ_ab : β ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hau hβ.1, lt_of_lt_of_le hβ.2 hvb⟩
  have hsβ : (s, β) ∈ Set.Ioo a b ×ˢ Set.Ioo a b := ⟨hs, hβ_ab⟩
  have hβθ : (β, θ) ∈ Set.Ioo a b ×ˢ Set.Ioo a b := ⟨hβ_ab, hθ⟩
  simp [hsβ, hβθ]

private lemma integrable_inner_volterra_le {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q)
    (u v : ℝ → ℝ) (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_mem : ∀ β ∈ Set.Ioo a b, u β ∈ Set.Icc a b)
    (hv_mem : ∀ β ∈ Set.Ioo a b, v β ∈ Set.Icc a b)
    (huv : ∀ β ∈ Set.Ioo a b, u β ≤ v β)
    {s : ℝ}
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    IntervalIntegrable
      (fun β ↦ ∫ θ in u β..v β, K1 (s, β) (K2 (β, θ) (xf θ))) volume a b := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S2 : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  have hS2 : MeasurableSet S2 := measurableSet_Ioo.prod measurableSet_Ioo
  let E : Set (ℝ × ℝ) := {z : ℝ × ℝ | u z.1 < z.2 ∧ z.2 < v z.1}
  have hE : MeasurableSet E :=
    (measurableSet_lt (hu_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hv_meas.comp measurable_fst))
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin p) :=
    E.indicator fun z : ℝ × ℝ ↦
      ((Set.Ioo a b).indicator (fun β ↦ K1 (s, β)) z.1)
        ((S2.indicator (fun w ↦ K2 w) z)
          ((Set.Ioo a b).indicator (fun θ ↦ xf θ) z.2))
  have hK1_meas : AEStronglyMeasurable
      ((Set.Ioo a b).indicator (fun β ↦ K1 (s, β))) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hK1s_meas
  have hK2_meas : AEStronglyMeasurable (S2.indicator (fun w ↦ K2 w)) (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS2).mpr
      (by simpa [μ, Measure.prod_restrict] using Lp.aestronglyMeasurable K2)
  have hxf_meas : AEStronglyMeasurable ((Set.Ioo a b).indicator (fun θ ↦ xf θ)) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (Lp.aestronglyMeasurable xf)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) := by
    refine (aestronglyMeasurable_indicator_iff hE).mpr ?_
    have h1 := (hK1_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    have h2 : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ S2.indicator (fun w ↦ K2 w) z) (μ.prod μ) :=
      hK2_meas.mono_measure (by
        have hprod : μ.prod μ = (volume.prod volume).restrict S2 := Measure.prod_restrict _ _
        rw [hprod]
        exact Measure.restrict_le_self)
    have h3 := (hxf_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h1.prodMk (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (h2.prodMk h3)))).mono_measure Measure.restrict_le_self
  have hcongr : (fun β ↦ ∫ θ in u β..v β, K1 (s, β) (K2 (β, θ) (xf θ))) =ᵐ[μ]
      fun β ↦ ∫ θ, G (β, θ) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    rw [intervalIntegral.integral_of_le (huv β hβ), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext θ
    by_cases hθ : θ ∈ Set.Ioo a b
    · by_cases hm : u β < θ ∧ θ < v β
      · have hEm : (β, θ) ∈ E := hm
        simp [G, S2, hβ, hθ, hEm, hm.1, hm.2]
      · have hEn : (β, θ) ∉ E := hm
        simp [G, Set.indicator_of_notMem hEn, hm, hθ]
    · have hnot : ¬(u β < θ ∧ θ < v β) := fun hm ↦
        hθ ⟨lt_of_le_of_lt (hu_mem β hβ).1 hm.1, lt_of_lt_of_le hm.2 (hv_mem β hβ).2⟩
      simp [Set.indicator_of_notMem hθ, hnot]
  have hmeas_int : AEStronglyMeasurable
      (fun β ↦ ∫ θ in u β..v β, K1 (s, β) (K2 (β, θ) (xf θ))) μ :=
    hG_meas.integral_prod_right'.congr hcongr.symm
  have hK2_ae : ∀ᵐ β ∂μ, ∀ᵐ θ ∂μ, ‖K2 (β, θ)‖ ≤ ‖K2‖ :=
    Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le_param K2)
  have hion : IntegrableOn
      (fun β ↦ ∫ θ in u β..v β, K1 (s, β) (K2 (β, θ) (xf θ))) (Set.Ioo a b) volume := by
    refine Integrable.of_bound hmeas_int (‖K1‖ * ‖K2‖ * ∫ θ in a..b, ‖xf θ‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hK1s, hK2_ae] with β hβ h1 h2
    have hv_ae : ∀ᵐ θ ∂volume, θ ≠ v β := by rw [ae_iff]; simp
    have hae_θ : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (u β) (v β) →
        ‖K1 (s, β) (K2 (β, θ) (xf θ))‖ ≤ ‖K1‖ * ‖K2‖ * ‖xf θ‖ := by
      have h2' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h2
      filter_upwards [h2', hv_ae] with θ h2θ hvne hθ
      have hθ_ab : θ ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt (hu_mem β hβ).1 hθ.1,
          lt_of_lt_of_le (lt_of_le_of_ne hθ.2 hvne) (hv_mem β hβ).2⟩
      calc
        ‖K1 (s, β) (K2 (β, θ) (xf θ))‖
            ≤ ‖K1 (s, β)‖ * ‖K2 (β, θ) (xf θ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖K1 (s, β)‖ * (‖K2 (β, θ)‖ * ‖xf θ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖K1‖ * (‖K2‖ * ‖xf θ‖) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right (h2θ hθ_ab) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖K1‖ * ‖K2‖ * ‖xf θ‖ := by ring
    have hint_norm : IntervalIntegrable (fun θ ↦ ‖K1‖ * ‖K2‖ * ‖xf θ‖) volume (u β) (v β) :=
      ((IntervalL2.intervalIntegrable hab.le xf).norm.const_mul (‖K1‖ * ‖K2‖)).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (huv β hβ)]
            exact Set.Icc_subset_Icc (hu_mem β hβ).1 (hv_mem β hβ).2)
    calc
      ‖∫ θ in u β..v β, K1 (s, β) (K2 (β, θ) (xf θ))‖
          ≤ ∫ θ in u β..v β, ‖K1‖ * ‖K2‖ * ‖xf θ‖ :=
            intervalIntegral.norm_integral_le_of_norm_le (huv β hβ) hae_θ hint_norm
      _ = ‖K1‖ * ‖K2‖ * ∫ θ in u β..v β, ‖xf θ‖ := by
            rw [intervalIntegral.integral_const_mul]
      _ ≤ ‖K1‖ * ‖K2‖ * ∫ θ in a..b, ‖xf θ‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            rw [intervalIntegral.integral_of_le (huv β hβ), intervalIntegral.integral_of_le hab.le]
            exact setIntegral_mono_set
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
                (IntervalL2.intervalIntegrable hab.le xf).norm)
              (ae_of_all _ fun _ ↦ norm_nonneg _)
              (ae_of_all _ (Set.Ioc_subset_Ioc (hu_mem β hβ).1 (hv_mem β hβ).2))
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hion

private lemma fubini_kernel_iterated {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q)
    (u1 v1 u2 v2 : ℝ → ℝ)
    (hu1_meas : Measurable u1) (hv1_meas : Measurable v1)
    (hu1_mem : ∀ β ∈ Set.Ioo a b, u1 β ∈ Set.Icc a b)
    (hv1_mem : ∀ β ∈ Set.Ioo a b, v1 β ∈ Set.Icc a b)
    (hu1_le : ∀ β ∈ Set.Ioo a b, u1 β ≤ v1 β)
    (hu2_mem : ∀ θ ∈ Set.Ioo a b, u2 θ ∈ Set.Icc a b)
    (hv2_mem : ∀ θ ∈ Set.Ioo a b, v2 θ ∈ Set.Icc a b)
    (hu2_le : ∀ θ ∈ Set.Ioo a b, u2 θ ≤ v2 θ)
    (hset : ∀ β ∈ Set.Ioo a b, ∀ θ ∈ Set.Ioo a b,
      (u1 β < θ ∧ θ < v1 β) ↔ (u2 θ < β ∧ β < v2 θ))
    (s : ℝ)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in a..b, ∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in a..b, (∫ β in u2 θ..v2 θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S2 : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  have hS2 : MeasurableSet S2 := measurableSet_Ioo.prod measurableSet_Ioo
  let E : Set (ℝ × ℝ) := {z : ℝ × ℝ | u1 z.1 < z.2 ∧ z.2 < v1 z.1}
  have hE : MeasurableSet E :=
    (measurableSet_lt (hu1_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hv1_meas.comp measurable_fst))
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin p) :=
    E.indicator fun z : ℝ × ℝ ↦
      ((Set.Ioo a b).indicator (fun β ↦ K1 (s, β)) z.1)
        ((S2.indicator (fun w ↦ K2 w) z)
          ((Set.Ioo a b).indicator (fun θ ↦ xf θ) z.2))
  have hK1_meas : AEStronglyMeasurable
      ((Set.Ioo a b).indicator (fun β ↦ K1 (s, β))) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hK1s_meas
  have hK2_meas : AEStronglyMeasurable (S2.indicator (fun w ↦ K2 w)) (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS2).mpr
      (by simpa [μ, Measure.prod_restrict] using Lp.aestronglyMeasurable K2)
  have hxf_meas : AEStronglyMeasurable ((Set.Ioo a b).indicator (fun θ ↦ xf θ)) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (Lp.aestronglyMeasurable xf)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    refine (aestronglyMeasurable_indicator_iff hE).mpr ?_
    have h1 := (hK1_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    have h2 : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ S2.indicator (fun w ↦ K2 w) z) (μ.prod μ) :=
      hK2_meas.mono_measure (by
        have hprod : μ.prod μ = (volume.prod volume).restrict S2 := Measure.prod_restrict _ _
        rw [hprod]
        exact Measure.restrict_le_self)
    have h3 := (hxf_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h1.prodMk (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (h2.prodMk h3)))).mono_measure Measure.restrict_le_self
  have hF_int : Integrable F (μ.prod μ) := by
    have hxf_int : Integrable (fun θ ↦ ‖K1‖ * ‖K2‖ * ‖xf θ‖) μ :=
      ((IntervalL2.integrableOn_Ioo xf).norm).const_mul (‖K1‖ * ‖K2‖)
    have hdom : Integrable (fun z : ℝ × ℝ ↦ ‖K1‖ * ‖K2‖ * ‖xf z.2‖) (μ.prod μ) :=
      hxf_int.comp_snd μ
    have hmem_sq : ∀ᵐ z ∂μ.prod μ, z ∈ S2 := by
      rw [ae_iff]
      have hprod : μ.prod μ = (volume.prod volume).restrict S2 := Measure.prod_restrict _ _
      have hcompl : {z : ℝ × ℝ | z ∉ S2} = S2ᶜ := rfl
      rw [hcompl, hprod, Measure.restrict_apply hS2.compl, Set.compl_inter_self, measure_empty]
    refine hdom.mono' hF_meas ?_
    filter_upwards [ae_prod_fst_param (μ := μ) (ν := μ) hK1s,
      lp_top_ae_norm_le_param K2, hmem_sq] with z h1 h2 hz
    by_cases hzE : z ∈ E
    · have hFz : F z = K1 (s, z.1) (K2 z (xf z.2)) := by
        simp [F, hzE, S2, hz.1, hz.2]
      rw [hFz]
      calc
        ‖K1 (s, z.1) (K2 z (xf z.2))‖
            ≤ ‖K1 (s, z.1)‖ * ‖K2 z (xf z.2)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖K1 (s, z.1)‖ * (‖K2 z‖ * ‖xf z.2‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖K1‖ * (‖K2‖ * ‖xf z.2‖) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖K1‖ * ‖K2‖ * ‖xf z.2‖ := by ring
    · simp only [F, hzE, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry F) hF_int
  have hlhs : (∫ β in a..b, ∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ β, ∫ θ, F (β, θ) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with β hβ
    rw [intervalIntegral.integral_of_le (hu1_le β hβ), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext θ
    by_cases hθ : θ ∈ Set.Ioo a b
    · by_cases hm : u1 β < θ ∧ θ < v1 β
      · have hE_mem : (β, θ) ∈ E := hm
        simp [F, S2, hβ, hθ, hE_mem, hm.1, hm.2]
      · have hE_not : (β, θ) ∉ E := hm
        simp [F, Set.indicator_of_notMem hE_not, hm, hθ]
    · have hθ_not : ¬(u1 β < θ ∧ θ < v1 β) := fun hm ↦
        hθ ⟨lt_of_le_of_lt (hu1_mem β hβ).1 hm.1, lt_of_lt_of_le hm.2 (hv1_mem β hβ).2⟩
      simp [Set.indicator_of_notMem hθ, hθ_not]
  have hrhs : (∫ θ in a..b, (∫ β in u2 θ..v2 θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ)) =
      ∫ θ, ∫ β, F (β, θ) ∂μ ∂μ := by
    have hK2_ae : ∀ᵐ θ ∂μ, ∀ᵐ β ∂μ, ‖K2 (β, θ)‖ ≤ ‖K2‖ := by
      have hswap2 : ∀ᵐ z ∂μ.prod μ, ‖K2 (z.2, z.1)‖ ≤ ‖K2‖ :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae (lp_top_ae_norm_le_param K2)
      exact Measure.ae_ae_of_ae_prod hswap2
    have hK2_meas_slice : ∀ᵐ θ ∂μ, AEStronglyMeasurable (fun β ↦ K2 (β, θ)) μ :=
      (Lp.aestronglyMeasurable K2).prodMk_right
    have hK2_ae' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK2_ae
    have hK2_meas_slice' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK2_meas_slice
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hK2_ae', hK2_meas_slice'] with θ hK2θ_imp hK2_slice_imp hθ
    have hK2θ := hK2θ_imp hθ
    have hK2_slice := hK2_slice_imp hθ
    have hint_comp : IntervalIntegrable
        (fun β ↦ (K1 (s, β)).comp (K2 (β, θ))) volume (u2 θ) (v2 θ) := by
      have hsub : Set.Ioo (u2 θ) (v2 θ) ⊆ Set.Ioo a b := fun β hβ ↦
        ⟨lt_of_le_of_lt (hu2_mem θ hθ).1 hβ.1, lt_of_lt_of_le hβ.2 (hv2_mem θ hθ).2⟩
      have hcomp_meas : AEStronglyMeasurable
          (fun β ↦ (K1 (s, β)).comp (K2 (β, θ))) (volume.restrict (Set.Ioo (u2 θ) (v2 θ))) :=
        (isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
          (hK1s_meas.prodMk hK2_slice)).mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (u2 θ) (v2 θ))) := ⟨by simp⟩
      have hion : IntegrableOn (fun β ↦ (K1 (s, β)).comp (K2 (β, θ)))
          (Set.Ioo (u2 θ) (v2 θ)) volume := by
        refine Integrable.of_bound hcomp_meas (‖K1‖ * ‖K2‖) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hK1s,
          ae_restrict_of_ae_restrict_of_subset hsub hK2θ] with β h1 h2
        exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
          (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hu2_le θ hθ)).mpr hion
    have hcomp_apply :
        (∫ β in u2 θ..v2 θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) =
          ∫ β in u2 θ..v2 θ, ((K1 (s, β)).comp (K2 (β, θ))) (xf θ) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin p))
        (xf θ)).intervalIntegral_comp_comm hint_comp).symm
    rw [hcomp_apply]
    rw [intervalIntegral.integral_of_le (hu2_le θ hθ), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext β
    by_cases hβ : β ∈ Set.Ioo a b
    · have hiff := hset β hβ θ hθ
      by_cases hmem : u2 θ < β ∧ β < v2 θ
      · have hE_mem : (β, θ) ∈ E := hiff.mpr hmem
        simp [F, S2, hβ, hθ, hE_mem, hmem.1, hmem.2]
      · have hE_not : (β, θ) ∉ E := fun hE' ↦ hmem (hiff.mp hE')
        simp [F, Set.indicator_of_notMem hE_not, hmem, hβ]
    · have hβ_not : ¬(u2 θ < β ∧ β < v2 θ) := fun hm ↦
        hβ ⟨lt_of_le_of_lt (hu2_mem θ hθ).1 hm.1, lt_of_lt_of_le hm.2 (hv2_mem θ hθ).2⟩
      simp [Set.indicator_of_notMem hβ, hβ_not]
  rw [hlhs, hrhs]
  exact hswap

private lemma intervalIntegral_eq_add_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = (∫ x in a..s, f x) + ∫ x in s..b, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by
      rw [Set.uIcc_of_le (has.trans hsb), Set.uIcc_of_le has]; exact Set.Icc_subset_Icc le_rfl hsb))
    (hf.mono_set (by
      rw [Set.uIcc_of_le (has.trans hsb), Set.uIcc_of_le hsb]
      exact Set.Icc_subset_Icc has le_rfl))).symm

private lemma integral_Ioo_eq_left_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s b : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo a b) {g : ℝ → E}
    (hg : ∀ θ ∈ Set.Ioo a b, θ ∉ Set.Ioo a s → g θ = 0) :
    (∫ θ in a..b, g θ) = ∫ θ in a..s, g θ := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext θ
  by_cases hθ_as : θ ∈ Set.Ioo a s
  · have hθ_ab : θ ∈ Set.Ioo a b := ⟨hθ_as.1, lt_trans hθ_as.2 hs.2⟩
    simp [hθ_as, hθ_ab]
  · by_cases hθ_ab : θ ∈ Set.Ioo a b
    · simp [hθ_as, hθ_ab, hg θ hθ_ab hθ_as]
    · simp [hθ_as, hθ_ab]

private lemma integral_Ioo_eq_right_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s b : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo a b) {g : ℝ → E}
    (hg : ∀ θ ∈ Set.Ioo a b, θ ∉ Set.Ioo s b → g θ = 0) :
    (∫ θ in a..b, g θ) = ∫ θ in s..b, g θ := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hs.2.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext θ
  by_cases hθ_sb : θ ∈ Set.Ioo s b
  · have hθ_ab : θ ∈ Set.Ioo a b := ⟨lt_trans hs.1 hθ_sb.1, hθ_sb.2⟩
    simp [hθ_sb, hθ_ab]
  · by_cases hθ_ab : θ ∈ Set.Ioo a b
    · simp [hθ_sb, hθ_ab, hg θ hθ_ab hθ_sb]
    · simp [hθ_sb, hθ_ab]

private lemma intervalIntegral_split_left_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume a b)
    (h_as : ∀ β ∈ Set.Ioo a s, f β = g β)
    (h_sb : ∀ β ∈ Set.Ioo s b, f β = 0) :
    (∫ β in a..b, f β) = ∫ β in a..s, g β := by
  rw [intervalIntegral_eq_add_split has hsb hf]
  have hl_sb : (∫ β in s..b, f β) = 0 := by
    rw [intervalIntegral.integral_of_le hsb, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero h_sb
  have hl_as : (∫ β in a..s, f β) = ∫ β in a..s, g β := by
    rw [intervalIntegral.integral_of_le has, intervalIntegral.integral_of_le has,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with β hβ
    exact h_as β hβ
  rw [hl_as, hl_sb, add_zero]

private lemma intervalIntegral_split_right_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume a b)
    (h_as : ∀ β ∈ Set.Ioo a s, f β = 0)
    (h_sb : ∀ β ∈ Set.Ioo s b, f β = g β) :
    (∫ β in a..b, f β) = ∫ β in s..b, g β := by
  rw [intervalIntegral_eq_add_split has hsb hf]
  have hl_as : (∫ β in a..s, f β) = 0 := by
    rw [intervalIntegral.integral_of_le has, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero h_as
  have hl_sb : (∫ β in s..b, f β) = ∫ β in s..b, g β := by
    rw [intervalIntegral.integral_of_le hsb, intervalIntegral.integral_of_le hsb,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with β hβ
    exact h_sb β hβ
  rw [hl_as, hl_sb, zero_add]

private lemma integral_Ioo_ite_left_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s b : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo a b) {g0 g1 : ℝ → E}
    (h_lt : ∀ θ < s, g0 θ = g1 θ)
    (h_ge : ∀ θ, ¬(θ < s) → g0 θ = 0) :
    (∫ θ in a..b, g0 θ) = ∫ θ in a..s, g1 θ := by
  rw [integral_Ioo_eq_left_of_eq_zero hab hs (fun θ hθ_ab hθ_as ↦
    h_ge θ (fun hlt ↦ hθ_as ⟨hθ_ab.1, hlt⟩))]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hs.1.le]
  have hs_ae : ∀ᵐ θ ∂volume, θ ≠ s := by rw [ae_iff]; simp
  filter_upwards [hs_ae] with θ hne hθ
  exact h_lt θ (lt_of_le_of_ne hθ.2 hne)

private lemma integral_Ioo_ite_right_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s b : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo a b) {g0 g1 : ℝ → E}
    (h_gt : ∀ θ, s < θ → g0 θ = g1 θ)
    (h_le : ∀ θ, ¬(s < θ) → g0 θ = 0) :
    (∫ θ in a..b, g0 θ) = ∫ θ in s..b, g1 θ := by
  rw [integral_Ioo_eq_right_of_eq_zero hab hs (fun θ hθ_ab hθ_sb ↦
    h_le θ (fun hlt ↦ hθ_sb ⟨hlt, hθ_ab.2⟩))]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hs.2.le]
  filter_upwards with θ hθ
  exact h_gt θ hθ.1

private lemma region_lower_triangle_iff {a s β θ : ℝ} (haθ : a < θ) :
    (a < θ ∧ θ < if β < s then β else a) ↔
      ((if θ < s then θ else s) < β ∧ β < s) := by
  constructor <;> rintro ⟨h3, h4⟩ <;> split_ifs at * <;> exact ⟨by linarith, by linarith⟩

private lemma region_cross_rect_iff {a b s β θ : ℝ} (hθb : θ < b) (haβ : a < β) :
    (s < θ ∧ θ < if β < s then b else s) ↔
      (a < β ∧ β < if s < θ then s else a) := by
  by_cases h1 : β < s <;> by_cases h2 : s < θ <;> simp [h1, h2, hθb, haβ, haβ.le]; linarith

private lemma region_upper_triangle_iff {b s β θ : ℝ} (hβb : β < b) :
    (s < θ ∧ θ < if s < β then β else s) ↔
      ((if s < θ then θ else b) < β ∧ β < b) := by
  constructor <;> rintro ⟨h3, h4⟩ <;> split_ifs at * <;> exact ⟨by linarith, by linarith⟩

private lemma fubini_outer_left {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (u1 v1 u2 v2 : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin p))
    (hu1_meas : Measurable u1) (hv1_meas : Measurable v1)
    (hu1_mem : ∀ β ∈ Set.Ioo a b, u1 β ∈ Set.Icc a b)
    (hv1_mem : ∀ β ∈ Set.Ioo a b, v1 β ∈ Set.Icc a b)
    (hu1_le : ∀ β ∈ Set.Ioo a b, u1 β ≤ v1 β)
    (hu2_mem : ∀ θ ∈ Set.Ioo a b, u2 θ ∈ Set.Icc a b)
    (hv2_mem : ∀ θ ∈ Set.Ioo a b, v2 θ ∈ Set.Icc a b)
    (hu2_le : ∀ θ ∈ Set.Ioo a b, u2 θ ≤ v2 θ)
    (hset : ∀ β ∈ Set.Ioo a b, ∀ θ ∈ Set.Ioo a b,
      (u1 β < θ ∧ θ < v1 β) ↔ (u2 θ < β ∧ β < v2 θ))
    (h_as : ∀ β ∈ Set.Ioo a s, (∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) = g β)
    (h_sb : ∀ β ∈ Set.Ioo s b, (∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) = 0)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in a..s, g β) =
      ∫ θ in a..b, (∫ β in u2 θ..v2 θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  have h := fubini_kernel_iterated hab K1 K2 xf u1 v1 u2 v2 hu1_meas hv1_meas
    hu1_mem hv1_mem hu1_le hu2_mem hv2_mem hu2_le hset s hK1s_meas hK1s
  have hint_l := integrable_inner_volterra_le hab K1 K2 xf u1 v1 hu1_meas hv1_meas
    hu1_mem hv1_mem hu1_le hK1s_meas hK1s
  rwa [intervalIntegral_split_left_of_zero hs.1.le hs.2.le hint_l h_as h_sb] at h

private lemma fubini_outer_right {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (u1 v1 u2 v2 : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin p))
    (hu1_meas : Measurable u1) (hv1_meas : Measurable v1)
    (hu1_mem : ∀ β ∈ Set.Ioo a b, u1 β ∈ Set.Icc a b)
    (hv1_mem : ∀ β ∈ Set.Ioo a b, v1 β ∈ Set.Icc a b)
    (hu1_le : ∀ β ∈ Set.Ioo a b, u1 β ≤ v1 β)
    (hu2_mem : ∀ θ ∈ Set.Ioo a b, u2 θ ∈ Set.Icc a b)
    (hv2_mem : ∀ θ ∈ Set.Ioo a b, v2 θ ∈ Set.Icc a b)
    (hu2_le : ∀ θ ∈ Set.Ioo a b, u2 θ ≤ v2 θ)
    (hset : ∀ β ∈ Set.Ioo a b, ∀ θ ∈ Set.Ioo a b,
      (u1 β < θ ∧ θ < v1 β) ↔ (u2 θ < β ∧ β < v2 θ))
    (h_as : ∀ β ∈ Set.Ioo a s, (∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) = 0)
    (h_sb : ∀ β ∈ Set.Ioo s b, (∫ θ in u1 β..v1 β, K1 (s, β) (K2 (β, θ) (xf θ))) = g β)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in s..b, g β) =
      ∫ θ in a..b, (∫ β in u2 θ..v2 θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  have h := fubini_kernel_iterated hab K1 K2 xf u1 v1 u2 v2 hu1_meas hv1_meas
    hu1_mem hv1_mem hu1_le hu2_mem hv2_mem hu2_le hset s hK1s_meas hK1s
  have hint_l := integrable_inner_volterra_le hab K1 K2 xf u1 v1 hu1_meas hv1_meas
    hu1_mem hv1_mem hu1_le hK1s_meas hK1s
  rwa [intervalIntegral_split_right_of_zero hs.1.le hs.2.le hint_l h_as h_sb] at h

private lemma fubini_lower_lower {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in a..s, ∫ θ in a..β, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in a..s, (∫ β in θ..s, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun _ ↦ a
  let v1 : ℝ → ℝ := fun β ↦ if β < s then β else a
  let u2 : ℝ → ℝ := fun θ ↦ if θ < s then θ else s
  let v2 : ℝ → ℝ := fun _ ↦ s
  rw [fubini_outer_left hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in a..β, K1 (s, β) (K2 (β, θ) (xf θ)))
    measurable_const (Measurable.ite measurableSet_Iio measurable_id measurable_const)
    (fun _ _ ↦ ⟨le_rfl, hab.le⟩)
    (fun β hβ ↦ by by_cases h : β < s <;> simp [v1, h, Set.Ioo_subset_Icc_self hβ, hab.le])
    (fun β hβ ↦ by by_cases h : β < s <;> simp [u1, v1, h, hβ.1.le])
    (fun θ hθ ↦ by by_cases h : θ < s <;>
      simp [u2, h, Set.Ioo_subset_Icc_self hθ, Set.Ioo_subset_Icc_self hs])
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun θ _ ↦ by by_cases h : θ < s <;> simp [u2, v2, h]; linarith)
    (fun _ _ _ hθ ↦ region_lower_triangle_iff hθ.1)
    (fun β hβ ↦ by simp [u1, v1, hβ.2])
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.1.le])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_left_congr hab hs
    (fun θ hlt ↦ by simp [u2, v2, hlt]) (fun θ hge ↦ by simp [u2, v2, hge])

private lemma fubini_lower_upper_lt {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in a..s, ∫ θ in β..s, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in a..s, (∫ β in a..θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun β ↦ if β < s then β else s
  let v1 : ℝ → ℝ := fun _ ↦ s
  let u2 : ℝ → ℝ := fun _ ↦ a
  let v2 : ℝ → ℝ := fun θ ↦ if θ < s then θ else a
  rw [fubini_outer_left hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in β..s, K1 (s, β) (K2 (β, θ) (xf θ)))
    (Measurable.ite measurableSet_Iio measurable_id measurable_const) measurable_const
    (fun β hβ ↦ by by_cases h : β < s <;>
      simp [u1, h, Set.Ioo_subset_Icc_self hβ, Set.Ioo_subset_Icc_self hs])
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun β _ ↦ by by_cases h : β < s <;> simp [u1, v1, h]; linarith)
    (fun _ _ ↦ ⟨le_rfl, hab.le⟩)
    (fun θ hθ ↦ by by_cases h : θ < s <;> simp [v2, h, Set.Ioo_subset_Icc_self hθ, hab.le])
    (fun θ hθ ↦ by by_cases h : θ < s <;> simp [u2, v2, h, hθ.1.le])
    (fun _ hβ _ _ ↦ (region_lower_triangle_iff hβ.1).symm)
    (fun β hβ ↦ by simp [u1, v1, hβ.2])
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.1.le])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_left_congr hab hs
    (fun θ hlt ↦ by simp [u2, v2, hlt]) (fun θ hge ↦ by simp [u2, v2, hge])

private lemma fubini_lower_upper_gt {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in a..s, ∫ θ in s..b, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in s..b, (∫ β in a..s, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun _ ↦ s
  let v1 : ℝ → ℝ := fun β ↦ if β < s then b else s
  let u2 : ℝ → ℝ := fun _ ↦ a
  let v2 : ℝ → ℝ := fun θ ↦ if s < θ then s else a
  rw [fubini_outer_left hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in s..b, K1 (s, β) (K2 (β, θ) (xf θ)))
    measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun β _ ↦ by by_cases h : β < s <;> simp [v1, h, hab.le, Set.Ioo_subset_Icc_self hs])
    (fun β _ ↦ by by_cases h : β < s <;> simp [u1, v1, h, hs.2.le])
    (fun _ _ ↦ ⟨le_rfl, hab.le⟩)
    (fun θ _ ↦ by by_cases h : s < θ <;> simp [v2, h, Set.Ioo_subset_Icc_self hs, hab.le])
    (fun θ _ ↦ by by_cases h : s < θ <;> simp [u2, v2, h, hs.1.le])
    (fun _ hβ _ hθ ↦ region_cross_rect_iff hθ.2 hβ.1)
    (fun β hβ ↦ by simp [u1, v1, hβ.2])
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.1.le])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_right_congr hab hs
    (fun θ hgt ↦ by simp [u2, v2, hgt]) (fun θ hle ↦ by simp [u2, v2, hle])

private lemma fubini_upper_lower_lt {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in s..b, ∫ θ in a..s, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in a..s, (∫ β in s..b, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun _ ↦ a
  let v1 : ℝ → ℝ := fun β ↦ if s < β then s else a
  let u2 : ℝ → ℝ := fun _ ↦ s
  let v2 : ℝ → ℝ := fun θ ↦ if θ < s then b else s
  rw [fubini_outer_right hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in a..s, K1 (s, β) (K2 (β, θ) (xf θ)))
    measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    (fun _ _ ↦ ⟨le_rfl, hab.le⟩)
    (fun β _ ↦ by by_cases h : s < β <;> simp [v1, h, Set.Ioo_subset_Icc_self hs, hab.le])
    (fun β _ ↦ by by_cases h : s < β <;> simp [u1, v1, h, hs.1.le])
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun θ _ ↦ by by_cases h : θ < s <;> simp [v2, h, hab.le, Set.Ioo_subset_Icc_self hs])
    (fun θ _ ↦ by by_cases h : θ < s <;> simp [u2, v2, h, hs.2.le])
    (fun _ hβ _ hθ ↦ (region_cross_rect_iff hβ.2 hθ.1).symm)
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.2.le])
    (fun β hβ ↦ by simp [u1, v1, hβ.1])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_left_congr hab hs
    (fun θ hlt ↦ by simp [u2, v2, hlt]) (fun θ hge ↦ by simp [u2, v2, hge])

private lemma fubini_upper_lower_gt {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in s..b, ∫ θ in s..β, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in s..b, (∫ β in θ..b, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun _ ↦ s
  let v1 : ℝ → ℝ := fun β ↦ if s < β then β else s
  let u2 : ℝ → ℝ := fun θ ↦ if s < θ then θ else b
  let v2 : ℝ → ℝ := fun _ ↦ b
  rw [fubini_outer_right hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in s..β, K1 (s, β) (K2 (β, θ) (xf θ)))
    measurable_const (Measurable.ite measurableSet_Ioi measurable_id measurable_const)
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun β hβ ↦ by by_cases h : s < β <;>
      simp [v1, h, Set.Ioo_subset_Icc_self hβ, Set.Ioo_subset_Icc_self hs])
    (fun β _ ↦ by by_cases h : s < β <;> simp [u1, v1, h]; linarith)
    (fun θ hθ ↦ by by_cases h : s < θ <;> simp [u2, h, Set.Ioo_subset_Icc_self hθ, hab.le])
    (fun _ _ ↦ ⟨hab.le, le_rfl⟩)
    (fun θ hθ ↦ by by_cases h : s < θ <;> simp [u2, v2, h, hθ.2.le])
    (fun _ hβ _ _ ↦ region_upper_triangle_iff hβ.2)
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.2.le])
    (fun β hβ ↦ by simp [u1, v1, hβ.1])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_right_congr hab hs
    (fun θ hgt ↦ by simp [u2, v2, hgt]) (fun θ hle ↦ by simp [u2, v2, hle])

private lemma fubini_upper_upper {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (K1 : IntervalLinfty2 a b p r) (K2 : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hK1s_meas : AEStronglyMeasurable (fun β ↦ K1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hK1s : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖K1 (s, β)‖ ≤ ‖K1‖) :
    (∫ β in s..b, ∫ θ in β..b, K1 (s, β) (K2 (β, θ) (xf θ))) =
      ∫ θ in s..b, (∫ β in s..θ, (K1 (s, β)).comp (K2 (β, θ))) (xf θ) := by
  let u1 : ℝ → ℝ := fun β ↦ if s < β then β else b
  let v1 : ℝ → ℝ := fun _ ↦ b
  let u2 : ℝ → ℝ := fun _ ↦ s
  let v2 : ℝ → ℝ := fun θ ↦ if s < θ then θ else s
  rw [fubini_outer_right hab K1 K2 xf hs u1 v1 u2 v2
    (fun β ↦ ∫ θ in β..b, K1 (s, β) (K2 (β, θ) (xf θ)))
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const) measurable_const
    (fun β hβ ↦ by by_cases h : s < β <;> simp [u1, h, Set.Ioo_subset_Icc_self hβ, hab.le])
    (fun _ _ ↦ ⟨hab.le, le_rfl⟩)
    (fun β hβ ↦ by by_cases h : s < β <;> simp [u1, v1, h, hβ.2.le])
    (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
    (fun θ hθ ↦ by by_cases h : s < θ <;>
      simp [v2, h, Set.Ioo_subset_Icc_self hθ, Set.Ioo_subset_Icc_self hs])
    (fun θ _ ↦ by by_cases h : s < θ <;> simp [u2, v2, h]; linarith)
    (fun _ _ _ hθ ↦ (region_upper_triangle_iff hθ.2).symm)
    (fun β hβ ↦ by simp [u1, v1, not_lt.mpr hβ.2.le])
    (fun β hβ ↦ by simp [u1, v1, hβ.1])
    hK1s_meas hK1s]
  exact integral_Ioo_ite_right_congr hab hs
    (fun θ hgt ↦ by simp [u2, v2, hgt]) (fun θ hle ↦ by simp [u2, v2, hle])

/-! ### Generator composition $\mathcal{P}_{\{A_i\}} \circ \mathcal{R}_D = \mathcal{A}$ -/

private lemma intervalIntegrable_kernel_mul_L2_sub {a b c d : ℝ} (_hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {p q : ℕ}
    (K : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (C : ℝ)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Set.Ioo a b)))
    (hK_bdd : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K θ‖ ≤ C)
    (xf : IntervalL2 a b q) :
    IntervalIntegrable (fun θ ↦ K θ (xf θ)) volume c d := by
  have hsub : Set.Ioo c d ⊆ Set.Ioo a b := fun θ hθ ↦
    ⟨lt_of_le_of_lt hac hθ.1, lt_of_lt_of_le hθ.2 hdb⟩
  have hmeas : AEStronglyMeasurable (fun θ ↦ K θ (xf θ)) (volume.restrict (Set.Ioo c d)) :=
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hK_meas.prodMk (Lp.aestronglyMeasurable xf))).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hdom : IntegrableOn (fun θ ↦ C * ‖xf θ‖) (Set.Ioo c d) volume :=
    MeasureTheory.IntegrableOn.mono_set ((IntervalL2.integrableOn_Ioo xf).norm.const_mul C) hsub
  have hion : IntegrableOn (fun θ ↦ K θ (xf θ)) (Set.Ioo c d) volume := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hK_bdd] with θ hθ
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr hion

private lemma intervalIntegrable_kernel_congr_L2 {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {p r : ℕ}
    (A : IntervalLinfty2 a b p r) {s : ℝ}
    (hA_meas : AEStronglyMeasurable (fun β ↦ A (s, β)) (volume.restrict (Set.Ioo a b)))
    (hA_norm : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖A (s, β)‖ ≤ ‖A‖)
    (f : ℝ → EuclideanSpace ℝ (Fin r)) (g : IntervalL2 a b r)
    (hfg : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b → f β = g β) :
    IntervalIntegrable (fun β ↦ A (s, β) (f β)) volume c d := by
  have hne_d : ∀ᵐ β ∂volume, β ≠ d := by rw [ae_iff]; simp
  refine (intervalIntegrable_kernel_mul_L2_sub hab hac hcd hdb
    (fun β ↦ A (s, β)) ‖A‖ hA_meas hA_norm g).congr_ae ?_
  rw [Set.uIoc_of_le hcd]
  change ∀ᵐ β ∂volume.restrict (Set.Ioc c d), _
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hfg, hne_d] with β hβ hne hmem
  rw [hβ ⟨lt_of_le_of_lt hac hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) hdb⟩]

private lemma kernelComp_term1_eq {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (A1 : IntervalLinfty2 a b p r) (U1 : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (RD1 RD2 : IntervalLinfty2 a b r q) (xf : IntervalL2 a b q) (rd_xf : IntervalL2 a b r)
    (hRD_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      rd_xf β = (IntervalLinfty.const a b U1 β) (xf β) +
        (∫ θ in a..β, RD1 (β, θ) (xf θ)) + ∫ θ in β..b, RD2 (β, θ) (xf θ))
    (hU1_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (IntervalLinfty.const a b U1 : ℝ → _) β = Function.const ℝ U1 β)
    (hU1xf_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ((IntervalLinfty.mulCLM (IntervalLinfty.const a b U1) xf : ℝ → _) β) =
        (IntervalLinfty.const a b U1 β) (xf β))
    (hvLower_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (volterraLowerCLM RD1 xf : ℝ → _) β = ∫ θ in a..β, RD1 (β, θ) (xf θ))
    (hvUpper_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (volterraUpperCLM RD2 xf : ℝ → _) β = ∫ θ in β..b, RD2 (β, θ) (xf θ))
    (hRD1_meas_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      AEStronglyMeasurable (fun θ ↦ RD1 (β, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD1_norm_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD1 (β, θ)‖ ≤ ‖RD1‖)
    (hRD2_meas_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      AEStronglyMeasurable (fun θ ↦ RD2 (β, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD2_norm_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD2 (β, θ)‖ ≤ ‖RD2‖)
    {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hA1_meas : AEStronglyMeasurable (fun β ↦ A1 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hA1_norm : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖A1 (s, β)‖ ≤ ‖A1‖) :
    (∫ β in a..s, A1 (s, β) (rd_xf β)) =
      (∫ θ in a..s, (A1 (s, θ)).comp U1 (xf θ)) +
      (∫ θ in a..s, (∫ β in a..θ, (A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) +
      (∫ θ in a..s, (∫ β in θ..s, (A1 (s, β)).comp (RD1 (β, θ))) (xf θ)) +
      (∫ θ in s..b, (∫ β in a..s, (A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) := by
  have hs_ae : ∀ᵐ β ∂volume, β ≠ s := by rw [ae_iff]; simp
  have hcongr_as : (∫ β in a..s, A1 (s, β) (rd_xf β)) =
      ∫ β in a..s, (A1 (s, β) (U1 (xf β)) +
        A1 (s, β) (∫ θ in a..β, RD1 (β, θ) (xf θ)) +
        A1 (s, β) (∫ θ in β..b, RD2 (β, θ) (xf θ))) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hRD_eval', hU1_eval', hs_ae] with β hRDβ hU1β hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨hβ.1, lt_trans (lt_of_le_of_ne hβ.2 hne) hs.2⟩
    rw [hRDβ hβ_ab, hU1β hβ_ab, Function.const_apply, map_add, map_add]
  have hint1 := intervalIntegrable_kernel_congr_L2 hab le_rfl hs.1.le hs.2.le A1 hA1_meas hA1_norm
    (fun β ↦ U1 (xf β)) (IntervalLinfty.mulCLM (IntervalLinfty.const a b U1) xf) (by
      filter_upwards [hU1xf_eval', hU1_eval'] with β hm hu hβ_ab
      rw [hm hβ_ab, hu hβ_ab, Function.const_apply])
  have hint2 := intervalIntegrable_kernel_congr_L2 hab le_rfl hs.1.le hs.2.le A1 hA1_meas hA1_norm
    (fun β ↦ ∫ θ in a..β, RD1 (β, θ) (xf θ)) (volterraLowerCLM RD1 xf) (by
      filter_upwards [hvLower_eval'] with β hv hβ; rw [hv hβ])
  have hint3 := intervalIntegrable_kernel_congr_L2 hab le_rfl hs.1.le hs.2.le A1 hA1_meas hA1_norm
    (fun β ↦ ∫ θ in β..b, RD2 (β, θ) (xf θ)) (volterraUpperCLM RD2 xf) (by
      filter_upwards [hvUpper_eval'] with β hv hβ; rw [hv hβ])
  rw [hcongr_as, intervalIntegral.integral_add (a := a) (b := s) (hint1.add hint2) hint3,
    intervalIntegral.integral_add (a := a) (b := s) hint1 hint2]
  have hcomm1 : (∫ β in a..s, A1 (s, β) (∫ θ in a..β, RD1 (β, θ) (xf θ))) =
      ∫ β in a..s, ∫ θ in a..β, A1 (s, β) (RD1 (β, θ) (xf θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hRD1_meas_all, hRD1_norm_all, hs_ae] with β hmeas hnorm hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨hβ.1, lt_trans (lt_of_le_of_ne hβ.2 hne) hs.2⟩
    exact ((A1 (s, β)).intervalIntegral_comp_comm
      (intervalIntegrable_kernel_mul_L2_sub hab le_rfl hβ_ab.1.le hβ_ab.2.le
        (fun θ ↦ RD1 (β, θ)) ‖RD1‖ (hmeas hβ_ab) (hnorm hβ_ab) xf)).symm
  have hcomm2 : (∫ β in a..s, A1 (s, β) (∫ θ in β..b, RD2 (β, θ) (xf θ))) =
      (∫ β in a..s, ∫ θ in β..s, A1 (s, β) (RD2 (β, θ) (xf θ))) +
      ∫ β in a..s, ∫ θ in s..b, A1 (s, β) (RD2 (β, θ) (xf θ)) := by
    have hint_a : IntervalIntegrable
        (fun β ↦ ∫ θ in β..s, A1 (s, β) (RD2 (β, θ) (xf θ))) volume a s := by
      let u1' : ℝ → ℝ := fun β ↦ if β < s then β else s
      have h_all := integrable_inner_volterra_le hab A1 RD2 xf u1' (fun _ ↦ s)
        (Measurable.ite measurableSet_Iio measurable_id measurable_const) measurable_const
        (fun β hβ ↦ by
          dsimp [u1']; by_cases hlt : β < s
          · simp [hlt, Set.Ioo_subset_Icc_self hβ]
          · simp [hlt, Set.Ioo_subset_Icc_self hs])
        (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
        (fun β _ ↦ by
          dsimp [u1']; by_cases hlt : β < s
          · simp [hlt, hlt.le]
          · simp [hlt])
        hA1_meas hA1_norm
      refine (h_all.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le)).congr_ae ?_
      rw [Set.uIoc_of_le hs.1.le]
      change ∀ᵐ β ∂volume.restrict (Set.Ioc a s), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with β hβ
      by_cases hlt : β < s
      · simp [u1', hlt]
      · have heq : β = s := le_antisymm hβ.2 (not_lt.mp hlt)
        subst heq; simp [u1']
    have hint_b : IntervalIntegrable
        (fun β ↦ ∫ θ in s..b, A1 (s, β) (RD2 (β, θ) (xf θ))) volume a s := by
      let v1' : ℝ → ℝ := fun β ↦ if β < s then b else s
      have h_all := integrable_inner_volterra_le hab A1 RD2 xf (fun _ ↦ s) v1'
        measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
        (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
        (fun β _ ↦ by
          dsimp [v1']; by_cases hlt : β < s
          · simp [hlt, hab.le]
          · simp [hlt, Set.Ioo_subset_Icc_self hs])
        (fun β _ ↦ by
          dsimp [v1']; by_cases hlt : β < s
          · simp [hlt, hs.2.le]
          · simp [hlt])
        hA1_meas hA1_norm
      refine (h_all.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le)).congr_ae ?_
      rw [Set.uIoc_of_le hs.1.le]
      change ∀ᵐ β ∂volume.restrict (Set.Ioc a s), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hs_ae] with β hne hβ
      simp [v1', lt_of_le_of_ne hβ.2 hne]
    rw [← intervalIntegral.integral_add (a := a) (b := s) hint_a hint_b]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hRD2_meas_all, hRD2_norm_all, hs_ae] with β hmeas hnorm hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨hβ.1, lt_trans (lt_of_le_of_ne hβ.2 hne) hs.2⟩
    have hi1 := intervalIntegrable_kernel_mul_L2_sub hab hβ_ab.1.le hβ.2 hs.2.le
      (fun θ ↦ RD2 (β, θ)) ‖RD2‖ (hmeas hβ_ab) (hnorm hβ_ab) xf
    have hi2 := intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hs.2.le le_rfl
      (fun θ ↦ RD2 (β, θ)) ‖RD2‖ (hmeas hβ_ab) (hnorm hβ_ab) xf
    rw [intervalIntegral_eq_add_split hβ.2 hs.2.le (hi1.trans hi2), map_add,
      (A1 (s, β)).intervalIntegral_comp_comm hi1,
      (A1 (s, β)).intervalIntegral_comp_comm hi2]
  rw [hcomm1, hcomm2,
    fubini_lower_lower hab A1 RD1 xf hs hA1_meas hA1_norm,
    fubini_lower_upper_lt hab A1 RD2 xf hs hA1_meas hA1_norm,
    fubini_lower_upper_gt hab A1 RD2 xf hs hA1_meas hA1_norm]
  simp only [ContinuousLinearMap.comp_apply]
  abel

private lemma kernelComp_term2_eq {a b : ℝ} (hab : a < b) {p r q : ℕ}
    (A2 : IntervalLinfty2 a b p r) (U1 : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (RD1 RD2 : IntervalLinfty2 a b r q) (xf : IntervalL2 a b q) (rd_xf : IntervalL2 a b r)
    (hRD_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      rd_xf β = (IntervalLinfty.const a b U1 β) (xf β) +
        (∫ θ in a..β, RD1 (β, θ) (xf θ)) + ∫ θ in β..b, RD2 (β, θ) (xf θ))
    (hU1_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (IntervalLinfty.const a b U1 : ℝ → _) β = Function.const ℝ U1 β)
    (hU1xf_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ((IntervalLinfty.mulCLM (IntervalLinfty.const a b U1) xf : ℝ → _) β) =
        (IntervalLinfty.const a b U1 β) (xf β))
    (hvLower_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (volterraLowerCLM RD1 xf : ℝ → _) β = ∫ θ in a..β, RD1 (β, θ) (xf θ))
    (hvUpper_eval' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      (volterraUpperCLM RD2 xf : ℝ → _) β = ∫ θ in β..b, RD2 (β, θ) (xf θ))
    (hRD1_meas_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      AEStronglyMeasurable (fun θ ↦ RD1 (β, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD1_norm_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD1 (β, θ)‖ ≤ ‖RD1‖)
    (hRD2_meas_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      AEStronglyMeasurable (fun θ ↦ RD2 (β, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD2_norm_all : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD2 (β, θ)‖ ≤ ‖RD2‖)
    {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hA2_meas : AEStronglyMeasurable (fun β ↦ A2 (s, β)) (volume.restrict (Set.Ioo a b)))
    (hA2_norm : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖A2 (s, β)‖ ≤ ‖A2‖) :
    (∫ β in s..b, A2 (s, β) (rd_xf β)) =
      (∫ θ in s..b, (A2 (s, θ)).comp U1 (xf θ)) +
      (∫ θ in a..s, (∫ β in s..b, (A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) +
      (∫ θ in s..b, (∫ β in θ..b, (A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) +
      (∫ θ in s..b, (∫ β in s..θ, (A2 (s, β)).comp (RD2 (β, θ))) (xf θ)) := by
  have hb_ae : ∀ᵐ β ∂volume, β ≠ b := by rw [ae_iff]; simp
  have hcongr_sb : (∫ β in s..b, A2 (s, β) (rd_xf β)) =
      ∫ β in s..b, (A2 (s, β) (U1 (xf β)) +
        A2 (s, β) (∫ θ in a..β, RD1 (β, θ) (xf θ)) +
        A2 (s, β) (∫ θ in β..b, RD2 (β, θ) (xf θ))) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hRD_eval', hU1_eval', hb_ae] with β hRDβ hU1β hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨lt_trans hs.1 hβ.1, lt_of_le_of_ne hβ.2 hne⟩
    rw [hRDβ hβ_ab, hU1β hβ_ab, Function.const_apply, map_add, map_add]
  have hint1 := intervalIntegrable_kernel_congr_L2 hab hs.1.le hs.2.le le_rfl A2 hA2_meas hA2_norm
    (fun β ↦ U1 (xf β)) (IntervalLinfty.mulCLM (IntervalLinfty.const a b U1) xf) (by
      filter_upwards [hU1xf_eval', hU1_eval'] with β hm hu hβ_ab
      rw [hm hβ_ab, hu hβ_ab, Function.const_apply])
  have hint2 := intervalIntegrable_kernel_congr_L2 hab hs.1.le hs.2.le le_rfl A2 hA2_meas hA2_norm
    (fun β ↦ ∫ θ in a..β, RD1 (β, θ) (xf θ)) (volterraLowerCLM RD1 xf) (by
      filter_upwards [hvLower_eval'] with β hv hβ; rw [hv hβ])
  have hint3 := intervalIntegrable_kernel_congr_L2 hab hs.1.le hs.2.le le_rfl A2 hA2_meas hA2_norm
    (fun β ↦ ∫ θ in β..b, RD2 (β, θ) (xf θ)) (volterraUpperCLM RD2 xf) (by
      filter_upwards [hvUpper_eval'] with β hv hβ; rw [hv hβ])
  rw [hcongr_sb, intervalIntegral.integral_add (a := s) (b := b) (hint1.add hint2) hint3,
    intervalIntegral.integral_add (a := s) (b := b) hint1 hint2]
  have hcomm1 : (∫ β in s..b, A2 (s, β) (∫ θ in a..β, RD1 (β, θ) (xf θ))) =
      (∫ β in s..b, ∫ θ in a..s, A2 (s, β) (RD1 (β, θ) (xf θ))) +
      ∫ β in s..b, ∫ θ in s..β, A2 (s, β) (RD1 (β, θ) (xf θ)) := by
    have hint_a : IntervalIntegrable
        (fun β ↦ ∫ θ in a..s, A2 (s, β) (RD1 (β, θ) (xf θ))) volume s b := by
      let v1' : ℝ → ℝ := fun β ↦ if s < β then s else a
      have h_all := integrable_inner_volterra_le hab A2 RD1 xf (fun _ ↦ a) v1'
        measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
        (fun _ _ ↦ ⟨le_rfl, hab.le⟩)
        (fun β _ ↦ by
          dsimp [v1']; by_cases hlt : s < β
          · simp [hlt, Set.Ioo_subset_Icc_self hs]
          · simp [hlt, hab.le])
        (fun β _ ↦ by
          dsimp [v1']; by_cases hlt : s < β
          · simp [hlt, hs.1.le]
          · simp [hlt])
        hA2_meas hA2_norm
      refine (h_all.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.2.le]
        exact Set.Icc_subset_Icc hs.1.le le_rfl)).congr_ae ?_
      rw [Set.uIoc_of_le hs.2.le]
      change ∀ᵐ β ∂volume.restrict (Set.Ioc s b), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with β hβ
      simp [v1', hβ.1]
    have hint_b : IntervalIntegrable
        (fun β ↦ ∫ θ in s..β, A2 (s, β) (RD1 (β, θ) (xf θ))) volume s b := by
      let v1' : ℝ → ℝ := fun β ↦ if s < β then β else s
      have h_all := integrable_inner_volterra_le hab A2 RD1 xf (fun _ ↦ s) v1'
        measurable_const (Measurable.ite measurableSet_Ioi measurable_id measurable_const)
        (fun _ _ ↦ Set.Ioo_subset_Icc_self hs)
        (fun β hβ ↦ by
          dsimp [v1']; by_cases hlt : s < β
          · simp [hlt, Set.Ioo_subset_Icc_self hβ]
          · simp [hlt, Set.Ioo_subset_Icc_self hs])
        (fun β _ ↦ by
          dsimp [v1']; by_cases hlt : s < β
          · simp [hlt, hlt.le]
          · simp [hlt])
        hA2_meas hA2_norm
      refine (h_all.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.2.le]
        exact Set.Icc_subset_Icc hs.1.le le_rfl)).congr_ae ?_
      rw [Set.uIoc_of_le hs.2.le]
      change ∀ᵐ β ∂volume.restrict (Set.Ioc s b), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with β hβ
      simp [v1', hβ.1]
    rw [← intervalIntegral.integral_add (a := s) (b := b) hint_a hint_b]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hRD1_meas_all, hRD1_norm_all, hb_ae] with β hmeas hnorm hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨lt_trans hs.1 hβ.1, lt_of_le_of_ne hβ.2 hne⟩
    have hi1 := intervalIntegrable_kernel_mul_L2_sub hab le_rfl hs.1.le hs.2.le
      (fun θ ↦ RD1 (β, θ)) ‖RD1‖ (hmeas hβ_ab) (hnorm hβ_ab) xf
    have hi2 := intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hβ.1.le hβ_ab.2.le
      (fun θ ↦ RD1 (β, θ)) ‖RD1‖ (hmeas hβ_ab) (hnorm hβ_ab) xf
    rw [intervalIntegral_eq_add_split hs.1.le hβ.1.le (hi1.trans hi2), map_add,
      (A2 (s, β)).intervalIntegral_comp_comm hi1,
      (A2 (s, β)).intervalIntegral_comp_comm hi2]
  have hcomm2 : (∫ β in s..b, A2 (s, β) (∫ θ in β..b, RD2 (β, θ) (xf θ))) =
      ∫ β in s..b, ∫ θ in β..b, A2 (s, β) (RD2 (β, θ) (xf θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hRD2_meas_all, hRD2_norm_all, hb_ae] with β hmeas hnorm hne hβ
    have hβ_ab : β ∈ Set.Ioo a b := ⟨lt_trans hs.1 hβ.1, lt_of_le_of_ne hβ.2 hne⟩
    exact ((A2 (s, β)).intervalIntegral_comp_comm
      (intervalIntegrable_kernel_mul_L2_sub hab hβ_ab.1.le hβ_ab.2.le le_rfl
        (fun θ ↦ RD2 (β, θ)) ‖RD2‖ (hmeas hβ_ab) (hnorm hβ_ab) xf)).symm
  rw [hcomm1, hcomm2,
    fubini_upper_lower_lt hab A2 RD1 xf hs hA2_meas hA2_norm,
    fubini_upper_lower_gt hab A2 RD1 xf hs hA2_meas hA2_norm,
    fubini_upper_upper hab A2 RD2 xf hs hA2_meas hA2_norm]
  simp only [ContinuousLinearMap.comp_apply]
  abel

private lemma intervalIntegrable_mulLinftyLeft2_sub {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {p r q : ℕ}
    (A0 : IntervalLinfty a b p r) (R : IntervalLinfty2 a b r q)
    (xf : IntervalL2 a b q) {s : ℝ}
    (hRs_meas : AEStronglyMeasurable (fun θ ↦ R (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hRs_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖R (s, θ)‖ ≤ ‖R‖)
    (hA0R : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinftyLeft2 A0 R (s, θ) = (A0 s).comp (R (s, θ))) :
    IntervalIntegrable (fun θ ↦ mulLinftyLeft2 A0 R (s, θ) (xf θ)) volume c d := by
  have hne_d : ∀ᵐ θ ∂volume, θ ≠ d := by rw [ae_iff]; simp
  exact (intervalIntegrable_kernel_mul_L2_sub hab hac hcd hdb
    (fun θ ↦ (A0 s).comp (R (s, θ))) (‖A0 s‖ * ‖R‖)
    (isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hRs_meas))
    (by
      filter_upwards [hRs_norm] with θ hθ
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))) xf).congr_ae (by
    rw [Set.uIoc_of_le hcd]
    change ∀ᵐ θ ∂volume.restrict (Set.Ioc c d), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hA0R, hne_d] with θ hθ hne hmem
    rw [hθ ⟨lt_of_le_of_lt hac hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) hdb⟩])

private lemma intervalIntegrable_mulLinfty2ConstRight_sub {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {p r q : ℕ}
    (A : IntervalLinfty2 a b p r)
    (U : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (xf : IntervalL2 a b q) {s : ℝ}
    (hA_meas : AEStronglyMeasurable (fun θ ↦ A (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hA_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖A (s, θ)‖ ≤ ‖A‖)
    (hAU : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinfty2ConstRight A U (s, θ) = (A (s, θ)).comp U) :
    IntervalIntegrable (fun θ ↦ mulLinfty2ConstRight A U (s, θ) (xf θ)) volume c d := by
  have hne_d : ∀ᵐ θ ∂volume, θ ≠ d := by rw [ae_iff]; simp
  exact (intervalIntegrable_kernel_mul_L2_sub hab hac hcd hdb
    (fun θ ↦ (A (s, θ)).comp U) (‖A‖ * ‖U‖)
    (isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      (hA_meas.prodMk aestronglyMeasurable_const))
    (by
      filter_upwards [hA_norm] with θ hθ
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))) xf).congr_ae (by
    rw [Set.uIoc_of_le hcd]
    change ∀ᵐ θ ∂volume.restrict (Set.Ioc c d), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hAU, hne_d] with θ hθ hne hmem
    rw [hθ ⟨lt_of_le_of_lt hac hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) hdb⟩])

private lemma coeFn_eq_kernelIteratedIntegralRaw {a b : ℝ} {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ) (hu_meas : Measurable (Function.uncurry u))
    (hv_meas : Measurable (Function.uncurry v))
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u s θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v s θ ∈ Set.Icc a b)
    (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q)
    {K : IntervalLinfty2 a b p q}
    (hK : K = kernelIteratedIntegral a b u v hu_meas hv_meas hu_mem hv_mem A R) :
    (K : ℝ × ℝ → _) =ᵐ[(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      kernelIteratedIntegralRaw a b u v A R := by
  rw [hK]
  exact coeFn_kernelIteratedIntegral a b u v hu_meas hv_meas hu_mem hv_mem A R

private lemma kernelComp_has_eq {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (RD1 RD2 : IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂))
    (K1_1 K1_2 K1_3 : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂))
    (hRD1s_meas : AEStronglyMeasurable (fun θ ↦ RD1 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD1s_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD1 (s, θ)‖ ≤ ‖RD1‖)
    (hA1_meas : AEStronglyMeasurable (fun θ ↦ Gp.A1 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hA1_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖Gp.A1 (s, θ)‖ ≤ ‖Gp.A1‖)
    (hK11_meas : AEStronglyMeasurable (fun θ ↦ K1_1 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK11_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K1_1 (s, θ)‖ ≤ ‖K1_1‖)
    (hK12_meas : AEStronglyMeasurable (fun θ ↦ K1_2 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK12_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K1_2 (s, θ)‖ ≤ ‖K1_2‖)
    (hK13_meas : AEStronglyMeasurable (fun θ ↦ K1_3 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK13_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K1_3 (s, θ)‖ ≤ ‖K1_3‖)
    (hA0RD1' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinftyLeft2 Gp.A0 RD1 (s, θ) = (Gp.A0 s).comp (RD1 (s, θ)))
    (hA1U1' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinfty2ConstRight Gp.A1 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (s, θ) =
        (Gp.A1 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
    (hK11' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K1_1 (s, θ) = kernelIteratedIntegralRaw a b (fun _ _ ↦ a) (fun _ θ ↦ θ) Gp.A1 RD2 (s, θ))
    (hK12' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K1_2 (s, θ) = kernelIteratedIntegralRaw a b (fun _ θ ↦ θ) (fun s' _ ↦ s') Gp.A1 RD1 (s, θ))
    (hK13' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K1_3 (s, θ) = kernelIteratedIntegralRaw a b (fun s' _ ↦ s') (fun _ _ ↦ b) Gp.A2 RD1 (s, θ))
    (hsum1 : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      piAKernel1 a b Gb Gp (s, θ) =
        mulLinftyLeft2 Gp.A0 RD1 (s, θ) +
          mulLinfty2ConstRight Gp.A1 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (s, θ) +
          K1_1 (s, θ) + K1_2 (s, θ) + K1_3 (s, θ)) :
    (∫ θ in a..s, (Gp.A0 s).comp (RD1 (s, θ)) (xf θ)) +
      ((∫ θ in a..s,
          (Gp.A1 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ)) +
        (∫ θ in a..s, (∫ β in a..θ, (Gp.A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) +
        (∫ θ in a..s, (∫ β in θ..s, (Gp.A1 (s, β)).comp (RD1 (β, θ))) (xf θ))) +
      (∫ θ in a..s, (∫ β in s..b, (Gp.A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) =
      ∫ θ in a..s, piAKernel1 a b Gb Gp (s, θ) (xf θ) := by
  have hs_ae : ∀ᵐ θ ∂volume, θ ≠ s := by rw [ae_iff]; simp
  have heq_0 : (∫ θ in a..s, (Gp.A0 s).comp (RD1 (s, θ)) (xf θ)) =
      ∫ θ in a..s, mulLinftyLeft2 Gp.A0 RD1 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hA0RD1', hs_ae] with θ hθ hne hmem
    rw [hθ ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩]
  have heq_1 : (∫ θ in a..s,
      (Gp.A1 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ)) =
      ∫ θ in a..s,
        mulLinfty2ConstRight Gp.A1 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂))
          (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hA1U1', hs_ae] with θ hθ hne hmem
    rw [hθ ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩]
  have heq_2 : (∫ θ in a..s, (∫ β in a..θ, (Gp.A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) =
      ∫ θ in a..s, K1_1 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hK11', hs_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A1 RD2 hs hθ_ab le_rfl hmem.1.le
      hθ_ab.2.le]
  have heq_3 : (∫ θ in a..s, (∫ β in θ..s, (Gp.A1 (s, β)).comp (RD1 (β, θ))) (xf θ)) =
      ∫ θ in a..s, K1_2 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hK12', hs_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A1 RD1 hs hθ_ab hθ_ab.1.le hmem.2
      hs.2.le]
  have heq_4 : (∫ θ in a..s, (∫ β in s..b, (Gp.A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) =
      ∫ θ in a..s, K1_3 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [hK13', hs_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A2 RD1 hs hθ_ab hs.1.le hs.2.le le_rfl]
  have hi_0 := intervalIntegrable_mulLinftyLeft2_sub hab le_rfl hs.1.le hs.2.le
    Gp.A0 RD1 xf hRD1s_meas hRD1s_norm hA0RD1'
  have hi_1 := intervalIntegrable_mulLinfty2ConstRight_sub hab le_rfl hs.1.le hs.2.le
    Gp.A1 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) xf hA1_meas hA1_norm hA1U1'
  have hi_2 := intervalIntegrable_kernel_mul_L2_sub hab le_rfl hs.1.le hs.2.le
    (fun θ ↦ K1_1 (s, θ)) ‖K1_1‖ hK11_meas hK11_norm xf
  have hi_3 := intervalIntegrable_kernel_mul_L2_sub hab le_rfl hs.1.le hs.2.le
    (fun θ ↦ K1_2 (s, θ)) ‖K1_2‖ hK12_meas hK12_norm xf
  have hi_4 := intervalIntegrable_kernel_mul_L2_sub hab le_rfl hs.1.le hs.2.le
    (fun θ ↦ K1_3 (s, θ)) ‖K1_3‖ hK13_meas hK13_norm xf
  rw [heq_0, heq_1, heq_2, heq_3, heq_4,
    ← intervalIntegral.integral_add (a := a) (b := s) hi_1 hi_2,
    ← intervalIntegral.integral_add (a := a) (b := s) (hi_1.add hi_2) hi_3,
    ← intervalIntegral.integral_add (a := a) (b := s) hi_0 ((hi_1.add hi_2).add hi_3),
    ← intervalIntegral.integral_add (a := a) (b := s)
      (hi_0.add ((hi_1.add hi_2).add hi_3)) hi_4]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hs.1.le]
  filter_upwards [hsum1, hs_ae] with θ hθ hne hmem
  rw [hθ ⟨hmem.1, lt_trans (lt_of_le_of_ne hmem.2 hne) hs.2⟩,
    add_apply, add_apply, add_apply, add_apply]
  abel

private lemma kernelComp_hsb_eq {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (RD1 RD2 : IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂))
    (K2_1 K2_2 K2_3 : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂))
    (hRD2s_meas : AEStronglyMeasurable (fun θ ↦ RD2 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hRD2s_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖RD2 (s, θ)‖ ≤ ‖RD2‖)
    (hA2_meas : AEStronglyMeasurable (fun θ ↦ Gp.A2 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hA2_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖Gp.A2 (s, θ)‖ ≤ ‖Gp.A2‖)
    (hK21_meas : AEStronglyMeasurable (fun θ ↦ K2_1 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK21_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K2_1 (s, θ)‖ ≤ ‖K2_1‖)
    (hK22_meas : AEStronglyMeasurable (fun θ ↦ K2_2 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK22_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K2_2 (s, θ)‖ ≤ ‖K2_2‖)
    (hK23_meas : AEStronglyMeasurable (fun θ ↦ K2_3 (s, θ)) (volume.restrict (Set.Ioo a b)))
    (hK23_norm : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), ‖K2_3 (s, θ)‖ ≤ ‖K2_3‖)
    (hA0RD2' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinftyLeft2 Gp.A0 RD2 (s, θ) = (Gp.A0 s).comp (RD2 (s, θ)))
    (hA2U1' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      mulLinfty2ConstRight Gp.A2 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (s, θ) =
        (Gp.A2 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
    (hK21' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K2_1 (s, θ) = kernelIteratedIntegralRaw a b (fun _ _ ↦ a) (fun s' _ ↦ s') Gp.A1 RD2 (s, θ))
    (hK22' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K2_2 (s, θ) = kernelIteratedIntegralRaw a b (fun s' _ ↦ s') (fun _ θ ↦ θ) Gp.A2 RD2 (s, θ))
    (hK23' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      K2_3 (s, θ) = kernelIteratedIntegralRaw a b (fun _ θ ↦ θ) (fun _ _ ↦ b) Gp.A2 RD1 (s, θ))
    (hsum2 : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      piAKernel2 a b Gb Gp (s, θ) =
        mulLinftyLeft2 Gp.A0 RD2 (s, θ) +
          mulLinfty2ConstRight Gp.A2 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (s, θ) +
          K2_1 (s, θ) + K2_2 (s, θ) + K2_3 (s, θ)) :
    (∫ θ in s..b, (Gp.A0 s).comp (RD2 (s, θ)) (xf θ)) +
      (∫ θ in s..b, (∫ β in a..s, (Gp.A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) +
      ((∫ θ in s..b,
          (Gp.A2 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ)) +
        (∫ θ in s..b, (∫ β in θ..b, (Gp.A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) +
        (∫ θ in s..b, (∫ β in s..θ, (Gp.A2 (s, β)).comp (RD2 (β, θ))) (xf θ))) =
      ∫ θ in s..b, piAKernel2 a b Gb Gp (s, θ) (xf θ) := by
  have hb_ae : ∀ᵐ θ ∂volume, θ ≠ b := by rw [ae_iff]; simp
  have heq_0 : (∫ θ in s..b, (Gp.A0 s).comp (RD2 (s, θ)) (xf θ)) =
      ∫ θ in s..b, mulLinftyLeft2 Gp.A0 RD2 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hA0RD2', hb_ae] with θ hθ hne hmem
    rw [hθ ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  have heq_1 : (∫ θ in s..b,
      (Gp.A2 (s, θ)).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ)) =
      ∫ θ in s..b,
        mulLinfty2ConstRight Gp.A2 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂))
          (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hA2U1', hb_ae] with θ hθ hne hmem
    rw [hθ ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  have heq_2 : (∫ θ in s..b, (∫ β in a..s, (Gp.A1 (s, β)).comp (RD2 (β, θ))) (xf θ)) =
      ∫ θ in s..b, K2_1 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hK21', hb_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A1 RD2 hs hθ_ab le_rfl hs.1.le hs.2.le]
  have heq_3 : (∫ θ in s..b, (∫ β in s..θ, (Gp.A2 (s, β)).comp (RD2 (β, θ))) (xf θ)) =
      ∫ θ in s..b, K2_2 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hK22', hb_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A2 RD2 hs hθ_ab hs.1.le hmem.1.le
      hθ_ab.2.le]
  have heq_4 : (∫ θ in s..b, (∫ β in θ..b, (Gp.A2 (s, β)).comp (RD1 (β, θ))) (xf θ)) =
      ∫ θ in s..b, K2_3 (s, θ) (xf θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.2.le]
    filter_upwards [hK23', hb_ae] with θ hθ hne hmem
    have hθ_ab : θ ∈ Set.Ioo a b := ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hθ hθ_ab, kernelIteratedIntegralRaw_eq_Ioo _ _ Gp.A2 RD1 hs hθ_ab hθ_ab.1.le hmem.2 le_rfl]
  have hi_0 := intervalIntegrable_mulLinftyLeft2_sub hab hs.1.le hs.2.le le_rfl
    Gp.A0 RD2 xf hRD2s_meas hRD2s_norm hA0RD2'
  have hi_1 := intervalIntegrable_mulLinfty2ConstRight_sub hab hs.1.le hs.2.le le_rfl
    Gp.A2 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) xf hA2_meas hA2_norm hA2U1'
  have hi_2 := intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hs.2.le le_rfl
    (fun θ ↦ K2_1 (s, θ)) ‖K2_1‖ hK21_meas hK21_norm xf
  have hi_3 := intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hs.2.le le_rfl
    (fun θ ↦ K2_2 (s, θ)) ‖K2_2‖ hK22_meas hK22_norm xf
  have hi_4 := intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hs.2.le le_rfl
    (fun θ ↦ K2_3 (s, θ)) ‖K2_3‖ hK23_meas hK23_norm xf
  rw [heq_0, heq_1, heq_2, heq_3, heq_4,
    ← intervalIntegral.integral_add (a := s) (b := b) hi_0 hi_2,
    ← intervalIntegral.integral_add (a := s) (b := b) hi_1 hi_4,
    ← intervalIntegral.integral_add (a := s) (b := b) (hi_1.add hi_4) hi_3,
    ← intervalIntegral.integral_add (a := s) (b := b)
      (hi_0.add hi_2) ((hi_1.add hi_4).add hi_3)]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hs.2.le]
  filter_upwards [hsum2, hb_ae] with θ hθ hne hmem
  rw [hθ ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩,
    add_apply, add_apply, add_apply, add_apply]
  abel

/-- Generator composition identity:
$$\mathcal{P}_{\{A_0, A_1, A_2\}}(\mathcal{R}_D \hat{\mathbf{x}}) = \mathcal{A}\hat{\mathbf{x}}$$
for every $\hat{\mathbf{x}} \in L_2^{n_{\mathbf{x}}}[a, b]$. -/
theorem threePIOp_comp_rdOp_eq_piAOp (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    threePIOp Gp.A0 Gp.A1 Gp.A2 (rdOp a b Gb xf) = piAOp a b Gb Gp xf := by
  let U1 := matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
  obtain ⟨RD1, hRD1_eq⟩ : ∃ R : IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      R = rdKernel1 a b Gb := ⟨_, rfl⟩
  obtain ⟨RD2, hRD2_eq⟩ : ∃ R : IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      R = rdKernel2 a b Gb := ⟨_, rfl⟩
  obtain ⟨K1_1, hK11_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun _ _ ↦ a) (fun _ θ ↦ θ) measurable_const measurable_snd
        (fun _ _θ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
        (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ) Gp.A1 RD2 := ⟨_, rfl⟩
  obtain ⟨K1_2, hK12_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s) measurable_snd measurable_fst
        (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
        (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs) Gp.A1 RD1 := ⟨_, rfl⟩
  obtain ⟨K1_3, hK13_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ _ ↦ b) measurable_fst measurable_const
        (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
        (fun _s _ hs _ ↦ ⟨le_trans hs.1.le hs.2.le, le_rfl⟩) Gp.A2 RD1 := ⟨_, rfl⟩
  obtain ⟨K2_1, hK21_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun _ _ ↦ a) (fun s _ ↦ s) measurable_const measurable_fst
        (fun _s _ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
        (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs) Gp.A1 RD2 := ⟨_, rfl⟩
  obtain ⟨K2_2, hK22_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ) measurable_fst measurable_snd
        (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
        (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ) Gp.A2 RD2 := ⟨_, rfl⟩
  obtain ⟨K2_3, hK23_eq⟩ : ∃ K : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂),
      K = kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun _ _ ↦ b) measurable_snd measurable_const
        (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
        (fun _ _θ _ hθ ↦ ⟨le_trans hθ.1.le hθ.2.le, le_rfl⟩) Gp.A2 RD1 := ⟨_, rfl⟩
  have hcoeK11 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A1 RD2 hK11_eq
  have hcoeK12 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A1 RD1 hK12_eq
  have hcoeK13 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A2 RD1 hK13_eq
  have hcoeK21 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A1 RD2 hK21_eq
  have hcoeK22 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A2 RD2 hK22_eq
  have hcoeK23 := coeFn_eq_kernelIteratedIntegralRaw _ _ _ _ _ _ Gp.A2 RD1 hK23_eq
  apply Lp.ext_iff.mpr
  have hL_eval := coeFn_threePIOp Gp.A0 Gp.A1 Gp.A2 (rdOp a b Gb xf)
  have hR_eval := coeFn_threePIOp (piAKernel0 a b Gp) (piAKernel1 a b Gb Gp)
    (piAKernel2 a b Gb Gp) xf
  have hRD_eval : (rdOp a b Gb xf : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ (IntervalLinfty.const a b U1 s) (xf s) +
        (∫ θ in a..s, RD1 (s, θ) (xf θ)) + ∫ θ in s..b, RD2 (s, θ) (xf θ) := by
    rw [rdOp_def, ← hRD1_eq, ← hRD2_eq]
    exact coeFn_threePIOp (IntervalLinfty.const a b U1) RD1 RD2 xf
  have hU1_eval := IntervalLinfty.coeFn_const a b U1
  have hAhat0_eval := coeFn_mulLinftyConstRight Gp.A0 U1
  have hAhat1_sum := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD1 + mulLinfty2ConstRight Gp.A1 U1 + K1_1 + K1_2) K1_3
  have hAhat1_sum1 := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD1 + mulLinfty2ConstRight Gp.A1 U1 + K1_1) K1_2
  have hAhat1_sum2 := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD1 + mulLinfty2ConstRight Gp.A1 U1) K1_1
  have hAhat1_sum3 := Lp.coeFn_add (mulLinftyLeft2 Gp.A0 RD1) (mulLinfty2ConstRight Gp.A1 U1)
  have hAhat2_sum := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD2 + mulLinfty2ConstRight Gp.A2 U1 + K2_1 + K2_2) K2_3
  have hAhat2_sum1 := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD2 + mulLinfty2ConstRight Gp.A2 U1 + K2_1) K2_2
  have hAhat2_sum2 := Lp.coeFn_add
    (mulLinftyLeft2 Gp.A0 RD2 + mulLinfty2ConstRight Gp.A2 U1) K2_1
  have hAhat2_sum3 := Lp.coeFn_add (mulLinftyLeft2 Gp.A0 RD2) (mulLinfty2ConstRight Gp.A2 U1)
  filter_upwards [hL_eval, hR_eval, hRD_eval, hU1_eval, hAhat0_eval,
    slice_ae_norm_le_param Gp.A1, slice_ae_norm_le_param Gp.A2,
    (Lp.aestronglyMeasurable Gp.A1).prodMk_left, (Lp.aestronglyMeasurable Gp.A2).prodMk_left,
    (Lp.aestronglyMeasurable RD1).prodMk_left, (Lp.aestronglyMeasurable RD2).prodMk_left,
    (Lp.aestronglyMeasurable K1_1).prodMk_left, (Lp.aestronglyMeasurable K1_2).prodMk_left,
    (Lp.aestronglyMeasurable K1_3).prodMk_left, (Lp.aestronglyMeasurable K2_1).prodMk_left,
    (Lp.aestronglyMeasurable K2_2).prodMk_left, (Lp.aestronglyMeasurable K2_3).prodMk_left,
    slice_ae_norm_le_param RD1, slice_ae_norm_le_param RD2,
    slice_ae_norm_le_param K1_1, slice_ae_norm_le_param K1_2, slice_ae_norm_le_param K1_3,
    slice_ae_norm_le_param K2_1, slice_ae_norm_le_param K2_2, slice_ae_norm_le_param K2_3,
    Measure.ae_ae_of_ae_prod hAhat1_sum, Measure.ae_ae_of_ae_prod hAhat1_sum1,
    Measure.ae_ae_of_ae_prod hAhat1_sum2, Measure.ae_ae_of_ae_prod hAhat1_sum3,
    Measure.ae_ae_of_ae_prod (coeFn_mulLinftyLeft2 Gp.A0 RD1),
    Measure.ae_ae_of_ae_prod (coeFn_mulLinfty2ConstRight Gp.A1 U1),
    Measure.ae_ae_of_ae_prod hcoeK11, Measure.ae_ae_of_ae_prod hcoeK12,
    Measure.ae_ae_of_ae_prod hcoeK13,
    Measure.ae_ae_of_ae_prod hAhat2_sum, Measure.ae_ae_of_ae_prod hAhat2_sum1,
    Measure.ae_ae_of_ae_prod hAhat2_sum2, Measure.ae_ae_of_ae_prod hAhat2_sum3,
    Measure.ae_ae_of_ae_prod (coeFn_mulLinftyLeft2 Gp.A0 RD2),
    Measure.ae_ae_of_ae_prod (coeFn_mulLinfty2ConstRight Gp.A2 U1),
    Measure.ae_ae_of_ae_prod hcoeK21, Measure.ae_ae_of_ae_prod hcoeK22,
    Measure.ae_ae_of_ae_prod hcoeK23,
    ae_restrict_mem measurableSet_Ioo] with
    s hLs hRs hRDs hU1s hA0s hA1_norm hA2_norm hA1_meas hA2_meas hRD1s_meas hRD2s_meas
    hK11_meas hK12_meas hK13_meas hK21_meas hK22_meas hK23_meas
    hRD1s_norm hRD2s_norm hK11_norm hK12_norm hK13_norm hK21_norm hK22_norm hK23_norm
    h1s1 h1s2 h1s3 h1s4 hA0RD1 hA1U1 hK11 hK12 hK13
    h2s1 h2s2 h2s3 h2s4 hA0RD2 hA2U1 hK21 hK22 hK23 hs
  rw [hLs, piAOp_def, hRs, piAKernel0_def, hA0s, hRDs, hU1s,
    Function.const_apply, map_add, map_add, ContinuousLinearMap.comp_apply]
  have hRD_eval' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hRD_eval
  have hU1_eval' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hU1_eval
  have hU1xf_eval' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (IntervalLinfty.coeFn_mulCLM (IntervalLinfty.const a b U1) xf)
  have hvLower_eval' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (coeFn_volterraLowerCLM RD1 xf)
  have hvUpper_eval' := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (coeFn_volterraUpperCLM RD2 xf)
  have hRD1_meas_all := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (Lp.aestronglyMeasurable RD1).prodMk_left
  have hRD1_norm_all := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (slice_ae_norm_le_param RD1)
  have hRD2_meas_all := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (Lp.aestronglyMeasurable RD2).prodMk_left
  have hRD2_norm_all := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp
    (slice_ae_norm_le_param RD2)
  have hterm1 := kernelComp_term1_eq hab Gp.A1 U1 RD1 RD2 xf (rdOp a b Gb xf)
    hRD_eval' hU1_eval' hU1xf_eval' hvLower_eval' hvUpper_eval'
    hRD1_meas_all hRD1_norm_all hRD2_meas_all hRD2_norm_all hs hA1_meas hA1_norm
  have hterm2 := kernelComp_term2_eq hab Gp.A2 U1 RD1 RD2 xf (rdOp a b Gb xf)
    hRD_eval' hU1_eval' hU1xf_eval' hvLower_eval' hvUpper_eval'
    hRD1_meas_all hRD1_norm_all hRD2_meas_all hRD2_norm_all hs hA2_meas hA2_norm
  have hsum1 : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      piAKernel1 a b Gb Gp (s, θ) =
        mulLinftyLeft2 Gp.A0 RD1 (s, θ) + mulLinfty2ConstRight Gp.A1 U1 (s, θ) +
          K1_1 (s, θ) + K1_2 (s, θ) + K1_3 (s, θ) := by
    filter_upwards [(ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h1s1,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h1s2,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h1s3,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h1s4] with θ e1 e2 e3 e4 hθ
    rw [piAKernel1_def, ← hRD1_eq, ← hRD2_eq, ← hK11_eq, ← hK12_eq, ← hK13_eq,
      e1 hθ, Pi.add_apply, e2 hθ, Pi.add_apply, e3 hθ, Pi.add_apply, e4 hθ, Pi.add_apply]
  have hsum2 : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo a b →
      piAKernel2 a b Gb Gp (s, θ) =
        mulLinftyLeft2 Gp.A0 RD2 (s, θ) + mulLinfty2ConstRight Gp.A2 U1 (s, θ) +
          K2_1 (s, θ) + K2_2 (s, θ) + K2_3 (s, θ) := by
    filter_upwards [(ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h2s1,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h2s2,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h2s3,
      (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp h2s4] with θ e1 e2 e3 e4 hθ
    rw [piAKernel2_def, ← hRD1_eq, ← hRD2_eq, ← hK21_eq, ← hK22_eq, ← hK23_eq,
      e1 hθ, Pi.add_apply, e2 hθ, Pi.add_apply, e3 hθ, Pi.add_apply, e4 hθ, Pi.add_apply]
  have has_eq := kernelComp_has_eq hab Gb Gp xf hs RD1 RD2 K1_1 K1_2 K1_3
    hRD1s_meas hRD1s_norm hA1_meas hA1_norm
    hK11_meas hK11_norm hK12_meas hK12_norm hK13_meas hK13_norm
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hA0RD1)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hA1U1)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK11)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK12)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK13) hsum1
  have hsb_eq := kernelComp_hsb_eq hab Gb Gp xf hs RD1 RD2 K2_1 K2_2 K2_3
    hRD2s_meas hRD2s_norm hA2_meas hA2_norm
    hK21_meas hK21_norm hK22_meas hK22_norm hK23_meas hK23_norm
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hA0RD2)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hA2U1)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK21)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK22)
    ((ae_restrict_iff' (μ := volume) measurableSet_Ioo).mp hK23) hsum2
  have hA0_1 : Gp.A0 s (∫ θ in a..s, RD1 (s, θ) (xf θ)) =
      ∫ θ in a..s, (Gp.A0 s).comp (RD1 (s, θ)) (xf θ) := by
    rw [← (Gp.A0 s).intervalIntegral_comp_comm
      (intervalIntegrable_kernel_mul_L2_sub hab le_rfl hs.1.le hs.2.le
        (fun θ ↦ RD1 (s, θ)) ‖RD1‖ hRD1s_meas hRD1s_norm xf)]; rfl
  have hA0_2 : Gp.A0 s (∫ θ in s..b, RD2 (s, θ) (xf θ)) =
      ∫ θ in s..b, (Gp.A0 s).comp (RD2 (s, θ)) (xf θ) := by
    rw [← (Gp.A0 s).intervalIntegral_comp_comm
      (intervalIntegrable_kernel_mul_L2_sub hab hs.1.le hs.2.le le_rfl
        (fun θ ↦ RD2 (s, θ)) ‖RD2‖ hRD2s_meas hRD2s_norm xf)]; rfl
  rw [hA0_1, hA0_2, hterm1, hterm2, ← has_eq, ← hsb_eq]
  abel

end Papers.arxiv_2212_08119
