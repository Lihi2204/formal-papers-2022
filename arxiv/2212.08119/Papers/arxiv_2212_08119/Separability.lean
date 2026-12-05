module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.PIEKernels

/-!
# Separability of Composed Kernels and $[\Pi_3]$ Membership for $\mathcal{A}$

This module proves closure of separable two-variable $L_\infty$ matrix kernels under multiplier
composition and iterated Volterra kernel integration, and establishes that the PIE generator
$\mathcal{A} = \mathcal{P}_{\{\hat{A}_0, \hat{A}_1, \hat{A}_2\}}$ belongs to $[\Pi_3]$ whenever
the PDE integral kernels $A_1, A_2$ are separable.

## Main declarations

- **Multiplier closure**: `isSeparableKernel_mulLinftyLeft2`,
  `isSeparableKernel_mulLinfty2ConstRight`.
- **PIE generator $\mathcal{A}$**: `isSeparableKernel_piAKernel1`, `isSeparableKernel_piAKernel2`,
  `isThreePIOp_piAOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section III: algebra of separable kernels and
    3-PI operators $[\Pi_3]$.
  - Section V and Appendix: formulas
    for $\hat{A}_1, \hat{A}_2$ and membership $\mathcal{A} \in [\Pi_3]$.

## Formalization Notes

- Separability of $\hat{A}_1, \hat{A}_2$ (and hence $\mathcal{A} \in [\Pi_3]$) requires
  `IsSeparableKernel Gp.A1` and `IsSeparableKernel Gp.A2`, matching the paper's standing
  $[\Pi_3]$ hypothesis on the PDE spatial operator $\mathcal{P}_{\{A_i\}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal
open MeasureTheory

private lemma lp_top_ae_norm_le_sep {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hmeas := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_ne_top f
  exact ENNReal.toReal_mono hne hx

private lemma ae_prod_fst_sep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : α → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂μ.prod ν, P z.1 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.1} = {x : α | ¬P x} ×ˢ Set.univ := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, zero_mul]

private lemma ae_prod_snd_sep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : β → Prop}
    (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ z ∂μ.prod ν, P z.2 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.2} = Set.univ ×ˢ {y : β | ¬P y} := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, mul_zero]

private lemma memLp_top_indicator_Ioo_sep {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), ‖f x‖ ≤ C) :
    MemLp ((Set.Ioo a b).indicator f) ∞ volume := by
  have hmeas : AEStronglyMeasurable ((Set.Ioo a b).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hm
  refine memLp_top_of_bound hmeas C ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hb] with x hx
  by_cases hmem : x ∈ Set.Ioo a b
  · simp only [hmem, Set.indicator_of_mem]
    exact hx hmem
  · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
    exact hC

private lemma intervalIntegrable_of_memLp_top_sep {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f ∞ volume) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc u v)) := ⟨by simp⟩
  have hint : IntegrableOn f (Set.uIoc u v) volume :=
    ((hf.restrict (Set.uIoc u v)).mono_exponent le_top).integrable one_le_two
  exact intervalIntegrable_iff.mpr hint

private lemma intervalLinfty2_eq_zero_of_not_lt {a b : ℝ} {p q : ℕ} (hab : ¬a < b)
    (K : IntervalLinfty2 a b p q) : K = 0 := by
  apply Lp.ext_iff.mpr
  refine measure_mono_null (Set.subset_univ _) ?_
  rw [← Set.univ_prod_univ, Measure.prod_prod, Set.Ioo_eq_empty hab, Measure.restrict_empty]
  simp

private lemma mulLinftyComp_memLp {a b : ℝ} {p r q : ℕ}
    (H : IntervalLinfty a b p r) (G : IntervalLinfty a b r q) :
    MemLp (fun s ↦ (H s).comp (G s)) ∞ (volume.restrict (Set.Ioo a b)) := by
  have hmeas : AEStronglyMeasurable (fun s ↦ (H s).comp (G s))
      (volume.restrict (Set.Ioo a b)) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable H).prodMk (Lp.aestronglyMeasurable G))
  refine memLp_top_of_bound hmeas (‖H‖ * ‖G‖) ?_
  filter_upwards [lp_top_ae_norm_le_sep H, lp_top_ae_norm_le_sep G] with s hH hG
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul hH hG (norm_nonneg _) (norm_nonneg _))

private def mulLinftyComp {a b : ℝ} {p r q : ℕ}
    (H : IntervalLinfty a b p r) (G : IntervalLinfty a b r q) : IntervalLinfty a b p q :=
  (mulLinftyComp_memLp H G).toLp _

/-- Left multiplication of a separable kernel by an $L_\infty$ multiplier is separable. -/
theorem isSeparableKernel_mulLinftyLeft2 {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r) {R : IntervalLinfty2 a b r q} (hR : IsSeparableKernel R) :
    IsSeparableKernel (mulLinftyLeft2 A R) := by
  rw [isSeparableKernel_iff] at hR
  rcases hR with ⟨k, F, G, rfl⟩
  let H := mulLinftyComp A (IntervalLinfty.adjoint F)
  suffices h : mulLinftyLeft2 A (separableKernel F G) = prodKernel H G by
    rw [h]
    exact isSeparableKernel_prodKernel H G
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hH : ∀ᵐ z ∂μ.prod μ, H z.1 = (A z.1).comp ((IntervalLinfty.adjoint F) z.1) :=
    ae_prod_fst_sep (MemLp.coeFn_toLp (mulLinftyComp_memLp A (IntervalLinfty.adjoint F)))
  filter_upwards [coeFn_mulLinftyLeft2 A (separableKernel F G),
    coeFn_prodKernel (IntervalLinfty.adjoint F) G, coeFn_prodKernel H G, hH] with
    z hz hsep hprod hzH
  rw [hz, separableKernel_def, hsep, hprod, hzH, ContinuousLinearMap.comp_assoc]

/-- Right multiplication of a separable kernel by a constant operator is separable. -/
theorem isSeparableKernel_mulLinfty2ConstRight {a b : ℝ} {p r q : ℕ}
    {A : IntervalLinfty2 a b p r} (hA : IsSeparableKernel A)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    IsSeparableKernel (mulLinfty2ConstRight A M) := by
  rw [isSeparableKernel_iff] at hA
  rcases hA with ⟨k, F, G, rfl⟩
  let G' := mulLinftyConstRight G M
  suffices h : mulLinfty2ConstRight (separableKernel F G) M = separableKernel F G' by
    rw [h, isSeparableKernel_iff]
    exact ⟨k, F, G', rfl⟩
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hG' : ∀ᵐ z ∂μ.prod μ, G' z.2 = (G z.2).comp M :=
    ae_prod_snd_sep (coeFn_mulLinftyConstRight G M)
  filter_upwards [coeFn_mulLinfty2ConstRight (separableKernel F G) M,
    coeFn_prodKernel (IntervalLinfty.adjoint F) G,
    coeFn_prodKernel (IntervalLinfty.adjoint F) G', hG'] with z hz hsep hprod hzG'
  rw [hz, separableKernel_def, hsep, separableKernel_def, hprod, hzG',
    ← ContinuousLinearMap.comp_assoc]

private lemma mem_Ioo_of_uIoc_Icc {a b x y β : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hβ : β ∈ Set.uIoc x y) (hnb : β ≠ b) : β ∈ Set.Ioo a b := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIoc_of_le hxy] at hβ
    exact ⟨lt_of_le_of_lt hx.1 hβ.1, lt_of_le_of_ne (le_trans hβ.2 hy.2) hnb⟩
  · rw [Set.uIoc_comm, Set.uIoc_of_le hyx] at hβ
    exact ⟨lt_of_le_of_lt hy.1 hβ.1, lt_of_le_of_ne (le_trans hβ.2 hx.2) hnb⟩

private def kernelMid {a b : ℝ} {rA r rR : ℕ}
    (GA : IntervalLinfty a b rA r) (HR : IntervalLinfty a b r rR) (β : ℝ) :
    EuclideanSpace ℝ (Fin rR) →L[ℝ] EuclideanSpace ℝ (Fin rA) :=
  (Set.Ioo a b).indicator (fun w ↦ (GA w).comp (HR w)) β

private lemma kernelMid_memLp {a b : ℝ} {rA r rR : ℕ}
    (GA : IntervalLinfty a b rA r) (HR : IntervalLinfty a b r rR) :
    MemLp (kernelMid GA HR) ∞ volume := by
  have hmeas : AEStronglyMeasurable (fun w ↦ (GA w).comp (HR w))
      (volume.restrict (Set.Ioo a b)) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable GA).prodMk (Lp.aestronglyMeasurable HR))
  refine memLp_top_indicator_Ioo_sep hmeas (mul_nonneg (norm_nonneg GA) (norm_nonneg HR)) ?_
  filter_upwards [lp_top_ae_norm_le_sep GA, lp_top_ae_norm_le_sep HR] with w hG hH
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul hG hH (norm_nonneg _) (norm_nonneg _))

private lemma kernelMid_ae_norm_le {a b : ℝ} {rA r rR : ℕ}
    (GA : IntervalLinfty a b rA r) (HR : IntervalLinfty a b r rR) :
    ∀ᵐ β ∂volume, ‖kernelMid GA HR β‖ ≤ ‖GA‖ * ‖HR‖ := by
  have hb : ∀ᵐ β ∂volume.restrict (Set.Ioo a b), ‖(GA β).comp (HR β)‖ ≤ ‖GA‖ * ‖HR‖ := by
    filter_upwards [lp_top_ae_norm_le_sep GA, lp_top_ae_norm_le_sep HR] with w hG hH
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul hG hH (norm_nonneg _) (norm_nonneg _))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hb] with β hβ
  by_cases hmem : β ∈ Set.Ioo a b
  · simpa [kernelMid, hmem] using hβ hmem
  · simp [kernelMid, hmem, mul_nonneg (norm_nonneg _) (norm_nonneg _)]

private lemma kernelIteratedIntegralRaw_prodKernel_ae {a b : ℝ} {p rA r rR q : ℕ}
    (u v : ℝ → ℝ → ℝ)
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u s θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v s θ ∈ Set.Icc a b)
    (HA : IntervalLinfty a b p rA) (GA : IntervalLinfty a b rA r)
    (HR : IntervalLinfty a b r rR) (GR : IntervalLinfty a b rR q) :
    ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      kernelIteratedIntegralRaw a b u v (prodKernel HA GA) (prodKernel HR GR) z =
        (HA z.1).comp ((∫ β in u z.1 z.2..v z.1 z.2, kernelMid GA HR β).comp (GR z.2)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S2 : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  have hS2 : MeasurableSet S2 := measurableSet_Ioo.prod measurableSet_Ioo
  have hA_ae_s : ∀ᵐ s ∂μ, ∀ᵐ β ∂μ, prodKernel HA GA (s, β) = (HA s).comp (GA β) :=
    Measure.ae_ae_of_ae_prod (coeFn_prodKernel HA GA)
  have hR_ae_θ : ∀ᵐ θ ∂μ, ∀ᵐ β ∂μ, prodKernel HR GR (β, θ) = (HR β).comp (GR θ) := by
    have hswap : ∀ᵐ z ∂μ.prod μ, prodKernel HR GR (z.2, z.1) = (HR z.2).comp (GR z.1) :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        (coeFn_prodKernel HR GR)
    exact Measure.ae_ae_of_ae_prod hswap
  have hprod_mem : ∀ᵐ z ∂μ.prod μ, z ∈ S2 := by
    rw [ae_iff]
    have hprod : μ.prod μ = (volume.prod volume).restrict S2 := Measure.prod_restrict _ _
    have hcompl : {z : ℝ × ℝ | z ∉ S2} = S2ᶜ := rfl
    rw [hcompl, hprod, Measure.restrict_apply hS2.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [ae_prod_fst_sep (μ := μ) (ν := μ) hA_ae_s,
    ae_prod_snd_sep (μ := μ) (ν := μ) hR_ae_θ, hprod_mem] with z hzA hzR hzS2
  have hu_z := hu_mem z.1 z.2 hzS2.1 hzS2.2
  have hv_z := hv_mem z.1 z.2 hzS2.1 hzS2.2
  have hW_int : IntervalIntegrable (kernelMid GA HR) volume (u z.1 z.2) (v z.1 z.2) :=
    intervalIntegrable_of_memLp_top_sep (kernelMid_memLp GA HR) _ _
  have h1 : kernelIteratedIntegralRaw a b u v (prodKernel HA GA) (prodKernel HR GR) z =
      ∫ β in u z.1 z.2..v z.1 z.2, ((HA z.1).comp (kernelMid GA HR β)).comp (GR z.2) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
        prodKernel HA GA (z.1, β) = (HA z.1).comp (GA β) :=
      (ae_restrict_iff' measurableSet_Ioo).mp hzA
    have h2' : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b →
        prodKernel HR GR (β, z.2) = (HR β).comp (GR z.2) :=
      (ae_restrict_iff' measurableSet_Ioo).mp hzR
    have hnb : ∀ᵐ β ∂volume, β ≠ b := by simp [ae_iff]
    filter_upwards [h1', h2', hnb] with β hAβ hRβ hβ_ne hβ_uIoc
    have hβ := mem_Ioo_of_uIoc_Icc hu_z hv_z hβ_uIoc hβ_ne
    have hz1β : (z.1, β) ∈ Set.Ioo a b ×ˢ Set.Ioo a b := ⟨hzS2.1, hβ⟩
    have hβz2 : (β, z.2) ∈ Set.Ioo a b ×ˢ Set.Ioo a b := ⟨hβ, hzS2.2⟩
    simp only [Set.indicator_of_mem hz1β, Set.indicator_of_mem hβz2,
      kernelMid, Set.indicator_of_mem hβ, hAβ hβ, hRβ hβ, ContinuousLinearMap.comp_assoc]
  let L₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin rR))
    (EuclideanSpace ℝ (Fin rA)) (EuclideanSpace ℝ (Fin p)) (HA z.1)
  let L₂ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin q))
    (EuclideanSpace ℝ (Fin rR)) (EuclideanSpace ℝ (Fin p))).flip (GR z.2)
  have hL₁_int : IntervalIntegrable (fun β ↦ L₁ (kernelMid GA HR β)) volume
      (u z.1 z.2) (v z.1 z.2) :=
    ⟨L₁.integrable_comp hW_int.1, L₁.integrable_comp hW_int.2⟩
  rw [h1]
  change (∫ β in u z.1 z.2..v z.1 z.2, L₂ (L₁ (kernelMid GA HR β))) =
    (HA z.1).comp ((∫ β in u z.1 z.2..v z.1 z.2, kernelMid GA HR β).comp (GR z.2))
  rw [L₂.intervalIntegral_comp_comm hL₁_int, L₁.intervalIntegral_comp_comm hW_int]
  rfl

private lemma kernelMidInt_memLp {a b : ℝ} {rA r rR : ℕ}
    (u₀ v₀ : ℝ → ℝ) (hu₀ : Measurable u₀) (hv₀ : Measurable v₀)
    (hu_mem : ∀ s, s ∈ Set.Ioo a b → u₀ s ∈ Set.Icc a b)
    (hv_mem : ∀ s, s ∈ Set.Ioo a b → v₀ s ∈ Set.Icc a b)
    (GA : IntervalLinfty a b rA r) (HR : IntervalLinfty a b r rR) :
    MemLp (fun s ↦ ∫ β in u₀ s..v₀ s, kernelMid GA HR β) ∞
      (volume.restrict (Set.Ioo a b)) := by
  have hW := kernelMid_memLp GA HR
  have hP : Continuous (fun t : ℝ ↦ ∫ β in (0 : ℝ)..t, kernelMid GA HR β) :=
    intervalIntegral.continuous_primitive (fun x y ↦ intervalIntegrable_of_memLp_top_sep hW x y) 0
  have heq : (fun s ↦ ∫ β in u₀ s..v₀ s, kernelMid GA HR β) =
      fun s ↦ (∫ β in (0 : ℝ)..v₀ s, kernelMid GA HR β) -
        (∫ β in (0 : ℝ)..u₀ s, kernelMid GA HR β) := by
    funext s
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_memLp_top_sep hW 0 (v₀ s))
      (intervalIntegrable_of_memLp_top_sep hW 0 (u₀ s))).symm
  have hmeas : AEStronglyMeasurable (fun s ↦ ∫ β in u₀ s..v₀ s, kernelMid GA HR β)
      (volume.restrict (Set.Ioo a b)) := by
    rw [heq]
    exact ((hP.measurable.comp hv₀).sub (hP.measurable.comp hu₀)).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (‖GA‖ * ‖HR‖ * |b - a|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hus := hu_mem s hs
  have hvs := hv_mem s hs
  have hlen : |v₀ s - u₀ s| ≤ |b - a| := by
    rw [abs_le]
    have hab : a ≤ b := le_trans hus.1 hus.2
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    constructor <;> linarith [hus.1, hus.2, hvs.1, hvs.2]
  have hae := kernelMid_ae_norm_le GA HR
  have hbound : ‖∫ β in u₀ s..v₀ s, kernelMid GA HR β‖ ≤ ‖GA‖ * ‖HR‖ * |v₀ s - u₀ s| := by
    rcases le_total (u₀ s) (v₀ s) with huv | hvu
    · calc
        ‖∫ β in u₀ s..v₀ s, kernelMid GA HR β‖
            ≤ ∫ _β in u₀ s..v₀ s, ‖GA‖ * ‖HR‖ :=
              intervalIntegral.norm_integral_le_of_norm_le huv (hae.mono fun _ h _ ↦ h)
                intervalIntegrable_const
        _ = ‖GA‖ * ‖HR‖ * (v₀ s - u₀ s) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ‖GA‖ * ‖HR‖ * |v₀ s - u₀ s| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · calc
        ‖∫ β in u₀ s..v₀ s, kernelMid GA HR β‖
            = ‖∫ β in v₀ s..u₀ s, kernelMid GA HR β‖ := by
              rw [intervalIntegral.integral_symm, norm_neg]
        _ ≤ ∫ _β in v₀ s..u₀ s, ‖GA‖ * ‖HR‖ :=
              intervalIntegral.norm_integral_le_of_norm_le hvu (hae.mono fun _ h _ ↦ h)
                intervalIntegrable_const
        _ = ‖GA‖ * ‖HR‖ * (u₀ s - v₀ s) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ‖GA‖ * ‖HR‖ * |v₀ s - u₀ s| := by
              have habs : u₀ s - v₀ s ≤ |v₀ s - u₀ s| := by
                simpa [abs_sub_comm] using le_abs_self (u₀ s - v₀ s)
              exact mul_le_mul_of_nonneg_left habs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact le_trans hbound
    (mul_le_mul_of_nonneg_left hlen (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private lemma isSeparableKernel_kernelIteratedIntegral_fst {a b : ℝ} {p r q : ℕ}
    (u₀ v₀ : ℝ → ℝ) (hu₀ : Measurable u₀) (hv₀ : Measurable v₀)
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u₀ s ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v₀ s ∈ Set.Icc a b)
    {A : IntervalLinfty2 a b p r} {R : IntervalLinfty2 a b r q}
    (hA : IsSeparableKernel A) (hR : IsSeparableKernel R) :
    IsSeparableKernel (kernelIteratedIntegral a b (fun s _ ↦ u₀ s) (fun s _ ↦ v₀ s)
      (hu₀.comp measurable_fst) (hv₀.comp measurable_fst) hu_mem hv_mem A R) := by
  by_cases hab : a < b
  · rw [isSeparableKernel_iff] at hA hR
    rcases hA with ⟨rA, FA, GA, rfl⟩
    rcases hR with ⟨rR, FR, GR, rfl⟩
    have hmem_any : ∀ s, s ∈ Set.Ioo a b → u₀ s ∈ Set.Icc a b ∧ v₀ s ∈ Set.Icc a b := by
      intro s hs
      have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      exact ⟨hu_mem s ((a + b) / 2) hs hmid, hv_mem s ((a + b) / 2) hs hmid⟩
    let Wint : IntervalLinfty a b rA rR :=
      (kernelMidInt_memLp u₀ v₀ hu₀ hv₀ (fun s hs ↦ (hmem_any s hs).1)
        (fun s hs ↦ (hmem_any s hs).2) GA (IntervalLinfty.adjoint FR)).toLp _
    let H' := mulLinftyComp (IntervalLinfty.adjoint FA) Wint
    suffices h : kernelIteratedIntegral a b (fun s _ ↦ u₀ s) (fun s _ ↦ v₀ s)
        (hu₀.comp measurable_fst) (hv₀.comp measurable_fst) hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR) = prodKernel H' GR by
      rw [h]
      exact isSeparableKernel_prodKernel H' GR
    apply Lp.ext_iff.mpr
    let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hWint_ae : ∀ᵐ z ∂μ.prod μ,
        Wint z.1 = ∫ β in u₀ z.1..v₀ z.1, kernelMid GA (IntervalLinfty.adjoint FR) β :=
      ae_prod_fst_sep (MemLp.coeFn_toLp _)
    have hH'_ae : ∀ᵐ z ∂μ.prod μ,
        H' z.1 = ((IntervalLinfty.adjoint FA) z.1).comp (Wint z.1) :=
      ae_prod_fst_sep (MemLp.coeFn_toLp _)
    filter_upwards [coeFn_kernelIteratedIntegral a b (fun s _ ↦ u₀ s) (fun s _ ↦ v₀ s)
        (hu₀.comp measurable_fst) (hv₀.comp measurable_fst) hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR),
      kernelIteratedIntegralRaw_prodKernel_ae (fun s _ ↦ u₀ s) (fun s _ ↦ v₀ s) hu_mem hv_mem
        (IntervalLinfty.adjoint FA) GA (IntervalLinfty.adjoint FR) GR,
      coeFn_prodKernel H' GR, hWint_ae, hH'_ae] with z hz1 hz2 hprod hzW hzH
    rw [hz1, separableKernel_def, separableKernel_def, hz2, hprod, hzH, hzW,
      ContinuousLinearMap.comp_assoc]
  · exact (congrArg IsSeparableKernel (intervalLinfty2_eq_zero_of_not_lt hab _)).mpr
      isSeparableKernel_zero

private lemma isSeparableKernel_kernelIteratedIntegral_snd {a b : ℝ} {p r q : ℕ}
    (u₀ v₀ : ℝ → ℝ) (hu₀ : Measurable u₀) (hv₀ : Measurable v₀)
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u₀ θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v₀ θ ∈ Set.Icc a b)
    {A : IntervalLinfty2 a b p r} {R : IntervalLinfty2 a b r q}
    (hA : IsSeparableKernel A) (hR : IsSeparableKernel R) :
    IsSeparableKernel (kernelIteratedIntegral a b (fun _ θ ↦ u₀ θ) (fun _ θ ↦ v₀ θ)
      (hu₀.comp measurable_snd) (hv₀.comp measurable_snd) hu_mem hv_mem A R) := by
  by_cases hab : a < b
  · rw [isSeparableKernel_iff] at hA hR
    rcases hA with ⟨rA, FA, GA, rfl⟩
    rcases hR with ⟨rR, FR, GR, rfl⟩
    have hmem_any : ∀ θ, θ ∈ Set.Ioo a b → u₀ θ ∈ Set.Icc a b ∧ v₀ θ ∈ Set.Icc a b := by
      intro θ hθ
      have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      exact ⟨hu_mem ((a + b) / 2) θ hmid hθ, hv_mem ((a + b) / 2) θ hmid hθ⟩
    let Wint : IntervalLinfty a b rA rR :=
      (kernelMidInt_memLp u₀ v₀ hu₀ hv₀ (fun θ hθ ↦ (hmem_any θ hθ).1)
        (fun θ hθ ↦ (hmem_any θ hθ).2) GA (IntervalLinfty.adjoint FR)).toLp _
    let G' := mulLinftyComp Wint GR
    suffices h : kernelIteratedIntegral a b (fun _ θ ↦ u₀ θ) (fun _ θ ↦ v₀ θ)
        (hu₀.comp measurable_snd) (hv₀.comp measurable_snd) hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR) =
        prodKernel (IntervalLinfty.adjoint FA) G' by
      rw [h]
      exact isSeparableKernel_prodKernel _ _
    apply Lp.ext_iff.mpr
    let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hWint_ae : ∀ᵐ z ∂μ.prod μ,
        Wint z.2 = ∫ β in u₀ z.2..v₀ z.2, kernelMid GA (IntervalLinfty.adjoint FR) β :=
      ae_prod_snd_sep (MemLp.coeFn_toLp _)
    have hG'_ae : ∀ᵐ z ∂μ.prod μ, G' z.2 = (Wint z.2).comp (GR z.2) :=
      ae_prod_snd_sep (MemLp.coeFn_toLp _)
    filter_upwards [coeFn_kernelIteratedIntegral a b (fun _ θ ↦ u₀ θ) (fun _ θ ↦ v₀ θ)
        (hu₀.comp measurable_snd) (hv₀.comp measurable_snd) hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR),
      kernelIteratedIntegralRaw_prodKernel_ae (fun _ θ ↦ u₀ θ) (fun _ θ ↦ v₀ θ) hu_mem hv_mem
        (IntervalLinfty.adjoint FA) GA (IntervalLinfty.adjoint FR) GR,
      coeFn_prodKernel (IntervalLinfty.adjoint FA) G', hWint_ae, hG'_ae] with
      z hz1 hz2 hprod hzW hzG
    rw [hz1, separableKernel_def, separableKernel_def, hz2, hprod, hzG, hzW]
  · exact (congrArg IsSeparableKernel (intervalLinfty2_eq_zero_of_not_lt hab _)).mpr
      isSeparableKernel_zero

private lemma kernelIteratedIntegral_snd_fst_eq_sub {a b : ℝ} {p r q : ℕ}
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → s ∈ Set.Icc a b)
    {A : IntervalLinfty2 a b p r} {R : IntervalLinfty2 a b r q}
    (hA : IsSeparableKernel A) (hR : IsSeparableKernel R) :
    IsSeparableKernel (kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
      measurable_snd measurable_fst hu_mem hv_mem A R) := by
  by_cases hab : a < b
  · rw [isSeparableKernel_iff] at hA hR
    rcases hA with ⟨rA, FA, GA, rfl⟩
    rcases hR with ⟨rR, FR, GR, rfl⟩
    let Wint : IntervalLinfty a b rA rR :=
      (kernelMidInt_memLp (fun _ ↦ a) id measurable_const measurable_id
        (fun _ _ ↦ Set.left_mem_Icc.mpr hab.le) (fun _ hs ↦ Set.Ioo_subset_Icc_self hs)
        GA (IntervalLinfty.adjoint FR)).toLp _
    let H' := mulLinftyComp (IntervalLinfty.adjoint FA) Wint
    let G' := mulLinftyComp Wint GR
    suffices h : kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
        measurable_snd measurable_fst hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR) =
        prodKernel H' GR - prodKernel (IntervalLinfty.adjoint FA) G' by
      rw [h]
      exact isSeparableKernel_sub (isSeparableKernel_prodKernel _ _)
        (isSeparableKernel_prodKernel _ _)
    apply Lp.ext_iff.mpr
    let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hW := kernelMid_memLp GA (IntervalLinfty.adjoint FR)
    have hW1 : ∀ᵐ z ∂μ.prod μ,
        Wint z.1 = ∫ β in a..z.1, kernelMid GA (IntervalLinfty.adjoint FR) β :=
      ae_prod_fst_sep (MemLp.coeFn_toLp _)
    have hW2 : ∀ᵐ z ∂μ.prod μ,
        Wint z.2 = ∫ β in a..z.2, kernelMid GA (IntervalLinfty.adjoint FR) β :=
      ae_prod_snd_sep (MemLp.coeFn_toLp _)
    have hH' : ∀ᵐ z ∂μ.prod μ, H' z.1 = ((IntervalLinfty.adjoint FA) z.1).comp (Wint z.1) :=
      ae_prod_fst_sep (MemLp.coeFn_toLp _)
    have hG' : ∀ᵐ z ∂μ.prod μ, G' z.2 = (Wint z.2).comp (GR z.2) :=
      ae_prod_snd_sep (MemLp.coeFn_toLp _)
    filter_upwards [coeFn_kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
        measurable_snd measurable_fst hu_mem hv_mem
        (separableKernel FA GA) (separableKernel FR GR),
      kernelIteratedIntegralRaw_prodKernel_ae (fun _ θ ↦ θ) (fun s _ ↦ s) hu_mem hv_mem
        (IntervalLinfty.adjoint FA) GA (IntervalLinfty.adjoint FR) GR,
      Lp.coeFn_sub (prodKernel H' GR) (prodKernel (IntervalLinfty.adjoint FA) G'),
      coeFn_prodKernel H' GR, coeFn_prodKernel (IntervalLinfty.adjoint FA) G',
      hW1, hW2, hH', hG'] with z hz1 hz2 hsub hp1 hp2 hw1 hw2 hh hg
    rw [hz1, separableKernel_def, separableKernel_def, hz2, hsub, Pi.sub_apply, hp1, hp2, hh, hg,
      hw1, hw2]
    have hint_sub : (∫ β in z.2..z.1, kernelMid GA (IntervalLinfty.adjoint FR) β) =
        (∫ β in a..z.1, kernelMid GA (IntervalLinfty.adjoint FR) β) -
          (∫ β in a..z.2, kernelMid GA (IntervalLinfty.adjoint FR) β) :=
      (intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_memLp_top_sep hW a z.1)
        (intervalIntegrable_of_memLp_top_sep hW a z.2)).symm
    rw [hint_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
  · exact (congrArg IsSeparableKernel (intervalLinfty2_eq_zero_of_not_lt hab _)).mpr
      isSeparableKernel_zero

private lemma kernelIteratedIntegral_fst_snd_eq_sub {a b : ℝ} {p r q : ℕ}
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → s ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → θ ∈ Set.Icc a b)
    {A : IntervalLinfty2 a b p r} {R : IntervalLinfty2 a b r q}
    (hA : IsSeparableKernel A) (hR : IsSeparableKernel R) :
    IsSeparableKernel (kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ)
      measurable_fst measurable_snd hu_mem hv_mem A R) := by
  have hflip : kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ)
      measurable_fst measurable_snd hu_mem hv_mem A R =
      -(kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
        measurable_snd measurable_fst hv_mem hu_mem A R) := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ)
        measurable_fst measurable_snd hu_mem hv_mem A R,
      Lp.coeFn_neg (kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
        measurable_snd measurable_fst hv_mem hu_mem A R),
      coeFn_kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
        measurable_snd measurable_fst hv_mem hu_mem A R] with z hz1 hneg hz2
    rw [hz1, hneg, Pi.neg_apply, hz2, kernelIteratedIntegralRaw_def,
      kernelIteratedIntegralRaw_def, intervalIntegral.integral_symm]
  rw [hflip]
  exact isSeparableKernel_neg (kernelIteratedIntegral_snd_fst_eq_sub hv_mem hu_mem hA hR)

/-- Lower Volterra kernel `piAKernel1 a b Gb Gp` of $\mathcal{A}$ is separable when `Gp.A1` and
`Gp.A2` are separable. -/
theorem isSeparableKernel_piAKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (hA1 : IsSeparableKernel Gp.A1) (hA2 : IsSeparableKernel Gp.A2) :
    IsSeparableKernel (piAKernel1 a b Gb Gp) := by
  rw [piAKernel1_def]
  have hRD1 := isSeparableKernel_rdKernel1 a b Gb
  have hRD2 := isSeparableKernel_rdKernel2 a b Gb
  refine isSeparableKernel_add (isSeparableKernel_add (isSeparableKernel_add
    (isSeparableKernel_add (isSeparableKernel_mulLinftyLeft2 Gp.A0 hRD1)
      (isSeparableKernel_mulLinfty2ConstRight hA1 _))
    (isSeparableKernel_kernelIteratedIntegral_snd (fun _ ↦ a) id measurable_const
      measurable_id _ _ hA1 hRD2))
    (kernelIteratedIntegral_snd_fst_eq_sub _ _ hA1 hRD1))
    (isSeparableKernel_kernelIteratedIntegral_fst id (fun _ ↦ b) measurable_id
      measurable_const _ _ hA2 hRD1)

/-- Upper Volterra kernel `piAKernel2 a b Gb Gp` of $\mathcal{A}$ is separable when `Gp.A1` and
`Gp.A2` are separable. -/
theorem isSeparableKernel_piAKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (hA1 : IsSeparableKernel Gp.A1) (hA2 : IsSeparableKernel Gp.A2) :
    IsSeparableKernel (piAKernel2 a b Gb Gp) := by
  rw [piAKernel2_def]
  have hRD1 := isSeparableKernel_rdKernel1 a b Gb
  have hRD2 := isSeparableKernel_rdKernel2 a b Gb
  refine isSeparableKernel_add (isSeparableKernel_add (isSeparableKernel_add
    (isSeparableKernel_add (isSeparableKernel_mulLinftyLeft2 Gp.A0 hRD2)
      (isSeparableKernel_mulLinfty2ConstRight hA2 _))
    (isSeparableKernel_kernelIteratedIntegral_fst (fun _ ↦ a) id measurable_const
      measurable_id _ _ hA1 hRD2))
    (kernelIteratedIntegral_fst_snd_eq_sub _ _ hA2 hRD2))
    (isSeparableKernel_kernelIteratedIntegral_snd id (fun _ ↦ b) measurable_id
      measurable_const _ _ hA2 hRD1)

/-- The PIE generator `piAOp a b Gb Gp` belongs to $[\Pi_3]$ when `Gp.A1` and `Gp.A2` are
separable kernels. -/
theorem isThreePIOp_piAOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (hA1 : IsSeparableKernel Gp.A1) (hA2 : IsSeparableKernel Gp.A2) :
    IsThreePIOp (piAOp a b Gb Gp) :=
  isThreePIOp_threePIOp _ (isSeparableKernel_piAKernel1 a b Gb Gp hA1 hA2)
    (isSeparableKernel_piAKernel2 a b Gb Gp hA1 hA2)

end Papers.arxiv_2212_08119
