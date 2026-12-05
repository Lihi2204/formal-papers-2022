module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2209_10058.Preliminaries

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Hybrid Joint Probability Measures and Markov-Chain Data Processing

This module bridges the density-level hybrid definitions in `Preliminaries.lean` to canonical
measure-theoretic `InformationTheory.mutualInfo` and `ProbabilityTheory.Kernel` Markov chains
$Y \to X \to \hat{Y}$ from `arXiv:2209.10058v1` (Section 2, Section 5, Figure 2, Appendix F).

## Main declarations

- `Papers.«arxiv-2209.10058».markovChainLaw`: joint law `(Kernel.id ∥ₖ κ) ∘ₘ ρ` of `(Y, Ŷ)`
  induced by a joint law `ρ : Measure (Y × 𝒳)` of `(Y, X)` and a Markov classifier kernel
  `κ : Kernel 𝒳 YHat`.
- `Papers.«arxiv-2209.10058».mutualInfo_markovChainLaw_le`: Data Processing Inequality
  $I(Y; \hat{Y}) \le I(Y; X)$ derived directly from `InformationTheory.klDiv_comp_right_le`.
- `Papers.«arxiv-2209.10058».markovChainLaw_deterministic`: specialization to deterministic
  classifiers `M : 𝒳 → YHat`.
- `Papers.«arxiv-2209.10058».hybridJointMeasure`: joint probability measure on
  `EuclideanSpace ℝ (Fin n) × Y` with density `p` relative to `volume.prod Measure.count`.
- `Papers.«arxiv-2209.10058».mutualInfo_hybridJointMeasure`: exact bridge
  `mutualInfo (hybridJointMeasure p) = ENNReal.ofReal (hybridMutualInfo p)`.
- `Papers.«arxiv-2209.10058».shannonEntropyReal_hybridJointMeasure_snd`: exact bridge
  `shannonEntropyReal (hybridJointMeasure p).snd = discreteEntropy (hybridMarginalY p)`.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- Section 2 (`\eqref{Eq:MutualInfoDefn}`), Figure 2 (`\label{Fig:ErrorProbability}`), and
  Appendix F (`\eqref{Eq:DataProcessingIneq}`, lines 858–868): `markovChainLaw`,
  `mutualInfo_markovChainLaw_le`, `hybridJointMeasure`, `mutualInfo_hybridJointMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Markov-Chain Joint Laws and Data Processing Inequality -/

section MarkovChainDPI

variable {Y 𝒳 YHat : Type*} [MeasurableSpace Y] [MeasurableSpace 𝒳] [MeasurableSpace YHat]

/-- Joint law of `(Y, Ŷ)` in the Markov chain `Y → X → Ŷ` obtained by pushing a joint measure
`ρ : Measure (Y × 𝒳)` of `(Y, X)` through the Markov kernel `Kernel.id ∥ₖ κ`. -/
def markovChainLaw (ρ : Measure (Y × 𝒳)) (κ : Kernel 𝒳 YHat) : Measure (Y × YHat) :=
  (Kernel.id ∥ₖ κ) ∘ₘ ρ

/-- Definitional unfolding of `markovChainLaw`. -/
theorem markovChainLaw_def (ρ : Measure (Y × 𝒳)) (κ : Kernel 𝒳 YHat) :
    markovChainLaw ρ κ = (Kernel.id ∥ₖ κ) ∘ₘ ρ := by rfl

/-- Pushing a probability measure through a Markov kernel yields a probability measure. -/
theorem isProbabilityMeasure_markovChainLaw (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝒳 YHat) [IsMarkovKernel κ] :
    IsProbabilityMeasure (markovChainLaw ρ κ) := by
  rw [markovChainLaw_def]; infer_instance

/-- The first marginal of `markovChainLaw ρ κ` equals `ρ.fst`. -/
theorem markovChainLaw_fst (ρ : Measure (Y × 𝒳))
    (κ : Kernel 𝒳 YHat) [IsMarkovKernel κ] :
    (markovChainLaw ρ κ).fst = ρ.fst := by
  ext s hs
  rw [markovChainLaw_def, Measure.fst_apply hs, Measure.fst_apply hs,
    Measure.bind_apply (hs.preimage measurable_fst) (Kernel.aemeasurable _)]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set YHat) := by ext ⟨y, x⟩; simp
  simp_rw [hpre, Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply,
    Measure.dirac_apply' _ hs, measure_univ, mul_one]
  have hind : (fun a : Y × 𝒳 ↦ s.indicator (1 : Y → ℝ≥0∞) a.1) =
      (Prod.fst ⁻¹' s).indicator (1 : Y × 𝒳 → ℝ≥0∞) := by
    ext ⟨y, x⟩; by_cases hy : y ∈ s <;> simp [hy]
  rw [hind, lintegral_indicator (hs.preimage measurable_fst)]
  exact setLIntegral_one _

/-- The second marginal of `markovChainLaw ρ κ` equals `κ ∘ₘ ρ.snd`. -/
theorem markovChainLaw_snd (ρ : Measure (Y × 𝒳))
    (κ : Kernel 𝒳 YHat) [IsMarkovKernel κ] :
    (markovChainLaw ρ κ).snd = κ ∘ₘ ρ.snd := by
  ext t ht
  rw [markovChainLaw_def, Measure.snd_apply ht,
    Measure.bind_apply (ht.preimage measurable_snd) (Kernel.aemeasurable _),
    Measure.bind_apply ht (Kernel.aemeasurable _)]
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set Y) ×ˢ t := by ext ⟨y, x⟩; simp
  simp_rw [hpre, Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply,
    measure_univ, one_mul]
  rw [Measure.snd, lintegral_map (Kernel.measurable_coe κ ht) measurable_snd]

/-- Applying `markovChainLaw` to a product of finite measures `μ.prod ν` produces
`μ.prod (κ ∘ₘ ν)`. -/
theorem markovChainLaw_prod (μ : Measure Y) [IsFiniteMeasure μ] (ν : Measure 𝒳) [IsFiniteMeasure ν]
    (κ : Kernel 𝒳 YHat) [IsMarkovKernel κ] :
    markovChainLaw (μ.prod ν) κ = μ.prod (κ ∘ₘ ν) := by
  have : IsFiniteMeasure (markovChainLaw (μ.prod ν) κ) := by rw [markovChainLaw_def]; infer_instance
  have : IsFiniteMeasure (κ ∘ₘ ν) := inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [markovChainLaw_def, Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
    Measure.prod_prod, Measure.bind_apply ht (Kernel.aemeasurable _)]
  simp_rw [Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply,
    Measure.dirac_apply' _ hs]
  rw [lintegral_prod_mul (f := s.indicator (1 : Y → ℝ≥0∞))
    (measurable_const.indicator hs).aemeasurable (Kernel.measurable_coe κ ht).aemeasurable,
    lintegral_indicator hs]
  exact congrArg (· * _) (setLIntegral_one s)

/-- **Data Processing Inequality (`\eqref{Eq:DataProcessingIneq}`)**: for any joint probability law
`ρ : Measure (Y × 𝒳)` of `(Y, X)` and any Markov classifier kernel `κ : Kernel 𝒳 YHat`,
$$I(Y; \hat{Y}) \le I(Y; X).$$ -/
theorem mutualInfo_markovChainLaw_le (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝒳 YHat) [IsMarkovKernel κ] :
    mutualInfo (markovChainLaw ρ κ) ≤ mutualInfo ρ := by
  have : IsProbabilityMeasure (markovChainLaw ρ κ) := isProbabilityMeasure_markovChainLaw ρ κ
  rw [mutualInfo_def, mutualInfo_def, markovChainLaw_fst, markovChainLaw_snd,
    ← markovChainLaw_prod ρ.fst ρ.snd κ, markovChainLaw_def, markovChainLaw_def]
  exact klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (Kernel.id ∥ₖ κ)

/-- For a deterministic measurable classifier `M : 𝒳 → YHat`,
`markovChainLaw ρ (Kernel.deterministic M hM)` equals `ρ.map (fun z ↦ (z.1, M z.2))`. -/
theorem markovChainLaw_deterministic (ρ : Measure (Y × 𝒳))
    {M : 𝒳 → YHat} (hM : Measurable M) :
    markovChainLaw ρ (Kernel.deterministic M hM) = ρ.map (fun z ↦ (z.1, M z.2)) := by
  ext s hs
  have hf : Measurable (fun z : Y × 𝒳 ↦ (z.1, M z.2)) :=
    measurable_fst.prodMk (hM.comp measurable_snd)
  rw [markovChainLaw_def, Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hf hs]
  have hpt : ∀ z : Y × 𝒳,
      (Kernel.id ∥ₖ Kernel.deterministic M hM) z s =
        ((fun z : Y × 𝒳 ↦ (z.1, M z.2)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := fun z ↦ by
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.deterministic_apply,
      Measure.dirac_prod_dirac, Measure.dirac_apply' _ hs]
    rfl
  simp_rw [hpt]
  rw [lintegral_indicator (hf hs), setLIntegral_one]

/-- Classification error probability under a deterministic classifier `M : 𝒳 → Y`. -/
theorem markovChainLaw_deterministic_error_real (ρ : Measure (Y × 𝒳))
    {M : 𝒳 → Y} (hM : Measurable M) (hdiag : MeasurableSet {p : Y × Y | p.1 ≠ p.2}) :
    (markovChainLaw ρ (Kernel.deterministic M hM)).real {p : Y × Y | p.1 ≠ p.2} =
      ρ.real {z : Y × 𝒳 | z.1 ≠ M z.2} := by
  have hf : Measurable (fun z : Y × 𝒳 ↦ (z.1, M z.2)) :=
    measurable_fst.prodMk (hM.comp measurable_snd)
  rw [markovChainLaw_deterministic ρ hM, Measure.real, Measure.map_apply hf hdiag]
  rfl

end MarkovChainDPI

/-! ### 2. Hybrid Joint Probability Measure and Bridge to `InformationTheory.mutualInfo` -/

section HybridJointMeasure

/-- Joint measure on `EuclideanSpace ℝ (Fin n) × Y` induced by a hybrid continuous-discrete density
`p : EuclideanSpace ℝ (Fin n) → Y → ℝ` relative to `volume.prod Measure.count`. -/
def hybridJointMeasure {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × Y) :=
  (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2))

/-- Definitional unfolding of `hybridJointMeasure`. -/
theorem hybridJointMeasure_def {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    hybridJointMeasure p =
      (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2)) := by rfl

variable {n : ℕ} {Y : Type*}

private lemma ae_prod_of_classwise [Finite Y] [MeasurableSpace Y]
    {P : EuclideanSpace ℝ (Fin n) → Y → Prop}
    (hP : ∀ y, ∀ᵐ x ∂volume, P x y) :
    ∀ᵐ z ∂(volume.prod Measure.count), P z.1 z.2 := by
  have hall : ∀ᵐ x ∂volume, ∀ y : Y, P x y := Filter.eventually_all.mpr hP
  rw [ae_iff] at hall ⊢
  have hsub : {z : EuclideanSpace ℝ (Fin n) × Y | ¬ P z.1 z.2} ⊆
      {x | ¬ ∀ y : Y, P x y} ×ˢ (Set.univ : Set Y) := by
    rintro ⟨x, y⟩ hxy
    exact ⟨fun hallx ↦ hxy (hallx y), trivial⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod, hall, zero_mul]

private lemma aemeasurable_prod_uncurry [Finite Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {f : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hf : ∀ y, AEMeasurable (fun x ↦ f x y) volume) :
    AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ f z.1 z.2)
      (volume.prod Measure.count) := by
  choose g hg_meas hg_ae using hf
  refine ⟨fun z ↦ g z.2 z.1, ?_, ae_prod_of_classwise hg_ae⟩
  intro s hs
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ g z.2 z.1) ⁻¹' s =
      ⋃ y : Y, ((g y ⁻¹' s) ×ˢ {y}) := by
    ext ⟨x, y⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hg_meas y hs).prod MeasurableSet.of_discrete

private lemma lintegral_prod_count [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {f : EuclideanSpace ℝ (Fin n) × Y → ℝ≥0∞}
    (hf : AEMeasurable f (volume.prod Measure.count)) :
    ∫⁻ z, f z ∂(volume.prod Measure.count) = ∑ y : Y, ∫⁻ x, f (x, y) ∂volume := by
  rw [lintegral_prod_symm f hf, lintegral_count, tsum_fintype]

private lemma lintegral_finset_sum_ae_local {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

private lemma integral_prod_count_of_classwise [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {f : EuclideanSpace ℝ (Fin n) × Y → ℝ}
    (hint : ∀ y : Y, Integrable (fun x ↦ f (x, y)) volume) :
    Integrable f (volume.prod Measure.count) ∧
      ∫ z, f z ∂(volume.prod Measure.count) = ∑ y : Y, ∫ x, f (x, y) ∂volume := by
  have haesm : AEStronglyMeasurable f (volume.prod Measure.count) :=
    (aemeasurable_prod_uncurry (f := fun x y ↦ f (x, y))
      fun y ↦ (hint y).aemeasurable).aestronglyMeasurable
  have hfin : HasFiniteIntegral f (volume.prod Measure.count) := by
    rw [HasFiniteIntegral, lintegral_prod_count haesm.eNorm]
    exact ENNReal.sum_lt_top.mpr fun y _ ↦ (hint y).hasFiniteIntegral
  have hf_int : Integrable f (volume.prod Measure.count) := ⟨haesm, hfin⟩
  refine ⟨hf_int, ?_⟩
  rw [integral_prod_symm f hf_int, integral_count]

private lemma integrable_mutualInfo_term [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (y : Y) :
    Integrable
      (fun x ↦ p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y))) volume := by
  have hlog_eq :
      (fun x ↦ -(p x y * Real.log (hybridMarginalY p y)) -
          hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x))) =ᵐ[volume]
      fun x ↦ p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) := by
    by_cases hy : hybridMarginalY p y = 0
    · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero (fun x ↦ hp.nonneg x y)
        (hp.integrable y) hy] with x hx
      simp [hx]
    · refine ae_of_all _ fun x ↦ ?_
      dsimp only
      rcases (hp.nonneg x y).eq_or_lt with hpx0 | hpx_pos
      · simp [← hpx0]
      · have hpX_pos : 0 < hybridMarginalX p x :=
          hybridMarginalX_pos_of_pos (hp.nonneg x) hpx_pos
        have hcond_pos : 0 < hybridCondY p y x := by
          rw [hybridCondY_def]; exact div_pos hpx_pos hpX_pos
        have hbayes := hybridMarginalX_mul_hybridCondY (hp.nonneg x) y
        have hquot : p x y / (hybridMarginalX p x * hybridMarginalY p y) =
            hybridCondY p y x / hybridMarginalY p y := by rw [hybridCondY_def, div_div]
        rw [hquot, Real.log_div hcond_pos.ne' hy, one_div, Real.log_inv, ← mul_assoc, hbayes]
        ring
  have hint1 : Integrable (fun x ↦ -(p x y * Real.log (hybridMarginalY p y))) volume :=
    ((hp.integrable y).mul_const _).neg
  have hint2 : Integrable
      (fun x ↦ hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)))
      volume := by
    have hpX := hp.integrable_hybridMarginalX
    have hmeas_fun : Measurable fun q : ℝ × ℝ ↦ q.1 * (q.2 / q.1 * Real.log (1 / (q.2 / q.1))) :=
      by fun_prop
    have haesm : AEStronglyMeasurable
        (fun x ↦ hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)))
        volume := by
      have hfun : (fun x ↦ hybridMarginalX p x *
            (hybridCondY p y x * Real.log (1 / hybridCondY p y x))) =
          (fun q : ℝ × ℝ ↦ q.1 * (q.2 / q.1 * Real.log (1 / (q.2 / q.1)))) ∘
            (fun x ↦ (hybridMarginalX p x, p x y)) := funext fun x ↦ by simp
      rw [hfun]
      exact (hmeas_fun.comp_aemeasurable
        (hpX.aemeasurable.prodMk (hp.integrable y).aemeasurable)).aestronglyMeasurable
    refine hpX.mono' haesm (ae_of_all _ fun x ↦ ?_)
    have hu0 := hybridCondY_nonneg (hp.nonneg x) y
    have hu1 := hybridCondY_le_one (hp.nonneg x) y
    have hnn_term : 0 ≤ hybridCondY p y x * Real.log (1 / hybridCondY p y x) := by
      rcases hu0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le (Real.log_nonneg ((one_le_div hpos).mpr hu1))
    have hle_one : hybridCondY p y x * Real.log (1 / hybridCondY p y x) ≤ 1 := by
      rcases hu0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact zero_le_one
      · have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hid : hybridCondY p y x * (1 / hybridCondY p y x - 1) = 1 - hybridCondY p y x := by
          field_simp [hpos.ne']
        linarith
    rw [Real.norm_of_nonneg (mul_nonneg (hp.hybridMarginalX_nonneg x) hnn_term)]
    exact mul_le_of_le_one_right (hp.hybridMarginalX_nonneg x) hle_one
  exact (hint1.sub hint2).congr hlog_eq

/-- Nonnegativity of `hybridMutualInfo p` for any hybrid joint probability density `p`. -/
theorem hybridMutualInfo_nonneg [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) : 0 ≤ hybridMutualInfo p := by
  have hle : ∀ y : Y,
      ∫ x, (p x y - hybridMarginalX p x * hybridMarginalY p y) ≤
        ∫ x, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) := fun y ↦ by
    have hint_lhs : Integrable (fun x ↦ p x y - hybridMarginalX p x * hybridMarginalY p y) volume :=
      (hp.integrable y).sub (hp.integrable_hybridMarginalX.mul_const _)
    refine integral_mono_ae hint_lhs (integrable_mutualInfo_term hp y) ?_
    by_cases hy : hybridMarginalY p y = 0
    · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero (fun x ↦ hp.nonneg x y)
        (hp.integrable y) hy] with x hx
      change p x y - hybridMarginalX p x * hybridMarginalY p y ≤
        p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y))
      rw [hx, hy, mul_zero, sub_zero, zero_mul]
    · refine ae_of_all _ fun x ↦ ?_
      change p x y - hybridMarginalX p x * hybridMarginalY p y ≤
        p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y))
      rcases (hp.nonneg x y).eq_or_lt with hpx0 | hpx_pos
      · rw [← hpx0, zero_mul, zero_sub, neg_nonpos]
        exact mul_nonneg (hp.hybridMarginalX_nonneg x) (hp.hybridMarginalY_nonneg y)
      · have hpX_pos : 0 < hybridMarginalX p x :=
          hybridMarginalX_pos_of_pos (hp.nonneg x) hpx_pos
        have hden_pos : 0 < hybridMarginalX p x * hybridMarginalY p y :=
          mul_pos hpX_pos (lt_of_le_of_ne (hp.hybridMarginalY_nonneg y) (Ne.symm hy))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hden_pos hpx_pos)
        rw [show Real.log (hybridMarginalX p x * hybridMarginalY p y / p x y) =
            -Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) by
          rw [← inv_div, Real.log_inv]] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
        have hsimp : p x y * (hybridMarginalX p x * hybridMarginalY p y / p x y - 1) =
            hybridMarginalX p x * hybridMarginalY p y - p x y := by field_simp [hpx_pos.ne']
        linarith
  have hzero : ∑ y : Y, ∫ x, (p x y - hybridMarginalX p x * hybridMarginalY p y) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [integral_sub (hp.integrable y) (hp.integrable_hybridMarginalX.mul_const _),
      integral_mul_const, hp.integral_hybridMarginalX_eq_one, one_mul, ← hybridMarginalY_def,
      sub_self]
  rw [hybridMutualInfo_def,
    integral_finsetSum Finset.univ fun y _ ↦ integrable_mutualInfo_term hp y, ← hzero]
  exact Finset.sum_le_sum fun y _ ↦ hle y

variable [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- For any hybrid joint probability density `p`, `hybridJointMeasure p` is a probability
measure. -/
theorem isProbabilityMeasure_hybridJointMeasure {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) : IsProbabilityMeasure (hybridJointMeasure p) := by
  constructor
  have hae : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ ENNReal.ofReal (p z.1 z.2))
      (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦ (hp.integrable y).aemeasurable)
  rw [hybridJointMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod_count hae]
  have hterm : ∀ y : Y, ∫⁻ x, ENNReal.ofReal (p x y) ∂volume =
      ENNReal.ofReal (∫ x, p x y) := fun y ↦
    (ofReal_integral_eq_lintegral_ofReal (hp.integrable y)
      (ae_of_all _ fun x ↦ hp.nonneg x y)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ integral_nonneg fun x ↦ hp.nonneg x y,
    hp.sum_integral_eq_one, ENNReal.ofReal_one]

/-- First marginal of `hybridJointMeasure p` is Lebesgue measure weighted by `hybridMarginalX p`. -/
theorem hybridJointMeasure_fst {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    (hybridJointMeasure p).fst =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hybridMarginalX p x)) := by
  have hae : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ ENNReal.ofReal (p z.1 z.2))
      (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦ (hp.integrable y).aemeasurable)
  ext s hs
  rw [Measure.fst_apply hs, hybridJointMeasure_def,
    withDensity_apply _ (hs.preimage measurable_fst), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage measurable_fst),
    lintegral_prod_count (hae.indicator (hs.preimage measurable_fst))]
  have hterm : ∀ y : Y,
      ∫⁻ x, (Prod.fst ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y) ∂volume =
        ∫⁻ x in s, ENNReal.ofReal (p x y) ∂volume := fun y ↦ by
    rw [← lintegral_indicator hs]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [hterm]
  rw [← lintegral_finset_sum_ae_local Finset.univ (f := fun y x ↦ ENNReal.ofReal (p x y)) fun y _ ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable (hp.integrable y).aemeasurable).restrict]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [hybridMarginalX_def, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp.nonneg x y]

/-- Second marginal of `hybridJointMeasure p` is counting measure weighted by
`hybridMarginalY p`. -/
theorem hybridJointMeasure_snd {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    (hybridJointMeasure p).snd =
      Measure.count.withDensity (fun y ↦ ENNReal.ofReal (hybridMarginalY p y)) := by
  have hae : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ ENNReal.ofReal (p z.1 z.2))
      (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦ (hp.integrable y).aemeasurable)
  ext t ht
  rw [Measure.snd_apply ht, hybridJointMeasure_def,
    withDensity_apply _ (ht.preimage measurable_snd), withDensity_apply _ ht,
    ← lintegral_indicator (ht.preimage measurable_snd),
    lintegral_prod_count (hae.indicator (ht.preimage measurable_snd)),
    ← lintegral_indicator ht, lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ t
  · simp only [Set.indicator_of_mem hy]
    have hcongr : (fun x ↦ (Prod.snd ⁻¹' t).indicator
        (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) =
        fun x ↦ ENNReal.ofReal (p x y) := funext fun x ↦ by simp [hy]
    rw [hcongr, hybridMarginalY_def,
      ofReal_integral_eq_lintegral_ofReal (hp.integrable y) (ae_of_all _ fun x ↦ hp.nonneg x y)]
  · simp only [Set.indicator_of_notMem hy]
    have hcongr : (fun x ↦ (Prod.snd ⁻¹' t).indicator
        (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) = fun _ ↦ 0 := funext fun x ↦ by simp [hy]
    rw [hcongr, lintegral_zero]

/-- Singleton mass of `(hybridJointMeasure p).snd`. -/
theorem hybridJointMeasure_snd_singleton {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (y : Y) :
    (hybridJointMeasure p).snd {y} = ENNReal.ofReal (hybridMarginalY p y) := by
  rw [hybridJointMeasure_snd hp, withDensity_apply _ MeasurableSet.of_discrete,
    lintegral_singleton, Measure.count_singleton', mul_one]
  exact MeasurableSet.of_discrete

/-- The discrete Shannon entropy of the label marginal of `hybridJointMeasure p` coincides with
`discreteEntropy (hybridMarginalY p)`. -/
theorem shannonEntropyReal_hybridJointMeasure_snd {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    shannonEntropyReal (hybridJointMeasure p).snd = discreteEntropy (hybridMarginalY p) := by
  rw [shannonEntropyReal_def, discreteEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, hybridJointMeasure_snd_singleton hp y,
    ENNReal.toReal_ofReal (hp.hybridMarginalY_nonneg y)]

private lemma hybridJointMeasure_eq_prod_withDensity {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    hybridJointMeasure p =
      ((hybridJointMeasure p).fst.prod (hybridJointMeasure p).snd).withDensity
        (fun z ↦ ENNReal.ofReal (p z.1 z.2 / (hybridMarginalX p z.1 * hybridMarginalY p z.2))) := by
  let μ := hybridJointMeasure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_hybridJointMeasure hp
  let ν := μ.fst.prod μ.snd
  let g : EuclideanSpace ℝ (Fin n) × Y → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (hybridMarginalX p z.1 * hybridMarginalY p z.2)
  have hg_ae : AEMeasurable g (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦
        (hp.integrable_hybridMarginalX.aemeasurable).mul_const (hybridMarginalY p y))
  have hν_eq : ν = (volume.prod Measure.count).withDensity g := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.prod_prod, hybridJointMeasure_fst hp, hybridJointMeasure_snd hp,
      withDensity_apply _ hs, withDensity_apply _ ht, withDensity_apply _ (hs.prod ht),
      ← lintegral_indicator (hs.prod ht),
      lintegral_prod_count (hg_ae.indicator (hs.prod ht))]
    have hprod_ind : ∀ y : Y,
        ∫⁻ x, (s ×ˢ t).indicator g (x, y) ∂volume =
          (∫⁻ x in s, ENNReal.ofReal (hybridMarginalX p x) ∂volume) *
            t.indicator (fun y ↦ ENNReal.ofReal (hybridMarginalY p y)) y := fun y ↦ by
      by_cases hy : y ∈ t
      · simp only [Set.indicator_of_mem hy]
        have hcongr : (fun x ↦ (s ×ˢ t).indicator g (x, y)) =
            s.indicator (fun x ↦ ENNReal.ofReal (hybridMarginalX p x) *
              ENNReal.ofReal (hybridMarginalY p y)) := by
          ext x
          by_cases hx : x ∈ s
          · simp only [g, hx, hy, Set.mem_prod, and_self, Set.indicator_of_mem]
            exact ENNReal.ofReal_mul (hp.hybridMarginalX_nonneg x)
          · simp [hx]
        rw [hcongr, lintegral_indicator hs,
          lintegral_mul_const'' (ENNReal.ofReal (hybridMarginalY p y))
            (f := fun x ↦ ENNReal.ofReal (hybridMarginalX p x))
            (ENNReal.measurable_ofReal.comp_aemeasurable
              hp.integrable_hybridMarginalX.aemeasurable).restrict]
      · simp only [Set.indicator_of_notMem hy, mul_zero]
        have hcongr : (fun x ↦ (s ×ˢ t).indicator g (x, y)) = fun _ ↦ 0 := by
          ext x; simp [hy]
        rw [hcongr, lintegral_zero]
    simp_rw [hprod_ind, ← Finset.mul_sum]
    congr 1
    rw [← lintegral_indicator ht, lintegral_count, tsum_fintype]
  let r : EuclideanSpace ℝ (Fin n) × Y → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (p z.1 z.2 / (hybridMarginalX p z.1 * hybridMarginalY p z.2))
  have hr_ae : AEMeasurable r (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦
        (hp.integrable y).aemeasurable.div
          ((hp.integrable_hybridMarginalX.aemeasurable).mul_const (hybridMarginalY p y)))
  have hprod_ae : (g * r) =ᵐ[volume.prod Measure.count]
      fun z ↦ ENNReal.ofReal (p z.1 z.2) := by
    refine ae_prod_of_classwise
      (P := fun x y ↦ g (x, y) * r (x, y) = ENNReal.ofReal (p x y)) fun y ↦ ?_
    by_cases hy : hybridMarginalY p y = 0
    · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero (fun x ↦ hp.nonneg x y)
        (hp.integrable y) hy] with x hx
      simp [g, r, hx]
    · refine ae_of_all _ fun x ↦ ?_
      rcases (hp.nonneg x y).eq_or_lt with hpx0 | hpx_pos
      · simp [g, r, ← hpx0]
      · have hpX_pos : 0 < hybridMarginalX p x := hybridMarginalX_pos_of_pos (hp.nonneg x) hpx_pos
        have hden_pos : 0 < hybridMarginalX p x * hybridMarginalY p y :=
          mul_pos hpX_pos (lt_of_le_of_ne (hp.hybridMarginalY_nonneg y) (Ne.symm hy))
        dsimp only [g, r]
        rw [← ENNReal.ofReal_mul hden_pos.le, mul_div_cancel₀ _ hden_pos.ne']
  change μ = ν.withDensity r
  rw [hν_eq, ← withDensity_mul₀ hg_ae hr_ae, withDensity_congr_ae hprod_ae]
  rfl

/-- **Exact bridge between `InformationTheory.mutualInfo (hybridJointMeasure p)` and
`hybridMutualInfo p`**: for every hybrid joint probability density `p` on
`EuclideanSpace ℝ (Fin n) × Y`,
`mutualInfo (hybridJointMeasure p) = ENNReal.ofReal (hybridMutualInfo p)`. -/
theorem mutualInfo_hybridJointMeasure {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    mutualInfo (hybridJointMeasure p) = ENNReal.ofReal (hybridMutualInfo p) := by
  let μ := hybridJointMeasure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_hybridJointMeasure hp
  let ν := μ.fst.prod μ.snd
  let rReal : EuclideanSpace ℝ (Fin n) × Y → ℝ :=
    fun z ↦ p z.1 z.2 / (hybridMarginalX p z.1 * hybridMarginalY p z.2)
  let r : EuclideanSpace ℝ (Fin n) × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (rReal z)
  have hμ_eq : μ = ν.withDensity r := hybridJointMeasure_eq_prod_withDensity hp
  have hμν : μ ≪ ν := by rw [hμ_eq]; exact withDensity_absolutelyContinuous ν r
  have hr_ae_ref : AEMeasurable r (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦
        (hp.integrable y).aemeasurable.div
          ((hp.integrable_hybridMarginalX.aemeasurable).mul_const (hybridMarginalY p y)))
  have hν_ac : ν ≪ volume.prod Measure.count := by
    have hfst : μ.fst ≪ volume := by
      rw [hybridJointMeasure_fst hp]; exact withDensity_absolutelyContinuous _ _
    have hsnd : μ.snd ≪ Measure.count := by
      rw [hybridJointMeasure_snd hp]; exact withDensity_absolutelyContinuous _ _
    exact hfst.prod hsnd
  have hr_ae_ν : AEMeasurable r ν := hr_ae_ref.mono_ac hν_ac
  have hrn_ν : μ.rnDeriv ν =ᵐ[ν] r := by
    rw [hμ_eq]; exact Measure.rnDeriv_withDensity₀ ν hr_ae_ν
  have hrn_μ : μ.rnDeriv ν =ᵐ[μ] r := hμν hrn_ν
  have hllr_μ : llr μ ν =ᵐ[μ] fun z ↦ Real.log (rReal z) := by
    filter_upwards [hrn_μ] with z hz
    change Real.log ((μ.rnDeriv ν) z).toReal = Real.log (rReal z)
    rw [hz]
    have hr_nn : 0 ≤ rReal z :=
      div_nonneg (hp.nonneg z.1 z.2)
        (mul_nonneg (hp.hybridMarginalX_nonneg z.1) (hp.hybridMarginalY_nonneg z.2))
    rw [ENNReal.toReal_ofReal hr_nn]
  have hprod_int := integral_prod_count_of_classwise (f := fun z ↦ p z.1 z.2 * Real.log (rReal z))
    (fun y ↦ integrable_mutualInfo_term hp y)
  have hp_ae : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Y ↦ ENNReal.ofReal (p z.1 z.2))
      (volume.prod Measure.count) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_prod_uncurry fun y ↦ (hp.integrable y).aemeasurable)
  have hlog_int_μ : Integrable (fun z ↦ Real.log (rReal z)) μ := by
    rw [show μ = (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2))
      from rfl, integrable_withDensity_iff_integrable_smul₀' hp_ae
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hprod_int.1.congr (ae_of_all _ fun z ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp.nonneg z.1 z.2), smul_eq_mul]
  have hllr_int : Integrable (llr μ ν) μ := hlog_int_μ.congr hllr_μ.symm
  rw [mutualInfo_def, klDiv_of_ac_of_integrable hμν hllr_int, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  rw [integral_congr_ae hllr_μ,
    show μ = (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2))
      from rfl,
    integral_withDensity_eq_integral_toReal_smul₀ hp_ae
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun z : EuclideanSpace ℝ (Fin n) × Y ↦
      (ENNReal.ofReal (p z.1 z.2)).toReal • Real.log (rReal z)) =
      fun z ↦ p z.1 z.2 * Real.log (rReal z) := funext fun z ↦ by
    rw [ENNReal.toReal_ofReal (hp.nonneg z.1 z.2), smul_eq_mul]
  rw [hcongr, hprod_int.2, hybridMutualInfo_def,
    ← integral_finsetSum Finset.univ fun y _ ↦ integrable_mutualInfo_term hp y]

/-- `mutualInfo (hybridJointMeasure p)` is always finite for any hybrid joint probability density
`p`. -/
theorem mutualInfo_hybridJointMeasure_ne_top {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) : mutualInfo (hybridJointMeasure p) ≠ ∞ := by
  rw [mutualInfo_hybridJointMeasure hp]; exact ENNReal.ofReal_ne_top

/-- Real-valued mutual information of `hybridJointMeasure p` equals `hybridMutualInfo p`. -/
theorem toReal_mutualInfo_hybridJointMeasure {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) :
    (mutualInfo (hybridJointMeasure p)).toReal = hybridMutualInfo p := by
  rw [mutualInfo_hybridJointMeasure hp, ENNReal.toReal_ofReal (hybridMutualInfo_nonneg hp)]

end HybridJointMeasure

end Papers.arxiv_2209_10058

end
