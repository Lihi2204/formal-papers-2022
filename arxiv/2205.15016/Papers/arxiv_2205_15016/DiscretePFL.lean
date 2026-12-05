module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Probabilistic Fuzzy Logic Framework (Experiment ($\star$): Core & Bullets 1–4)

This module formalizes the core discrete probabilistic fuzzy logic (PFL) framework of Section 7
(`frame`), Lemma `\label{help}`, and Bullets 1–4 of Amir Saki and Usef Faghihi, *"A Fundamental
Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning"* (`arXiv:2205.15016v1`), on
genuine measure-theoretic probability spaces `(Ω₀, P)`. (Bullets 5–8 and the Section 7
counterexamples are formalized in `Papers.«arxiv-2205.15016».DiscreteConditional`.)

Given a discrete real-valued random variable `X : Ω₀ → ℝ` supported on a finite set `S : Finset ℝ`,
a base element `xA ∈ S`, and measurable attribute-selection events `E : ℝ → Set Ω₀` with
`P (E xA) = 0`, Experiment ($\star$) selects an outcome of `X` and tests whether it satisfies the
fuzzy attribute, falling back to `xA` when not selected. This induces the binary selection random
variable `xiElem x xA (E x)` and the composite random variable `xiRV X xA E`.

## Main declarations

* `Papers.«arxiv-2205.15016».omegaIsA`, `Papers.«arxiv-2205.15016».xiElem`,
  `Papers.«arxiv-2205.15016».xiRV` — Experiment ($\star$) selection event and random variables.
* `Papers.«arxiv-2205.15016».canonicalMeasure`,
  `Papers.«arxiv-2205.15016».exists_canonical_experiment_star` — canonical product-space
  realization on `↥S × (↥S → Bool)` for arbitrary probability weights and proper fuzzy selection
  probabilities.
* `Papers.«arxiv-2205.15016».condProb_omegaIsA_given_X`,
  `Papers.«arxiv-2205.15016».prob_omegaIsA_eq_sum`,
  `Papers.«arxiv-2205.15016».condProb_xiRV_given_X`,
  `Papers.«arxiv-2205.15016».prob_xiRV_eq_zero_of_notMem`,
  `Papers.«arxiv-2205.15016».prob_xiRV_eq_of_ne_base`,
  `Papers.«arxiv-2205.15016».prob_xiRV_eq_base`,
  `Papers.«arxiv-2205.15016».integral_xiElem`,
  `Papers.«arxiv-2205.15016».integral_xiRV` — core unconditional and conditional laws and
  expectations of Experiment ($\star$).
* `Papers.«arxiv-2205.15016».condExp_eq_add_sum_sub_mul_condProb`,
  `Papers.«arxiv-2205.15016».condExp_eq_sum_mul_condProb`,
  `Papers.«arxiv-2205.15016».condExp_eq_add_tsum_sub_mul_condProb` — centered and uncentered
  conditional expectation decompositions (`\label{help}`) for finite and countable support.
* Conditional distribution and expectation families for Bullets 1–4 of Section 7
  (`condProb_xiElem_given_X`, `condExp_xiElem_given_X`, `condProb_X_given_xiElem`,
  `condProb_X_given_not_event`, `condExp_X_given_xiElem_eq`, `condExp_X_given_xiElem_base`,
  `condProb_xiRV_given_Y`, `condExp_xiRV_given_Y`, `condProb_xiElem_given_xiElem`,
  `condExp_xiElem_given_xiElem`).

## Source correspondence

* Section 7 (`\label{frame}`, lines 457–525): Experiment ($\star$), $\xi_{x,A}$, and $\xi_{X,A}$.
* Lemma `\label{help}` (lines 528–531): `condExp_eq_add_sum_sub_mul_condProb`.
* Section 7, Bullets 1–4 (lines 535–635): conditional probability mass and expectation formulas.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma measureReal_pos_iff_ne_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {s : Set Ω₀} : 0 < μ.real s ↔ μ s ≠ 0 := by
  rw [measureReal_def, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left (measure_lt_top μ s)

private lemma isProbabilityMeasure_cond_of_real_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {s : Set Ω₀} (hs : 0 < P.real s) :
    IsProbabilityMeasure (P[|s]) :=
  cond_isProbabilityMeasure (measureReal_pos_iff_ne_zero.mp hs)

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]

private lemma cond_real_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [cond_real_apply hs t, div_eq_inv_mul]

private lemma cond_real_compl {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {s t : Set Ω₀} (hpos : 0 < P.real s) (ht : MeasurableSet t) :
    (P[|s]).real tᶜ = 1 - (P[|s]).real t := by
  have hprob : IsProbabilityMeasure (P[|s]) := isProbabilityMeasure_cond_of_real_pos hpos
  exact probReal_compl_eq_one_sub ht

private lemma cond_real_eq_of_indep {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s t : Set Ω₀} (hs : MeasurableSet s) (hpos : 0 < P.real s)
    (hind : P.real (t ∩ s) = P.real t * P.real s) : (P[|s]).real t = P.real t := by
  rw [cond_real_div hs t, Set.inter_comm, hind, mul_div_cancel_right₀ _ hpos.ne']

private lemma probReal_inter_add_inter_compl {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (A : Set Ω₀) :
    P.real (A ∩ s) + P.real (A ∩ sᶜ) = P.real A := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ← sdiff_eq, measure_inter_add_sdiff A hs]

private lemma cond_real_chain_two {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {A B : Set Ω₀} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (C : Set Ω₀) : (P[|A ∩ B]).real C * (P[|A]).real B = (P[|A]).real (C ∩ B) := by
  by_cases hAB : P.real (A ∩ B) = 0
  · have hACB : P.real (A ∩ (C ∩ B)) = 0 :=
      le_antisymm
        ((measureReal_mono (s₁ := A ∩ (C ∩ B)) (s₂ := A ∩ B) fun ω hω ↦ ⟨hω.1, hω.2.2⟩).trans
          hAB.le) measureReal_nonneg
    rw [cond_real_apply (hA.inter hB), cond_real_apply hA, cond_real_apply hA, hAB, hACB]; simp
  · have hAB_pos : 0 < P.real (A ∩ B) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hAB)
    have hA_pos : 0 < P.real A := lt_of_lt_of_le hAB_pos (measureReal_mono Set.inter_subset_left)
    have hset : (A ∩ B) ∩ C = A ∩ (C ∩ B) := by ext ω; simp only [mem_inter_iff]; tauto
    rw [cond_real_div (hA.inter hB), cond_real_div hA, cond_real_div hA, hset]
    field_simp [hAB_pos.ne', hA_pos.ne']

private lemma setIntegral_eq_probReal_mul_condExp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (s : Set Ω₀) (f : Ω₀ → ℝ) :
    ∫ ω in s, f ω ∂P = P.real s * ∫ ω, f ω ∂(P[|s]) := by
  have h := P.toNNReal_smul_integral_cond_eq_setIntegral s f (measure_ne_top P s)
  rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h
  exact h.symm

private lemma integrable_of_mem_finset {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Z : Ω₀ → ℝ} {S : Finset ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ S) : Integrable Z μ := by
  refine Integrable.of_bound hZ.aestronglyMeasurable (∑ z ∈ S, ‖z‖) ?_
  filter_upwards with ω
  exact Finset.single_le_sum (f := fun z : ℝ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) (hZ_mem ω)

private lemma indicator_fiber_sum {Ω₀ : Type*} {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ_mem : ∀ ω, Z ω ∈ S) (z₀ : ℝ) (ω : Ω₀) :
    Z ω = z₀ + ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hsum : ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω = Z ω - z₀ := by
    rw [Finset.sum_eq_single (Z ω)]
    · simp
    · intro z _ hne; have hnot : ω ∉ Z ⁻¹' {z} := fun h ↦ hne h.symm; simp [hnot]
    · intro hnot; exact absurd (hZ_mem ω) hnot
  linarith

private lemma integral_eq_add_sum_sub_mul_probReal {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ S) (z₀ : ℝ) :
    ∫ ω, Z ω ∂μ = z₀ + ∑ z ∈ S, (z - z₀) * μ.real (Z ⁻¹' {z}) := by
  have hint : ∀ z ∈ S, Integrable (fun ω ↦ (z - z₀) *
      (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun z _ ↦
    ((integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton z))).const_mul _
  have hfun : Z = fun ω ↦ z₀ + ∑ z ∈ S, (z - z₀) *
      (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω := funext (indicator_fiber_sum hZ_mem z₀)
  calc
    ∫ ω, Z ω ∂μ
        = ∫ ω, (z₀ + ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
          conv_lhs => rw [hfun]
    _ = z₀ + ∑ z ∈ S, (z - z₀) * μ.real (Z ⁻¹' {z}) := by
          rw [integral_add (integrable_const z₀) (integrable_finsetSum S hint),
            integral_const, probReal_univ, one_smul, integral_finsetSum S hint]
          congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [integral_const_mul,
            integral_indicator (hZ (measurableSet_singleton z)),
            setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma measureReal_biUnion_fiber {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {X : Ω₀ → ℝ} (hX : Measurable X) (S : Finset ℝ) (B : ℝ → Set Ω₀)
    (hB : ∀ x ∈ S, MeasurableSet (B x)) :
    μ.real (⋃ x ∈ S, (B x ∩ X ⁻¹' {x})) = ∑ x ∈ S, μ.real (B x ∩ X ⁻¹' {x}) := by
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun x ↦ B x ∩ X ⁻¹' {x}) :=
    fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.2.symm.trans h2.2)
  have hmeas : ∀ x ∈ S, MeasurableSet (B x ∩ X ⁻¹' {x}) :=
    fun x hx ↦ (hB x hx).inter (hX (measurableSet_singleton x))
  rw [measureReal_def, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ _]
  rfl

private lemma toMeasure_real_ofFintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw₀ : ∀ a, 0 ≤ w a)
    (hw₁ : ∑ a : α, ENNReal.ofReal (w a) = 1) (A : Set α) :
    (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁).toMeasure.real A =
      ∑ a : α, A.indicator w a := by
  let p := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hne : ∀ a ∈ Finset.univ, A.indicator (⇑p) a ≠ ⊤ := fun a _ ↦ by
    by_cases ha : a ∈ A <;> simp [ha, PMF.apply_ne_top]
  rw [measureReal_def, PMF.toMeasure_apply (p := p) hmeas, tsum_fintype,
    ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [p, ha, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀ a)]

end Helpers

/-! ### Core Experiment ($\star$) Definitions -/

section CoreDefs

/-- The Experiment ($\star$) event "$\Omega$ is $A$": the set of sample points `ω` where `ω` is
selected with attribute `A` at the value `X ω`. -/
def omegaIsA {Ω₀ : Type*} (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀) : Set Ω₀ := {ω | ω ∈ E (X ω)}

theorem omegaIsA_def {Ω₀ : Type*} (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀) :
    omegaIsA X E = {ω | ω ∈ E (X ω)} := rfl

@[simp, grind =]
theorem mem_omegaIsA_iff {Ω₀ : Type*} (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀) (ω : Ω₀) :
    ω ∈ omegaIsA X E ↔ ω ∈ E (X ω) := Iff.rfl

theorem omegaIsA_eq_biUnion {Ω₀ : Type*} {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX_mem : ∀ ω, X ω ∈ S) (E : ℝ → Set Ω₀) :
    omegaIsA X E = ⋃ x ∈ S, (E x ∩ X ⁻¹' {x}) := by
  ext ω; simp only [mem_omegaIsA_iff, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun hω ↦ ⟨X ω, hX_mem ω, hω, rfl⟩, fun ⟨_, _, hEx, h⟩ ↦ h ▸ hEx⟩

theorem compl_omegaIsA_eq_biUnion {Ω₀ : Type*} {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX_mem : ∀ ω, X ω ∈ S) (E : ℝ → Set Ω₀) :
    (omegaIsA X E)ᶜ = ⋃ x ∈ S, ((E x)ᶜ ∩ X ⁻¹' {x}) := by
  ext ω
  simp only [mem_compl_iff, mem_omegaIsA_iff, mem_iUnion, mem_inter_iff, mem_preimage,
    mem_singleton_iff]
  exact ⟨fun hω ↦ ⟨X ω, hX_mem ω, hω, rfl⟩, fun ⟨_, _, hEx, h⟩ ↦ h ▸ hEx⟩

theorem measurableSet_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀] {X : Ω₀ → ℝ}
    {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) : MeasurableSet (omegaIsA X E) := by
  rw [omegaIsA_eq_biUnion hX_mem E]
  exact Finset.measurableSet_biUnion S fun x _ ↦ (hE x).inter (hX (measurableSet_singleton x))

theorem omegaIsA_inter_preimage {Ω₀ : Type*} (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀) (x : ℝ) :
    omegaIsA X E ∩ X ⁻¹' {x} = E x ∩ X ⁻¹' {x} := by
  ext ω; simp only [mem_inter_iff, mem_omegaIsA_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ ⟨h.2 ▸ h.1, h.2⟩, fun h ↦ ⟨h.2 ▸ h.1, h.2⟩⟩

/-- The binary selection random variable $\xi_{x, A}$ taking value `x` on the selection event
`Ex` and falling back to the base element `xA` on `Exᶜ`. -/
def xiElem {Ω₀ : Type*} (x xA : ℝ) (Ex : Set Ω₀) (ω : Ω₀) : ℝ :=
  @ite ℝ (ω ∈ Ex) (Classical.propDecidable _) x xA

theorem xiElem_def {Ω₀ : Type*} (x xA : ℝ) (Ex : Set Ω₀) (ω : Ω₀) :
    xiElem x xA Ex ω = @ite ℝ (ω ∈ Ex) (Classical.propDecidable _) x xA := rfl

@[simp, grind =]
theorem xiElem_apply {Ω₀ : Type*} (x xA : ℝ) (Ex : Set Ω₀) (ω : Ω₀) :
    xiElem x xA Ex ω = @ite ℝ (ω ∈ Ex) (Classical.propDecidable _) x xA := rfl

theorem measurable_xiElem {Ω₀ : Type*} [MeasurableSpace Ω₀] {x xA : ℝ} {Ex : Set Ω₀}
    (hEx : MeasurableSet Ex) : Measurable (xiElem x xA Ex) :=
  measurable_const.ite hEx measurable_const

theorem integrable_xiElem {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {x xA : ℝ} {Ex : Set Ω₀} (hEx : MeasurableSet Ex) :
    Integrable (xiElem x xA Ex) μ := by
  refine Integrable.of_bound (measurable_xiElem hEx).aestronglyMeasurable (‖x‖ + ‖xA‖) ?_
  filter_upwards with ω; rw [xiElem_apply]; split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem xiElem_preimage_eq_of_ne_base {Ω₀ : Type*} {x xA : ℝ} (hx : x ≠ xA) (Ex : Set Ω₀) :
    xiElem x xA Ex ⁻¹' {x} = Ex := by
  ext ω; simp only [mem_preimage, mem_singleton_iff, xiElem_apply]
  split_ifs with hω
  · simp [hω]
  · simp [hω, hx.symm]

theorem xiElem_preimage_base_of_ne {Ω₀ : Type*} {x xA : ℝ} (hx : x ≠ xA) (Ex : Set Ω₀) :
    xiElem x xA Ex ⁻¹' {xA} = Exᶜ := by
  ext ω; simp only [mem_preimage, mem_singleton_iff, xiElem_apply, mem_compl_iff]
  split_ifs with hω
  · simp [hω, hx]
  · simp [hω]

theorem xiElem_preimage_base_self {Ω₀ : Type*} (xA : ℝ) (Ex : Set Ω₀) :
    xiElem xA xA Ex ⁻¹' {xA} = Set.univ := by ext ω; simp [xiElem_apply]

theorem xiElem_preimage_eq_empty {Ω₀ : Type*} {x xA α : ℝ} (hαx : α ≠ x) (hαA : α ≠ xA)
    (Ex : Set Ω₀) : xiElem x xA Ex ⁻¹' {α} = ∅ := by
  ext ω; simp only [mem_preimage, mem_singleton_iff, xiElem_apply, mem_empty_iff_false, iff_false]
  split_ifs
  · exact hαx.symm
  · exact hαA.symm

theorem xiElem_preimage_base_ae_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {x xA : ℝ} {Ex : Set Ω₀} (hbase : x = xA → P Ex = 0) :
    xiElem x xA Ex ⁻¹' {xA} =ᵐ[P] Exᶜ := by
  by_cases hx : x = xA
  · subst hx; rw [xiElem_preimage_base_self]
    exact (ae_eq_univ.mpr (by simpa using hbase rfl)).symm
  · rw [xiElem_preimage_base_of_ne hx Ex]

/-- At the base element `x = xA` with `P ExA = 0`, `xiElem xA xA ExA` equals `xA` almost surely
(in fact identically), so `P.real (xiElem xA xA ExA ⁻¹' {xA}) = 1`. -/
theorem prob_xiElem_base_eq_base {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (xA : ℝ) (ExA : Set Ω₀) :
    P.real (xiElem xA xA ExA ⁻¹' {xA}) = 1 := by
  rw [xiElem_preimage_base_self, probReal_univ]

/-- At the base element `x = xA`, the expectation of `xiElem xA xA ExA` equals `xA`. -/
theorem integral_xiElem_base {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (xA : ℝ) (ExA : Set Ω₀) :
    ∫ ω, xiElem xA xA ExA ω ∂P = xA := by
  have hfun : xiElem xA xA ExA = fun _ ↦ xA := funext fun ω ↦ by simp [xiElem_apply]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- The Experiment ($\star$) random variable $\xi_{X, A}$, returning `X ω` when `ω ∈ E (X ω)`
and `xA` otherwise. -/
def xiRV {Ω₀ : Type*} (X : Ω₀ → ℝ) (xA : ℝ) (E : ℝ → Set Ω₀) (ω : Ω₀) : ℝ :=
  xiElem (X ω) xA (E (X ω)) ω

theorem xiRV_def {Ω₀ : Type*} (X : Ω₀ → ℝ) (xA : ℝ) (E : ℝ → Set Ω₀) (ω : Ω₀) :
    xiRV X xA E ω = xiElem (X ω) xA (E (X ω)) ω := rfl

@[simp, grind =]
theorem xiRV_apply {Ω₀ : Type*} (X : Ω₀ → ℝ) (xA : ℝ) (E : ℝ → Set Ω₀) (ω : Ω₀) :
    xiRV X xA E ω = @ite ℝ (ω ∈ E (X ω)) (Classical.propDecidable _) (X ω) xA := rfl

theorem xiRV_eq_ite_omegaIsA {Ω₀ : Type*} (X : Ω₀ → ℝ) (xA : ℝ) (E : ℝ → Set Ω₀) (ω : Ω₀) :
    xiRV X xA E ω = @ite ℝ (ω ∈ omegaIsA X E) (Classical.propDecidable _) (X ω) xA := rfl

theorem measurable_xiRV {Ω₀ : Type*} [MeasurableSpace Ω₀] {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) : Measurable (xiRV X xA E) := by
  have hfun : xiRV X xA E =
      fun ω ↦ @ite ℝ (ω ∈ omegaIsA X E) (Classical.propDecidable _) (X ω) xA :=
    funext (xiRV_eq_ite_omegaIsA X xA E)
  rw [hfun]; exact hX.ite (measurableSet_omegaIsA hX hX_mem hE) measurable_const

theorem xiRV_mem_of_mem {Ω₀ : Type*} {X : Ω₀ → ℝ} {S : Finset ℝ} (hX_mem : ∀ ω, X ω ∈ S)
    {xA : ℝ} (hxA : xA ∈ S) (E : ℝ → Set Ω₀) (ω : Ω₀) : xiRV X xA E ω ∈ S := by
  rw [xiRV_apply]; split_ifs
  · exact hX_mem ω
  · exact hxA

theorem integrable_xiRV {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) {xA : ℝ} (hxA : xA ∈ S) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) : Integrable (xiRV X xA E) μ :=
  integrable_of_mem_finset (measurable_xiRV hX hX_mem xA hE) (xiRV_mem_of_mem hX_mem hxA E)

theorem xiRV_preimage_eq_of_ne_base {Ω₀ : Type*} (X : Ω₀ → ℝ) {xA α : ℝ} (hα : α ≠ xA)
    (E : ℝ → Set Ω₀) : xiRV X xA E ⁻¹' {α} = E α ∩ X ⁻¹' {α} := by
  ext ω; simp only [mem_preimage, mem_singleton_iff, xiRV_apply, mem_inter_iff]
  split_ifs with hω
  · exact ⟨fun h ↦ ⟨h ▸ hω, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ absurd h.symm hα, fun h ↦ absurd (h.2 ▸ h.1) hω⟩

theorem xiRV_preimage_base_ae_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (X : Ω₀ → ℝ) (xA : ℝ) {E : ℝ → Set Ω₀} (hE_base : P (E xA) = 0) :
    xiRV X xA E ⁻¹' {xA} =ᵐ[P] (omegaIsA X E)ᶜ := by
  refine measure_mono_null (t := E xA) ?_ hE_base
  intro ω hω
  have hnot : ¬ (xiRV X xA E ω = xA ↔ ω ∉ omegaIsA X E) := by simpa using hω
  by_cases hEω : ω ∈ E (X ω)
  · have h2 : xiRV X xA E ω = X ω := by simp [xiRV_apply, hEω]
    have h3 : X ω = xA := by
      by_contra hne; exact hnot ⟨fun h ↦ absurd (h2.symm.trans h) hne, fun h ↦ absurd hEω h⟩
    rwa [h3] at hEω
  · exact absurd ⟨fun _ (h : ω ∈ omegaIsA X E) ↦ hEω h, fun _ ↦ by simp [xiRV_apply, hEω]⟩ hnot

theorem cond_xiRV_base_eq_cond_compl_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (X : Ω₀ → ℝ) (xA : ℝ) {E : ℝ → Set Ω₀} (hE_base : P (E xA) = 0) :
    P[|xiRV X xA E ⁻¹' {xA}] = P[|(omegaIsA X E)ᶜ] :=
  cond_congr_ae (xiRV_preimage_base_ae_eq X xA hE_base)

theorem cond_inter_xiRV_base_eq_cond_inter_compl_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (X : Ω₀ → ℝ) (xA : ℝ) {E : ℝ → Set Ω₀} (hE_base : P (E xA) = 0)
    (G : Set Ω₀) : P[|G ∩ xiRV X xA E ⁻¹' {xA}] = P[|G ∩ (omegaIsA X E)ᶜ] :=
  cond_congr_ae (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
    (xiRV_preimage_base_ae_eq X xA hE_base))

end CoreDefs

/-! ### Canonical Product-Space Realization on `↥S × (↥S → Bool)` -/

section CanonicalRealization

/-- The canonical discrete random variable `X (s, b) = (s : ℝ)` on `↥S × (↥S → Bool)`. -/
def canonicalRV (S : Finset ℝ) (p : ↥S × (↥S → Bool)) : ℝ := (p.1 : ℝ)

theorem canonicalRV_def (S : Finset ℝ) (p : ↥S × (↥S → Bool)) :
    canonicalRV S p = (p.1 : ℝ) := rfl

@[simp, grind =]
theorem canonicalRV_apply (S : Finset ℝ) (p : ↥S × (↥S → Bool)) :
    canonicalRV S p = (p.1 : ℝ) := rfl

theorem measurable_canonicalRV (S : Finset ℝ) : Measurable (canonicalRV S) :=
  measurable_subtype_coe.comp measurable_fst

theorem canonicalRV_mem (S : Finset ℝ) (p : ↥S × (↥S → Bool)) : canonicalRV S p ∈ S := p.1.2

/-- The raw Bernoulli coordinate event `{(s, b) | b ⟨x, hx⟩ = true}` on `↥S × (↥S → Bool)`. -/
def canonicalRawEvent (S : Finset ℝ) (x : ℝ) : Set (↥S × (↥S → Bool)) :=
  if hx : x ∈ S then {p | p.2 ⟨x, hx⟩ = true} else ∅

theorem canonicalRawEvent_def (S : Finset ℝ) (x : ℝ) :
    canonicalRawEvent S x = if hx : x ∈ S then {p | p.2 ⟨x, hx⟩ = true} else ∅ := rfl

/-- The canonical attribute-selection event `E x` on `↥S × (↥S → Bool)`, equal to `∅` at `x = xA`
and `{p | p.2 ⟨x, hx⟩ = true}` for `x ∈ S \ {xA}`. -/
def canonicalEvent (S : Finset ℝ) (xA x : ℝ) : Set (↥S × (↥S → Bool)) :=
  if hx : x ∈ S then (if x = xA then ∅ else {p | p.2 ⟨x, hx⟩ = true}) else ∅

theorem canonicalEvent_def (S : Finset ℝ) (xA x : ℝ) :
    canonicalEvent S xA x =
      if hx : x ∈ S then (if x = xA then ∅ else {p | p.2 ⟨x, hx⟩ = true}) else ∅ := rfl

@[simp, grind =]
theorem canonicalEvent_base (S : Finset ℝ) (xA : ℝ) : canonicalEvent S xA xA = ∅ := by
  simp [canonicalEvent_def]

theorem canonicalEvent_of_ne_base (S : Finset ℝ) {xA x : ℝ} (hx : x ∈ S) (hne : x ≠ xA) :
    canonicalEvent S xA x = {p | p.2 ⟨x, hx⟩ = true} := by
  simp [canonicalEvent_def, hx, hne]

theorem measurableSet_canonicalEvent (S : Finset ℝ) (xA x : ℝ) :
    MeasurableSet (canonicalEvent S xA x) := (Set.toFinite _).measurableSet

/-- Joint weight function on `↥S × (↥S → Bool)` for the canonical product realization. -/
def canonicalWeight (S : Finset ℝ) (w : ↥S → ℝ) (φ : ↥S → ℝ)
    (p : ↥S × (↥S → Bool)) : ℝ :=
  w p.1 * ∏ t : ↥S, if p.2 t = true then φ t else 1 - φ t

private lemma canonicalWeight_nonneg (S : Finset ℝ) {w : ↥S → ℝ} (hw₀ : ∀ s, 0 ≤ w s)
    {φ : ↥S → ℝ} (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) (p : ↥S × (↥S → Bool)) :
    0 ≤ canonicalWeight S w φ p := by
  refine mul_nonneg (hw₀ p.1) (Finset.prod_nonneg fun t _ ↦ ?_); split_ifs
  · exact hφ₀ t
  · linarith [hφ₁ t]

private lemma sum_bool_prod_eq_one (S : Finset ℝ) (φ : ↥S → ℝ) :
    ∑ b : ↥S → Bool, ∏ t : ↥S, (if b t = true then φ t else 1 - φ t) = 1 := by
  rw [← Fintype.prod_sum fun (t : ↥S) (c : Bool) ↦ if c = true then φ t else 1 - φ t]
  exact Finset.prod_eq_one fun t _ ↦ by rw [Fintype.sum_bool]; simp

private lemma sum_bool_prod_indicator_eq (S : Finset ℝ) (φ : ↥S → ℝ) (s₀ : ↥S) :
    ∑ b : ↥S → Bool, (if b s₀ = true then ∏ t : ↥S, (if b t = true then φ t else 1 - φ t) else 0) =
      φ s₀ := by
  classical
  let g : ↥S → Bool → ℝ := fun t c ↦
    if t = s₀ then (if c = true then φ t else 0) else (if c = true then φ t else 1 - φ t)
  have hterm : ∀ b : ↥S → Bool,
      (if b s₀ = true then ∏ t : ↥S, (if b t = true then φ t else 1 - φ t) else 0) =
        ∏ t : ↥S, g t (b t) := by
    intro b; by_cases hb : b s₀ = true
    · simp only [hb, ite_true]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      by_cases ht : t = s₀
      · subst ht; simp [g, hb]
      · simp [g, ht]
    · simp only [hb]; symm
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      have hbf : b s₀ = false := Bool.eq_false_iff.mpr hb
      simp [g, hbf]
  simp_rw [hterm]; rw [← Fintype.prod_sum g]
  have hcol : ∀ t : ↥S, ∑ c : Bool, g t c = if t = s₀ then φ s₀ else 1 := by
    intro t; rw [Fintype.sum_bool]; by_cases ht : t = s₀
    · subst ht; simp [g]
    · simp [g, ht]
  simp_rw [hcol, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Normalization of `canonicalWeight` over `↥S × (↥S → Bool)`. -/
theorem sum_canonicalWeight_eq_one (S : Finset ℝ) {w : ↥S → ℝ} (hw₀ : ∀ s, 0 ≤ w s)
    (hw₁ : ∑ s, w s = 1) {φ : ↥S → ℝ} (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) :
    ∑ p : ↥S × (↥S → Bool), ENNReal.ofReal (canonicalWeight S w φ p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ canonicalWeight_nonneg S hw₀ hφ₀ hφ₁ p]
  have hsum : ∑ p : ↥S × (↥S → Bool), canonicalWeight S w φ p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [canonicalWeight, ← Finset.mul_sum, sum_bool_prod_eq_one, mul_one]; exact hw₁
  rw [hsum, ENNReal.ofReal_one]

/-- The canonical probability mass function on `↥S × (↥S → Bool)` with `X`-law `w` and
independent Bernoulli attribute indicators with probabilities `φ`. -/
def canonicalPMF (S : Finset ℝ) (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) : PMF (↥S × (↥S → Bool)) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (canonicalWeight S w φ p))
    (sum_canonicalWeight_eq_one S hw₀ hw₁ hφ₀ hφ₁)

/-- The canonical probability measure on `↥S × (↥S → Bool)` realizing Experiment ($\star$). -/
def canonicalMeasure (S : Finset ℝ) (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) : Measure (↥S × (↥S → Bool)) :=
  (canonicalPMF S w hw₀ hw₁ φ hφ₀ hφ₁).toMeasure

/-- `canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁` is a probability measure. -/
instance canonicalMeasure_isProbabilityMeasure (S : Finset ℝ) (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s)
    (hw₁ : ∑ s, w s = 1) (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) :
    IsProbabilityMeasure (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma sum_bool_rawEvent_fiber (S : Finset ℝ) (w : ↥S → ℝ) (φ : ↥S → ℝ) {x : ℝ}
    (hx : x ∈ S) (s : ↥S) :
    (∑ b : ↥S → Bool, (canonicalRawEvent S x).indicator (canonicalWeight S w φ) (s, b)) =
      w s * φ ⟨x, hx⟩ := by
  classical
  have hterm : ∀ b : ↥S → Bool,
      (canonicalRawEvent S x).indicator (canonicalWeight S w φ) (s, b) =
        w s * (if b ⟨x, hx⟩ = true
          then ∏ t : ↥S, (if b t = true then φ t else 1 - φ t) else 0) := by
    intro b; by_cases hb : b ⟨x, hx⟩ = true
    · have hmem : (s, b) ∈ canonicalRawEvent S x := by simp [canonicalRawEvent_def, hx, hb]
      rw [Set.indicator_of_mem hmem, canonicalWeight, ite_eq_left hb]
    · have hnot : (s, b) ∉ canonicalRawEvent S x := by simp [canonicalRawEvent_def, hx, hb]
      rw [Set.indicator_of_notMem hnot, ite_eq_right hb, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum, sum_bool_prod_indicator_eq]

theorem canonicalMeasure_real_rv (S : Finset ℝ) (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s)
    (hw₁ : ∑ s, w s = 1) (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) (s : ↥S) :
    (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real (canonicalRV S ⁻¹' {(s : ℝ)}) = w s := by
  rw [canonicalMeasure, canonicalPMF,
    toMeasure_real_ofFintype _ (canonicalWeight_nonneg S hw₀ hφ₀ hφ₁), Fintype.sum_prod_type,
    Finset.sum_eq_single s]
  · have hmem : ∀ b : ↥S → Bool, (s, b) ∈ canonicalRV S ⁻¹' {(s : ℝ)} := fun _ ↦ rfl
    simp_rw [Set.indicator_of_mem (hmem _), canonicalWeight, ← Finset.mul_sum,
      sum_bool_prod_eq_one, mul_one]
  · intro s' _ hne
    have hnot : ∀ b : ↥S → Bool, (s', b) ∉ canonicalRV S ⁻¹' {(s : ℝ)} :=
      fun _ h ↦ hne (Subtype.ext h)
    simp_rw [Set.indicator_of_notMem (hnot _), Finset.sum_const_zero]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

theorem canonicalMeasure_real_rawEvent (S : Finset ℝ) (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s)
    (hw₁ : ∑ s, w s = 1) (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1)
    {x : ℝ} (hx : x ∈ S) :
    (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real (canonicalRawEvent S x) = φ ⟨x, hx⟩ := by
  rw [canonicalMeasure, canonicalPMF,
    toMeasure_real_ofFintype _ (canonicalWeight_nonneg S hw₀ hφ₀ hφ₁), Fintype.sum_prod_type]
  simp_rw [sum_bool_rawEvent_fiber S w φ hx, ← Finset.sum_mul, hw₁, one_mul]

theorem canonicalMeasure_real_event (S : Finset ℝ) {xA : ℝ} (hxA : xA ∈ S)
    (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) (hφ_base : φ ⟨xA, hxA⟩ = 0)
    {x : ℝ} (hx : x ∈ S) :
    (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real (canonicalEvent S xA x) = φ ⟨x, hx⟩ := by
  by_cases hne : x = xA
  · subst hne; rw [canonicalEvent_base, measureReal_empty, hφ_base]
  · have heq : canonicalEvent S xA x = canonicalRawEvent S x := by
      simp [canonicalEvent_of_ne_base S hx hne, canonicalRawEvent_def, hx]
    rw [heq, canonicalMeasure_real_rawEvent S w hw₀ hw₁ φ hφ₀ hφ₁ hx]

theorem canonicalMeasure_real_event_inter_rv (S : Finset ℝ) {xA : ℝ} (hxA : xA ∈ S)
    (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) (hφ_base : φ ⟨xA, hxA⟩ = 0)
    (x y : ℝ) :
    (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real
      (canonicalEvent S xA x ∩ canonicalRV S ⁻¹' {y}) =
    (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real (canonicalEvent S xA x) *
      (canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁).real (canonicalRV S ⁻¹' {y}) := by
  by_cases hy : y ∈ S
  · by_cases hx : x ∈ S
    · by_cases hne : x = xA
      · subst hne; simp [canonicalEvent_base]
      · rw [canonicalMeasure_real_event S hxA w hw₀ hw₁ φ hφ₀ hφ₁ hφ_base hx,
          canonicalMeasure_real_rv S w hw₀ hw₁ φ hφ₀ hφ₁ ⟨y, hy⟩,
          canonicalMeasure, canonicalPMF,
          toMeasure_real_ofFintype _ (canonicalWeight_nonneg S hw₀ hφ₀ hφ₁),
          Fintype.sum_prod_type, Finset.sum_eq_single ⟨y, hy⟩]
        · have heq : ∀ b : ↥S → Bool,
              (canonicalEvent S xA x ∩ canonicalRV S ⁻¹' {y}).indicator
                (canonicalWeight S w φ) (⟨y, hy⟩, b) =
              (canonicalRawEvent S x).indicator (canonicalWeight S w φ) (⟨y, hy⟩, b) := by
            intro b
            by_cases hb : b ⟨x, hx⟩ = true
            · have h1 : (⟨y, hy⟩, b) ∈ canonicalEvent S xA x ∩ canonicalRV S ⁻¹' {y} := by
                simp [canonicalEvent_of_ne_base S hx hne, hb]
              have h2 : (⟨y, hy⟩, b) ∈ canonicalRawEvent S x := by
                simp [canonicalRawEvent_def, hx, hb]
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            · have h1 : (⟨y, hy⟩, b) ∉ canonicalEvent S xA x ∩ canonicalRV S ⁻¹' {y} := by
                simp [canonicalEvent_of_ne_base S hx hne, hb]
              have h2 : (⟨y, hy⟩, b) ∉ canonicalRawEvent S x := by
                simp [canonicalRawEvent_def, hx, hb]
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          simp_rw [heq, sum_bool_rawEvent_fiber S w φ hx ⟨y, hy⟩, mul_comm]
        · intro s' _ hs'
          have hnot : ∀ b : ↥S → Bool,
              (s', b) ∉ canonicalEvent S xA x ∩ canonicalRV S ⁻¹' {y} :=
            fun _ h ↦ hs' (Subtype.ext h.2)
          simp_rw [Set.indicator_of_notMem (hnot _), Finset.sum_const_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hempty : canonicalEvent S xA x = ∅ := by simp [canonicalEvent_def, hx]
      simp [hempty]
  · have hempty : canonicalRV S ⁻¹' {y} = ∅ := by
      ext p; simp only [mem_preimage, canonicalRV_apply, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      rintro rfl; exact hy p.1.2
    simp [hempty]

/-- Canonical product-space realization of Experiment ($\star$) on `↥S × (↥S → Bool)`: for any
finite support `S`, base point `xA ∈ S`, probability weights `w`, and proper fuzzy selection
probabilities `φ` with `φ ⟨xA, hxA⟩ = 0`, there exist a probability measure `P` and measurable
selection events `E` on `↥S × (↥S → Bool)` realizing `X (s, b) = (s : ℝ)` with law `w`, `E xA = ∅`,
`E x = {(s, b) | b ⟨x, hx⟩ = true}` for `x ∈ S \ {xA}`, `P.real (E x) = φ ⟨x, hx⟩`, and `E x`
independent of `X`. -/
theorem exists_canonical_experiment_star (S : Finset ℝ) {xA : ℝ} (hxA : xA ∈ S)
    (w : ↥S → ℝ) (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (φ : ↥S → ℝ) (hφ₀ : ∀ s, 0 ≤ φ s) (hφ₁ : ∀ s, φ s ≤ 1) (hφ_base : φ ⟨xA, hxA⟩ = 0) :
    ∃ (P : Measure (↥S × (↥S → Bool))) (E : ℝ → Set (↥S × (↥S → Bool))),
      IsProbabilityMeasure P ∧
      (∀ x, MeasurableSet (E x)) ∧
      E xA = ∅ ∧
      (∀ s : ↥S, P.real (canonicalRV S ⁻¹' {(s : ℝ)}) = w s) ∧
      (∀ {x : ℝ} (hx : x ∈ S), x ≠ xA → E x = {p | p.2 ⟨x, hx⟩ = true}) ∧
      (∀ {x : ℝ} (hx : x ∈ S), P.real (E x) = φ ⟨x, hx⟩) ∧
      (∀ x y : ℝ, P.real (E x ∩ canonicalRV S ⁻¹' {y}) =
        P.real (E x) * P.real (canonicalRV S ⁻¹' {y})) :=
  ⟨canonicalMeasure S w hw₀ hw₁ φ hφ₀ hφ₁, canonicalEvent S xA,
    canonicalMeasure_isProbabilityMeasure S w hw₀ hw₁ φ hφ₀ hφ₁,
    measurableSet_canonicalEvent S xA,
    canonicalEvent_base S xA,
    canonicalMeasure_real_rv S w hw₀ hw₁ φ hφ₀ hφ₁,
    fun hx hne ↦ canonicalEvent_of_ne_base S hx hne,
    canonicalMeasure_real_event S hxA w hw₀ hw₁ φ hφ₀ hφ₁ hφ_base,
    canonicalMeasure_real_event_inter_rv S hxA w hw₀ hw₁ φ hφ₀ hφ₁ hφ_base⟩

end CanonicalRealization

/-! ### Core Experiment ($\star$) Probability and Expectation Formulas -/

section CoreFormulas

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

private lemma integral_xiRV_probReal {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ)
    {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) :
    ∫ ω, xiRV X xA E ω ∂μ = xA + ∑ x ∈ S, (x - xA) * μ.real (E x ∩ X ⁻¹' {x}) := by
  have hint : ∀ x ∈ S, Integrable (fun ω ↦
      (x - xA) * (E x ∩ X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun x _ ↦
    ((integrable_const (1 : ℝ)).indicator
      ((hE x).inter (hX (measurableSet_singleton x)))).const_mul _
  have hfun : xiRV X xA E = fun ω ↦
      xA + ∑ x ∈ S, (x - xA) * (E x ∩ X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hsum : ∑ x ∈ S, (x - xA) * (E x ∩ X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω =
        (X ω - xA) * (E (X ω) ∩ X ⁻¹' {X ω}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      rw [Finset.sum_eq_single (X ω)]
      · intro x _ hne; have hnot : ω ∉ E x ∩ X ⁻¹' {x} := fun h ↦ hne h.2.symm; simp [hnot]
      · intro hnot; exact absurd (hX_mem ω) hnot
    rw [hsum, xiRV_apply]
    by_cases hEω : ω ∈ E (X ω)
    · have hmem : ω ∈ E (X ω) ∩ X ⁻¹' {X ω} := ⟨hEω, rfl⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hEω]; ring
    · have hnot : ω ∉ E (X ω) ∩ X ⁻¹' {X ω} := fun h ↦ hEω h.1
      rw [Set.indicator_of_notMem hnot, ite_eq_right hEω]; ring
  calc
    ∫ ω, xiRV X xA E ω ∂μ
        = ∫ ω, (xA + ∑ x ∈ S, (x - xA) * (E x ∩ X ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
          conv_lhs => rw [hfun]
    _ = xA + ∑ x ∈ S, (x - xA) * μ.real (E x ∩ X ⁻¹' {x}) := by
          rw [integral_add (integrable_const xA) (integrable_finsetSum S hint),
            integral_const, probReal_univ, one_smul, integral_finsetSum S hint]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [integral_const_mul,
            integral_indicator ((hE x).inter (hX (measurableSet_singleton x))),
            setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

/-- Conditional probability of $\Omega \text{ is } A$ given $X = x$:
$\mathbb{P}(\Omega \text{ is } A \mid X = x) = \mathbb{P}(x \text{ is } A)$. -/
theorem condProb_omegaIsA_given_X {P : Measure Ω₀} {X : Ω₀ → ℝ}
    {E : ℝ → Set Ω₀} {x : ℝ} (hX : Measurable X) (hx_pos : 0 < P.real (X ⁻¹' {x}))
    (hind : P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|X ⁻¹' {x}]).real (omegaIsA X E) = P.real (E x) := by
  rw [cond_real_div (hX (measurableSet_singleton x)), Set.inter_comm,
    omegaIsA_inter_preimage, hind, mul_div_cancel_right₀ _ hx_pos.ne']

/-- Total probability of $\Omega \text{ is } A$:
$\mathbb{P}(\Omega \text{ is } A) = \sum_{x \in S} \mathbb{P}(x \text{ is } A)\mathbb{P}(X = x)$. -/
theorem prob_omegaIsA_eq_sum {P : Measure Ω₀} [IsFiniteMeasure P] {X : Ω₀ → ℝ}
    {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    P.real (omegaIsA X E) = ∑ x ∈ S, P.real (E x) * P.real (X ⁻¹' {x}) := by
  rw [omegaIsA_eq_biUnion hX_mem E, measureReal_biUnion_fiber hX S E (fun x _ ↦ hE x)]
  exact Finset.sum_congr rfl hind

/-- Conditional law of $\xi_{X,A}$ given $X = x$ in terms of $\xi_{x,A}$, without independence:
$\mathbb{P}(\xi_{X,A} = \alpha \mid X = x) = \mathbb{P}(\xi_{x,A} = \alpha \mid X = x)$. -/
theorem condProb_xiRV_given_X_eq_condProb_xiElem {P : Measure Ω₀}
    {X : Ω₀ → ℝ} (hX : Measurable X) (x xA α : ℝ) (E : ℝ → Set Ω₀) :
    (P[|X ⁻¹' {x}]).real (xiRV X xA E ⁻¹' {α}) =
      (P[|X ⁻¹' {x}]).real (xiElem x xA (E x) ⁻¹' {α}) := by
  have hfib := hX (measurableSet_singleton x)
  rw [cond_real_apply hfib, cond_real_apply hfib]; congr 2; ext ω
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, xiRV_apply, xiElem_apply]
  exact ⟨fun h ↦ ⟨h.1, h.1 ▸ h.2⟩, fun h ↦ ⟨h.1, h.1 ▸ h.2⟩⟩

/-- Conditional law of $\xi_{X,A}$ given $X = x$ under independence of $E_x$ and $X = x$:
$\mathbb{P}(\xi_{X,A} = \alpha \mid X = x) = \mathbb{P}(\xi_{x,A} = \alpha)$. -/
theorem condProb_xiRV_given_X {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → ℝ}
    (hX : Measurable X) {x : ℝ} (xA α : ℝ) {E : ℝ → Set Ω₀} (hEx : MeasurableSet (E x))
    (hx_pos : 0 < P.real (X ⁻¹' {x}))
    (hind : P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|X ⁻¹' {x}]).real (xiRV X xA E ⁻¹' {α}) = P.real (xiElem x xA (E x) ⁻¹' {α}) := by
  rw [condProb_xiRV_given_X_eq_condProb_xiElem hX x xA α E]
  have hfib := hX (measurableSet_singleton x)
  by_cases hαx : α = x
  · subst hαx; by_cases hbase : α = xA
    · subst hbase; rw [xiElem_preimage_base_self]
      have hprob : IsProbabilityMeasure (P[|X ⁻¹' {α}]) :=
        isProbabilityMeasure_cond_of_real_pos hx_pos
      simp
    · rw [xiElem_preimage_eq_of_ne_base hbase (E α)]
      exact cond_real_eq_of_indep hfib hx_pos hind
  · by_cases hαA : α = xA
    · subst hαA
      rw [xiElem_preimage_base_of_ne (Ne.symm hαx) (E x),
        cond_real_compl hx_pos hEx, probReal_compl_eq_one_sub hEx,
        cond_real_eq_of_indep hfib hx_pos hind]
    · rw [xiElem_preimage_eq_empty hαx hαA (E x)]; simp

/-- Outside the support `S`, $\mathbb{P}(\xi_{X,A} = \alpha) = 0$. -/
theorem prob_xiRV_eq_zero_of_notMem (P : Measure Ω₀) {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX_mem : ∀ ω, X ω ∈ S) {xA : ℝ} (hxA : xA ∈ S) (E : ℝ → Set Ω₀) {α : ℝ} (hα : α ∉ S) :
    P.real (xiRV X xA E ⁻¹' {α}) = 0 := by
  have hempty : xiRV X xA E ⁻¹' {α} = ∅ := by
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h ↦ hα (h ▸ xiRV_mem_of_mem hX_mem hxA E ω)
  rw [hempty, measureReal_empty]

/-- For $\alpha \neq x_A$, $\mathbb{P}(\xi_{X,A} = \alpha) =
\mathbb{P}(\alpha \text{ is } A)\mathbb{P}(X = \alpha)$. -/
theorem prob_xiRV_eq_of_ne_base (P : Measure Ω₀) {X : Ω₀ → ℝ} {xA α : ℝ}
    (hα : α ≠ xA) (E : ℝ → Set Ω₀)
    (hind : P.real (E α ∩ X ⁻¹' {α}) = P.real (E α) * P.real (X ⁻¹' {α})) :
    P.real (xiRV X xA E ⁻¹' {α}) = P.real (E α) * P.real (X ⁻¹' {α}) := by
  rw [xiRV_preimage_eq_of_ne_base X hα E, hind]

/-- Probability of selecting the base element:
$\mathbb{P}(\xi_{X,A} = x_A) = 1 - \mathbb{P}(\Omega \text{ is } A)$. -/
theorem prob_xiRV_eq_base {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → ℝ}
    {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hE_base : P (E xA) = 0) :
    P.real (xiRV X xA E ⁻¹' {xA}) = 1 - P.real (omegaIsA X E) := by
  rw [measureReal_def, measure_congr (xiRV_preimage_base_ae_eq X xA hE_base), ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_omegaIsA hX hX_mem hE)]

/-- Expectation of the binary random variable $\xi_{x,A}$:
$\mathbb{E}(\xi_{x,A}) = x_A + (x - x_A)\mathbb{P}(x \text{ is } A)$. -/
theorem integral_xiElem {P : Measure Ω₀} [IsProbabilityMeasure P] (x xA : ℝ) {Ex : Set Ω₀}
    (hEx : MeasurableSet Ex) :
    ∫ ω, xiElem x xA Ex ω ∂P = xA + (x - xA) * P.real Ex := by
  have hfun : xiElem x xA Ex = fun ω ↦ xA + Ex.indicator (fun _ ↦ x - xA) ω :=
    funext fun ω ↦ by by_cases hω : ω ∈ Ex <;> simp [xiElem_apply, hω]
  rw [hfun, integral_add (integrable_const xA) ((integrable_const (x - xA)).indicator hEx),
    integral_const, probReal_univ, one_smul, integral_indicator hEx, setIntegral_const,
    smul_eq_mul, measureReal_def, mul_comm]

/-- Unconditional expectation of $\xi_{X,A}$ without independence:
$\mathbb{E}(\xi_{X,A}) =
x_A + \sum_{x \in S} (x - x_A)\mathbb{P}((x \text{ is } A) \cap (X = x))$. -/
theorem integral_xiRV_uncond {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → ℝ}
    {S : Finset ℝ} (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) :
    ∫ ω, xiRV X xA E ω ∂P = xA + ∑ x ∈ S, (x - xA) * P.real (E x ∩ X ⁻¹' {x}) :=
  integral_xiRV_probReal hX hX_mem xA hE

/-- Expectation of $\xi_{X,A}$ under fiberwise independence of $E_x$ and $X = x$:
$\mathbb{E}(\xi_{X,A}) =
x_A + \sum_{x \in S} (x - x_A)\mathbb{P}(x \text{ is } A)\mathbb{P}(X = x)$. -/
theorem integral_xiRV {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    ∫ ω, xiRV X xA E ω ∂P = xA + ∑ x ∈ S, (x - xA) * P.real (E x) * P.real (X ⁻¹' {x}) := by
  rw [integral_xiRV_uncond hX hX_mem xA hE]
  congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [hind x hx, mul_assoc]

end CoreFormulas

/-! ### Conditional Expectation Decomposition Lemma (`\label{help}`) -/

section HelpLemma

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- Centered conditional expectation decomposition for a discrete real-valued random variable `Z`
supported on `S`:
$\mathbb{E}(Z \mid F) = z_0 + \sum_{z \in S} (z - z_0)\mathbb{P}(Z = z \mid F)$. -/
theorem condExp_eq_add_sum_sub_mul_condProb {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ S) {F : Set Ω₀}
    (hF_pos : 0 < P.real F) (z₀ : ℝ) :
    ∫ ω, Z ω ∂(P[|F]) = z₀ + ∑ z ∈ S, (z - z₀) * (P[|F]).real (Z ⁻¹' {z}) := by
  have hprob : IsProbabilityMeasure (P[|F]) := isProbabilityMeasure_cond_of_real_pos hF_pos
  exact integral_eq_add_sum_sub_mul_probReal hZ hZ_mem z₀

/-- Uncentered conditional expectation formula (`z₀ = 0` specialization):
$\mathbb{E}(Z \mid F) = \sum_{z \in S} z\,\mathbb{P}(Z = z \mid F)$. -/
theorem condExp_eq_sum_mul_condProb {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ S) {F : Set Ω₀} (hF_pos : 0 < P.real F) :
    ∫ ω, Z ω ∂(P[|F]) = ∑ z ∈ S, z * (P[|F]).real (Z ⁻¹' {z}) := by
  rw [condExp_eq_add_sum_sub_mul_condProb hZ hZ_mem hF_pos 0]; simp

/-- Centered conditional expectation decomposition for a discrete real-valued random variable `Z`
supported on a countable family `v : ι → ℝ`:
$\mathbb{E}(Z \mid F) = z_0 + \sum_{i \in \iota} (v_i - z_0)\mathbb{P}(Z = v_i \mid F)$. -/
theorem condExp_eq_add_tsum_sub_mul_condProb {ι : Type*} [Countable ι]
    {Z : Ω₀ → ℝ} {v : ι → ℝ} (hv_inj : Function.Injective v)
    (hZ : Measurable Z) (hZ_mem : ∀ ω, ∃ i, Z ω = v i) {F : Set Ω₀} (hF_pos : 0 < P.real F)
    (hInt : Integrable Z (P[|F])) (z₀ : ℝ) :
    ∫ ω, Z ω ∂(P[|F]) = z₀ + ∑' i, (v i - z₀) * (P[|F]).real (Z ⁻¹' {v i}) := by
  have hprob : IsProbabilityMeasure (P[|F]) := isProbabilityMeasure_cond_of_real_pos hF_pos
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Z ⁻¹' {v i}) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ hij (hv_inj (hi.symm.trans hj))
  have huniv : (⋃ i : ι, Z ⁻¹' {v i}) = Set.univ := by
    ext ω; simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact hZ_mem ω
  let G : ι → Ω₀ → ℝ := fun i ω ↦ (v i - z₀) * (Z ⁻¹' {v i}).indicator (fun _ ↦ (1 : ℝ)) ω
  have hG_int : ∀ i : ι, Integrable (G i) (P[|F]) := fun i ↦
    ((integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton (v i)))).const_mul _
  have hG_sum : ∀ ω : Ω₀, (∑' i, G i ω) = Z ω - z₀ := fun ω ↦ by
    obtain ⟨i₀, hi₀⟩ := hZ_mem ω
    have h0 : ∀ i ≠ i₀, G i ω = 0 := fun i hi ↦ by
      have hnot : ω ∉ Z ⁻¹' {v i} := fun h ↦ hi (hv_inj (h.symm.trans hi₀))
      simp [G, hnot]
    rw [tsum_eq_single i₀ h0]
    simp [G, hi₀]
  have hZ_sub : Integrable (fun ω ↦ Z ω - z₀) (P[|F]) := hInt.sub (integrable_const z₀)
  have hG_norm : ∀ i : ι, ∫ ω, ‖G i ω‖ ∂(P[|F]) =
      ∫ ω in Z ⁻¹' {v i}, ‖Z ω - z₀‖ ∂(P[|F]) := fun i ↦ by
    have hfun : (fun ω ↦ ‖G i ω‖) = (Z ⁻¹' {v i}).indicator (fun ω ↦ ‖Z ω - z₀‖) := by
      ext ω; by_cases hω : ω ∈ Z ⁻¹' {v i}
      · have hZω : Z ω = v i := hω
        simp [G, hω, hZω]
      · simp [G, hω]
    rw [hfun, integral_indicator (hZ (measurableSet_singleton (v i)))]
  have hnorm_sum : Summable fun i ↦ ∫ ω, ‖G i ω‖ ∂(P[|F]) := by
    simp_rw [hG_norm]
    have hfin := hZ_sub.norm.integrableOn (s := ⋃ i, Z ⁻¹' {v i})
    exact (hasSum_integral_iUnion (fun i ↦ hZ (measurableSet_singleton (v i))) hdisj hfin).summable
  have htsum := (integral_tsum_of_summable_integral_norm hG_int hnorm_sum).symm
  have hG_eval : ∀ i : ι,
      ∫ ω, G i ω ∂(P[|F]) = (v i - z₀) * (P[|F]).real (Z ⁻¹' {v i}) := fun i ↦ by
    simp only [G, integral_const_mul, integral_indicator (hZ (measurableSet_singleton (v i))),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  simp_rw [hG_eval, hG_sum] at htsum
  rw [integral_sub hInt (integrable_const z₀), integral_const, probReal_univ, one_smul] at htsum
  linarith

end HelpLemma

/-! ### Conditional Distribution and Expectation Families (Bullets 1–4) -/

section Bullet1

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Bullet 1 (conditional distribution)**: piecewise law of $\xi_{y,B}$ given $X = \alpha$. -/
theorem condProb_xiElem_given_X {P : Measure Ω₀} (X : Ω₀ → ℝ)
    (y yB α β : ℝ) {EyB : Set Ω₀} (h_base : y = yB → P EyB = 0) :
    (P[|X ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {β}) =
      if β = y ∧ y ≠ yB then (P[|X ⁻¹' {α}]).real EyB
      else if β = yB then (P[|X ⁻¹' {α}]).real EyBᶜ
      else 0 := by
  split_ifs with h1 h2
  · rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]
  · rw [h2, measureReal_def,
      measure_congr (cond_absolutelyContinuous (xiElem_preimage_base_ae_eq h_base)),
      ← measureReal_def]
  · have hβy : β ≠ y := fun h ↦ h1 ⟨h, fun hy ↦ h2 (h.trans hy)⟩
    rw [xiElem_preimage_eq_empty hβy h2 EyB, measureReal_empty]

/-- **Bullet 1 (complement form at base)**: $\mathbb{P}(\xi_{y,B} = y_B \mid X = \alpha) =
1 - \mathbb{P}(y \text{ is } B \mid X = \alpha)$. -/
theorem condProb_xiElem_given_X_base_eq_one_sub {P : Measure Ω₀} [IsProbabilityMeasure P]
    (X : Ω₀ → ℝ) (y yB α : ℝ) {EyB : Set Ω₀} (hEyB : MeasurableSet EyB)
    (hα : 0 < P.real (X ⁻¹' {α})) (h_base : y = yB → P EyB = 0) :
    (P[|X ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {yB}) = 1 - (P[|X ⁻¹' {α}]).real EyB := by
  rw [condProb_xiElem_given_X X y yB α yB h_base, ite_eq_right (fun h ↦ h.2 h.1.symm),
    ite_eq_left rfl]
  exact cond_real_compl hα hEyB

/-- **Bullet 1 (conditional expectation)**:
$\mathbb{E}(\xi_{y,B} \mid X = \alpha) =
y_B + (y - y_B)\mathbb{P}(y \text{ is } B \mid X = \alpha)$. -/
theorem condExp_xiElem_given_X {P : Measure Ω₀} [IsProbabilityMeasure P] (X : Ω₀ → ℝ)
    (y yB α : ℝ) {EyB : Set Ω₀} (hEyB : MeasurableSet EyB) (hα : 0 < P.real (X ⁻¹' {α})) :
    ∫ ω, xiElem y yB EyB ω ∂(P[|X ⁻¹' {α}]) =
      yB + (y - yB) * (P[|X ⁻¹' {α}]).real EyB := by
  have hprob : IsProbabilityMeasure (P[|X ⁻¹' {α}]) := isProbabilityMeasure_cond_of_real_pos hα
  exact integral_xiElem y yB hEyB

end Bullet1

section Bullet2

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Bullet 2 (conditional distribution)**: piecewise law of $X$ given $\xi_{y,B} = \beta$. -/
theorem condProb_X_given_xiElem (P : Measure Ω₀) (X : Ω₀ → ℝ) (y yB α β : ℝ) {EyB : Set Ω₀}
    (h_base : y = yB → P EyB = 0) :
    (P[|xiElem y yB EyB ⁻¹' {β}]).real (X ⁻¹' {α}) =
      if β = y ∧ y ≠ yB then (P[|EyB]).real (X ⁻¹' {α})
      else if β = yB then (P[|EyBᶜ]).real (X ⁻¹' {α})
      else 0 := by
  split_ifs with h1 h2
  · rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]
  · rw [h2, cond_congr_ae (xiElem_preimage_base_ae_eq h_base)]
  · have hβy : β ≠ y := fun h ↦ h1 ⟨h, fun hy ↦ h2 (h.trans hy)⟩
    rw [xiElem_preimage_eq_empty hβy h2 EyB, cond_empty]; simp

variable {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- Bayes' complement identity:
$\mathbb{P}(G \mid E_x^c) = \frac{\mathbb{P}(G) - \mathbb{P}(G \mid E_x)\mathbb{P}(E_x)}
{1 - \mathbb{P}(E_x)}$. -/
theorem condProb_event_given_not_event {Ex : Set Ω₀} (hEx : MeasurableSet Ex)
    (hEx_lt : P.real Ex < 1) (G : Set Ω₀) :
    (P[|Exᶜ]).real G = (P.real G - (P[|Ex]).real G * P.real Ex) / (1 - P.real Ex) := by
  have htot : (P[|Ex]).real G * P.real Ex + (P[|Exᶜ]).real G * P.real Exᶜ = P.real G := by
    have h := congrArg ENNReal.toReal (cond_add_cond_compl_eq hEx (t := G) P)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ← measureReal_def] at h
    exact h
  rw [probReal_compl_eq_one_sub hEx] at htot
  have hne : 1 - P.real Ex ≠ 0 := sub_ne_zero.mpr hEx_lt.ne'
  field_simp [hne]; linarith

/-- **Bullet 2 (repaired Bayes formula)**:
$\mathbb{P}(X = \alpha \mid \neg(y \text{ is } B)) =
\frac{\mathbb{P}(X = \alpha) - \mathbb{P}(X = \alpha \mid y \text{ is } B)
\mathbb{P}(y \text{ is } B)}{1 - \mathbb{P}(y \text{ is } B)}$. -/
theorem condProb_X_given_not_event (X : Ω₀ → ℝ) (α : ℝ) {EyB : Set Ω₀}
    (hEyB : MeasurableSet EyB) (hEyB_lt : P.real EyB < 1) :
    (P[|EyBᶜ]).real (X ⁻¹' {α}) =
      (P.real (X ⁻¹' {α}) - (P[|EyB]).real (X ⁻¹' {α}) * P.real EyB) / (1 - P.real EyB) :=
  condProb_event_given_not_event hEyB hEyB_lt (X ⁻¹' {α})

/-- **Bullet 2 (conditional expectation for $\beta = y \neq y_B$)**:
$\mathbb{E}(X \mid \xi_{y,B} = y) = \sum_{x \in S} x\,\mathbb{P}(X = x \mid y \text{ is } B)$. -/
theorem condExp_X_given_xiElem_eq {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) {y yB : ℝ} (hy : y ≠ yB) {EyB : Set Ω₀}
    (hEyB_pos : 0 < P.real EyB) :
    ∫ ω, X ω ∂(P[|xiElem y yB EyB ⁻¹' {y}]) =
      ∑ x ∈ S, x * (P[|EyB]).real (X ⁻¹' {x}) := by
  rw [xiElem_preimage_eq_of_ne_base hy EyB]
  exact condExp_eq_sum_mul_condProb hX hX_mem hEyB_pos

/-- **Bullet 2 (repaired conditional expectation for $\beta = y_B$)**:
$\mathbb{E}(X \mid \xi_{y,B} = y_B) =
\frac{\mathbb{E}(X) - \mathbb{E}(X \mid y \text{ is } B)\mathbb{P}(y \text{ is } B)}
{1 - \mathbb{P}(y \text{ is } B)}$. -/
theorem condExp_X_given_xiElem_base {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (y yB : ℝ) {EyB : Set Ω₀} (hEyB : MeasurableSet EyB)
    (hEyB_lt : P.real EyB < 1) (h_base : y = yB → P EyB = 0) :
    ∫ ω, X ω ∂(P[|xiElem y yB EyB ⁻¹' {yB}]) =
      (∫ ω, X ω ∂P - (∫ ω, X ω ∂(P[|EyB])) * P.real EyB) / (1 - P.real EyB) := by
  rw [cond_congr_ae (xiElem_preimage_base_ae_eq h_base)]
  have htot : ∫ ω, X ω ∂P =
      P.real EyB * ∫ ω, X ω ∂(P[|EyB]) + P.real EyBᶜ * ∫ ω, X ω ∂(P[|EyBᶜ]) := by
    rw [← setIntegral_eq_probReal_mul_condExp P EyB X,
      ← setIntegral_eq_probReal_mul_condExp P EyBᶜ X,
      integral_add_compl hEyB (integrable_of_mem_finset hX hX_mem)]
  rw [probReal_compl_eq_one_sub hEyB] at htot
  have hne : 1 - P.real EyB ≠ 0 := sub_ne_zero.mpr hEyB_lt.ne'
  field_simp [hne]; linarith

end Bullet2

section Bullet3

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- **Bullet 3 (conditional distribution)**: for $\alpha \neq x_A$,
$\mathbb{P}(\xi_{X,A} = \alpha \mid Y = \beta) =
\mathbb{P}(\xi_{\alpha, A} = \alpha \mid X = \alpha, Y = \beta)
\mathbb{P}(X = \alpha \mid Y = \beta)$. -/
theorem condProb_xiRV_given_Y {X Y : Ω₀ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {xA α : ℝ} (hα : α ≠ xA) (β : ℝ) (E : ℝ → Set Ω₀) :
    (P[|Y ⁻¹' {β}]).real (xiRV X xA E ⁻¹' {α}) =
      (P[|X ⁻¹' {α} ∩ Y ⁻¹' {β}]).real (xiElem α xA (E α) ⁻¹' {α}) *
        (P[|Y ⁻¹' {β}]).real (X ⁻¹' {α}) := by
  rw [xiRV_preimage_eq_of_ne_base X hα E, xiElem_preimage_eq_of_ne_base hα (E α),
    Set.inter_comm (X ⁻¹' {α}) (Y ⁻¹' {β})]
  exact (cond_real_chain_two (hY (measurableSet_singleton β))
    (hX (measurableSet_singleton α)) (E α)).symm

/-- **Bullet 3 (conditional expectation)**:
$\mathbb{E}(\xi_{X,A} \mid Y = \beta) = x_A + \sum_{x \in S} (x - x_A)
\mathbb{P}(x \text{ is } A \mid X = x, Y = \beta)\mathbb{P}(X = x \mid Y = \beta)$. -/
theorem condExp_xiRV_given_Y {X Y : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y) (xA β : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hβ : 0 < P.real (Y ⁻¹' {β})) :
    ∫ ω, xiRV X xA E ω ∂(P[|Y ⁻¹' {β}]) =
      xA + ∑ x ∈ S, (x - xA) * (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x) *
        (P[|Y ⁻¹' {β}]).real (X ⁻¹' {x}) := by
  have hprob : IsProbabilityMeasure (P[|Y ⁻¹' {β}]) := isProbabilityMeasure_cond_of_real_pos hβ
  rw [integral_xiRV_probReal hX hX_mem xA hE]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Set.inter_comm (X ⁻¹' {x}) (Y ⁻¹' {β}),
    ← cond_real_chain_two (hY (measurableSet_singleton β)) (hX (measurableSet_singleton x)) (E x),
    mul_assoc]

private lemma condProb_fiber_given_Y_of_indep {X Y : Ω₀ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (x β : ℝ) (Ex : Set Ω₀)
    (hind : P.real (Ex ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {β})) =
      P.real Ex * P.real (X ⁻¹' {x} ∩ Y ⁻¹' {β})) :
    (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real Ex * (P[|Y ⁻¹' {β}]).real (X ⁻¹' {x}) =
      P.real Ex * (P[|Y ⁻¹' {β}]).real (X ⁻¹' {x}) := by
  by_cases h0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {β}) = 0
  · have h0' : P.real (Y ⁻¹' {β} ∩ X ⁻¹' {x}) = 0 :=
      le_antisymm ((measureReal_mono (Set.inter_comm _ _).subset).trans h0.le) measureReal_nonneg
    rw [cond_real_apply (hY (measurableSet_singleton β)), h0']; simp
  · have hpos : 0 < P.real (X ⁻¹' {x} ∩ Y ⁻¹' {β}) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [cond_real_eq_of_indep ((hX (measurableSet_singleton x)).inter
      (hY (measurableSet_singleton β))) hpos hind]

/-- **Bullet 3 (conditional independence specialization for distribution)**:
if $E_\alpha$ is independent of $(X = \alpha) \cap (Y = \beta)$, then
$\mathbb{P}(\xi_{X,A} = \alpha \mid Y = \beta) =
\mathbb{P}(\alpha \text{ is } A)\mathbb{P}(X = \alpha \mid Y = \beta)$. -/
theorem condProb_xiRV_given_Y_of_indep {X Y : Ω₀ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {xA α : ℝ} (hα : α ≠ xA) (β : ℝ) (E : ℝ → Set Ω₀)
    (hind : P.real (E α ∩ (X ⁻¹' {α} ∩ Y ⁻¹' {β})) =
      P.real (E α) * P.real (X ⁻¹' {α} ∩ Y ⁻¹' {β})) :
    (P[|Y ⁻¹' {β}]).real (xiRV X xA E ⁻¹' {α}) =
      P.real (E α) * (P[|Y ⁻¹' {β}]).real (X ⁻¹' {α}) := by
  rw [condProb_xiRV_given_Y hX hY hα β E, xiElem_preimage_eq_of_ne_base hα (E α)]
  exact condProb_fiber_given_Y_of_indep hX hY α β (E α) hind

/-- **Bullet 3 (conditional independence specialization for expectation)**:
$\mathbb{E}(\xi_{X,A} \mid Y = \beta) = x_A + \sum_{x \in S} (x - x_A)
\mathbb{P}(x \text{ is } A)\mathbb{P}(X = x \mid Y = \beta)$. -/
theorem condExp_xiRV_given_Y_of_indep {X Y : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y) (xA β : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hβ : 0 < P.real (Y ⁻¹' {β}))
    (hind : ∀ x ∈ S, P.real (E x ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {β})) =
      P.real (E x) * P.real (X ⁻¹' {x} ∩ Y ⁻¹' {β})) :
    ∫ ω, xiRV X xA E ω ∂(P[|Y ⁻¹' {β}]) =
      xA + ∑ x ∈ S, (x - xA) * P.real (E x) * (P[|Y ⁻¹' {β}]).real (X ⁻¹' {x}) := by
  rw [condExp_xiRV_given_Y hX hX_mem hY xA β hE hβ]; congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [mul_assoc, condProb_fiber_given_Y_of_indep hX hY x β (E x) (hind x hx), mul_assoc]

end Bullet3

section Bullet4

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Bullet 4 (conditional distribution)**: 5-branch piecewise conditional mass function of
$\xi_{y,B}$ given $\xi_{x,A} = \alpha$. -/
theorem condProb_xiElem_given_xiElem (P : Measure Ω₀) (x xA y yB α β : ℝ) {ExA EyB : Set Ω₀}
    (h_base_x : x = xA → P ExA = 0) (h_base_y : y = yB → P EyB = 0) :
    (P[|xiElem x xA ExA ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {β}) =
      if β = y ∧ y ≠ yB ∧ α = x ∧ x ≠ xA then (P[|ExA]).real EyB
      else if β = y ∧ y ≠ yB ∧ α = xA then (P[|ExAᶜ]).real EyB
      else if β = yB ∧ α = x ∧ x ≠ xA then (P[|ExA]).real EyBᶜ
      else if β = yB ∧ α = xA then (P[|ExAᶜ]).real EyBᶜ
      else 0 := by
  split_ifs with h1 h2 h3 h4
  · rw [h1.1, h1.2.2.1, xiElem_preimage_eq_of_ne_base h1.2.2.2,
      xiElem_preimage_eq_of_ne_base h1.2.1]
  · rw [h2.1, h2.2.2, xiElem_preimage_eq_of_ne_base h2.2.1,
      cond_congr_ae (xiElem_preimage_base_ae_eq h_base_x)]
  · rw [h3.1, h3.2.1, xiElem_preimage_eq_of_ne_base h3.2.2, measureReal_def,
      measure_congr (cond_absolutelyContinuous (xiElem_preimage_base_ae_eq h_base_y)),
      ← measureReal_def]
  · rw [h4.1, h4.2, cond_congr_ae (xiElem_preimage_base_ae_eq h_base_x), measureReal_def,
      measure_congr (cond_absolutelyContinuous (xiElem_preimage_base_ae_eq h_base_y)),
      ← measureReal_def]
  · by_cases hα : α = x ∨ α = xA
    · have hβy : β ≠ y := fun hβ ↦ hα.elim
        (fun hαx ↦ if hy : y = yB then if hx : x = xA then h4 ⟨hβ.trans hy, hαx.trans hx⟩
          else h3 ⟨hβ.trans hy, hαx, hx⟩
          else if hx : x = xA then h2 ⟨hβ, hy, hαx.trans hx⟩ else h1 ⟨hβ, hy, hαx, hx⟩)
        (fun hαA ↦ if hy : y = yB then h4 ⟨hβ.trans hy, hαA⟩ else h2 ⟨hβ, hy, hαA⟩)
      have hβB : β ≠ yB := fun hβ ↦ hα.elim
        (fun hαx ↦ if hx : x = xA then h4 ⟨hβ, hαx.trans hx⟩ else h3 ⟨hβ, hαx, hx⟩)
        (fun hαA ↦ h4 ⟨hβ, hαA⟩)
      rw [xiElem_preimage_eq_empty hβy hβB EyB, measureReal_empty]
    · push Not at hα
      rw [xiElem_preimage_eq_empty hα.1 hα.2 ExA, cond_empty]; simp

/-- **Bullet 4 (conditional expectation)**: 3-branch conditional expectation of $\xi_{y,B}$
given $\xi_{x,A} = \alpha$. -/
theorem condExp_xiElem_given_xiElem {P : Measure Ω₀} [IsProbabilityMeasure P]
    (x xA y yB α : ℝ) {ExA EyB : Set Ω₀} (hExA : MeasurableSet ExA) (hEyB : MeasurableSet EyB)
    (h_pos : α = x ∧ x ≠ xA → 0 < P.real ExA) (h_lt : α = xA → P.real ExA < 1)
    (h_base_x : x = xA → P ExA = 0) :
    ∫ ω, xiElem y yB EyB ω ∂(P[|xiElem x xA ExA ⁻¹' {α}]) =
      if α = x ∧ x ≠ xA then yB + (y - yB) * (P[|ExA]).real EyB
      else if α = xA then yB + (y - yB) * (P[|ExAᶜ]).real EyB
      else 0 := by
  split_ifs with h1 h2
  · rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]
    have hprob : IsProbabilityMeasure (P[|ExA]) :=
      isProbabilityMeasure_cond_of_real_pos (h_pos h1)
    exact integral_xiElem y yB hEyB
  · rw [h2, cond_congr_ae (xiElem_preimage_base_ae_eq h_base_x)]
    have hcompl_pos : 0 < P.real ExAᶜ := by rw [probReal_compl_eq_one_sub hExA]; linarith [h_lt h2]
    have hprob : IsProbabilityMeasure (P[|ExAᶜ]) :=
      isProbabilityMeasure_cond_of_real_pos hcompl_pos
    exact integral_xiElem y yB hEyB
  · have hαx : α ≠ x := fun h ↦ h1 ⟨h, fun hx ↦ h2 (h.trans hx)⟩
    rw [xiElem_preimage_eq_empty hαx h2 ExA, cond_empty, integral_zero_measure]

end Bullet4

end Papers.arxiv_2205_15016
