module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07122.StructuredEntropy
public import Papers.arxiv_2206_07122.Cifar100Taxonomy
public import PaperLib.Order.Partition.Coarsening

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CIFAR-100 Hierarchy Partitions and Uniform Four-Level Random Partition

Formalization of the four-level CIFAR-100 partition chain `𝒮₀ < 𝒮₁ < 𝒮₂ < 𝒮₃`, uniform 4-level
random partition, structured entropy separation bounds, and `maple`/`oak`/`trout` block contrast
from Section 1 and Section 4.1 of Brian Lucena, *"Loss Functions for
Classification using Structured Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Hierarchy partitions, refinement chain, and structure: `cifar100S0`, `cifar100S1`, `cifar100S2`,
  `cifar100S3`, `card_parts_cifar100S0`, `card_parts_cifar100S1`, `card_parts_cifar100S2`,
  `card_parts_cifar100S3`, `card_block_cifar100S1`, `cifar100S0_lt_cifar100S1`,
  `cifar100S1_lt_cifar100S2`, `cifar100S2_lt_cifar100S3`, `cifar100S3_lt_top`,
  `cifar100_maple_oak_trout`, `cifar100Structure`, `card_cifar100Structure`.
- Uniform 4-level random partition and entropy separation: `cifar100RandomPartition`,
  `support_cifar100RandomPartition_eq`, `pmfShannonEntropyReal_uniform_cifar100S1`,
  `pmfStructuredEntropy_uniform_cifar100RandomPartition_eq`,
  `pmfStructuredEntropy_uniform_cifar100RandomPartition_pos`,
  `pmfStructuredEntropy_uniform_cifar100RandomPartition_lt`.

## Source correspondence

Corresponds to `str_ent_arxiv.tex` (`arXiv:2206.07122v1`):
- Section 1 (`maple` / `oak` / `trout` contrast): `cifar100_maple_oak_trout`.
- Section 4.1: `cifar100S0`–`cifar100S3`, `cifar100Structure`,
  `cifar100RandomPartition`, `pmfStructuredEntropy_uniform_cifar100RandomPartition_pos`,
  `pmfStructuredEntropy_uniform_cifar100RandomPartition_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_07122

/-! ### 1. Hierarchy Partitions and Strict Refinement Chain -/

private lemma card_parts_ker_of_surjective {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {f : α → β} (hf : Function.Surjective f) :
    (Finpartition.ker f).parts.card = Fintype.card β := by
  refine (Finset.card_bij (fun b _ ↦ Finset.univ.filter fun a ↦ f a = b) ?_ ?_ ?_).symm
  · intro b _
    obtain ⟨a, rfl⟩ := hf b
    refine Finpartition.mem_parts_ker_iff.2 ⟨a, ?_⟩
    ext j
    simp [eq_comm]
  · intro b₁ _ b₂ _ heq
    obtain ⟨a, ha⟩ := hf b₁
    have hmem : a ∈ Finset.univ.filter fun j ↦ f j = b₂ := by
      rw [← heq]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
    exact ha.symm.trans (Finset.mem_filter.1 hmem).2
  · intro B hB
    obtain ⟨a, rfl⟩ := Finpartition.mem_parts_ker_iff.1 hB
    refine ⟨f a, Finset.mem_univ _, ?_⟩
    ext j
    simp [eq_comm]

private lemma ker_le_ker_comp {α β γ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) :
    Finpartition.ker f ≤ Finpartition.ker (g ∘ f) := by
  rw [Finpartition.le_ker_iff]
  intro B hB i hi j hj
  exact congrArg g (Finpartition.eq_of_mem_parts_ker hB hi hj)

/-- Singleton partition `𝒮₀` on the 100 CIFAR-100 classes. -/
def cifar100S0 : Finpartition (Finset.univ : Finset Cifar100Class) := ⊥

/-- Superclass partition `𝒮₁` on `Cifar100Class`, with 20 blocks of 5 classes each. -/
def cifar100S1 : Finpartition (Finset.univ : Finset Cifar100Class) :=
  Finpartition.ker classToSuperclass

/-- Category partition `𝒮₂` on `Cifar100Class`, with 8 blocks. -/
def cifar100S2 : Finpartition (Finset.univ : Finset Cifar100Class) :=
  Finpartition.ker classToCategory

/-- Supercategory partition `𝒮₃` on `Cifar100Class`, with 4 blocks. -/
def cifar100S3 : Finpartition (Finset.univ : Finset Cifar100Class) :=
  Finpartition.ker classToSupercategory

/-- Definitional unfolding of `cifar100S0`. -/
lemma cifar100S0_def :
    cifar100S0 = (⊥ : Finpartition (Finset.univ : Finset Cifar100Class)) := rfl

/-- Definitional unfolding of `cifar100S1`. -/
lemma cifar100S1_def : cifar100S1 = Finpartition.ker classToSuperclass := rfl

/-- Definitional unfolding of `cifar100S2`. -/
lemma cifar100S2_def : cifar100S2 = Finpartition.ker classToCategory := rfl

/-- Definitional unfolding of `cifar100S3`. -/
lemma cifar100S3_def : cifar100S3 = Finpartition.ker classToSupercategory := rfl

/-- `cifar100S0` has 100 singleton blocks. -/
@[simp]
theorem card_parts_cifar100S0 : cifar100S0.parts.card = 100 := by
  rw [cifar100S0_def, Finpartition.card_bot, Finset.card_univ, card_cifar100Class]

/-- `cifar100S1` has 20 superclass blocks. -/
@[simp]
theorem card_parts_cifar100S1 : cifar100S1.parts.card = 20 := by
  rw [cifar100S1_def, card_parts_ker_of_surjective classToSuperclass_surjective,
    card_cifar100Superclass]

/-- `cifar100S2` has 8 category blocks. -/
@[simp]
theorem card_parts_cifar100S2 : cifar100S2.parts.card = 8 := by
  rw [cifar100S2_def, card_parts_ker_of_surjective classToCategory_surjective,
    card_cifar100Category]

/-- `cifar100S3` has 4 supercategory blocks. -/
@[simp]
theorem card_parts_cifar100S3 : cifar100S3.parts.card = 4 := by
  rw [cifar100S3_def, card_parts_ker_of_surjective classToSupercategory_surjective,
    card_cifar100Supercategory]

/-- Every superclass block `B ∈ cifar100S1.parts` contains exactly 5 CIFAR-100 classes. -/
theorem card_block_cifar100S1 {B : Finset Cifar100Class} (hB : B ∈ cifar100S1.parts) :
    B.card = 5 := by
  rw [cifar100S1_def, Finpartition.mem_parts_ker_iff] at hB
  obtain ⟨y, rfl⟩ := hB
  set s := classToSuperclass y
  have heq : (Finset.univ.filter fun j ↦ s = classToSuperclass j) =
      Finset.univ.image (superclassClassAt s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · intro h
      have h' : classToSuperclass j = s := h.symm
      rw [← h']
      exact superclassClassAt_eq_of_classToSuperclass_eq j |>.elim fun k hk ↦ ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      exact (classToSuperclass_superclassClassAt s k).symm
  rw [heq, Finset.card_image_of_injective _ (superclassClassAt_injective s), Finset.card_univ,
    Fintype.card_fin]

/-- `cifar100S0` strictly refines `cifar100S1`. -/
theorem cifar100S0_lt_cifar100S1 : cifar100S0 < cifar100S1 := by
  rw [cifar100S0_def]
  refine Finpartition.bot_lt_of_card_parts_lt cifar100S1 ?_
  rw [card_parts_cifar100S1, Finset.card_univ, card_cifar100Class]
  norm_num

/-- `cifar100S1` strictly refines `cifar100S2`. -/
theorem cifar100S1_lt_cifar100S2 : cifar100S1 < cifar100S2 := by
  refine lt_of_le_of_ne (ker_le_ker_comp classToSuperclass superclassToCategory) fun heq ↦ ?_
  have hc := congrArg (fun P : Finpartition (Finset.univ : Finset Cifar100Class) ↦ P.parts.card)
    heq
  rw [card_parts_cifar100S1, card_parts_cifar100S2] at hc
  omega

/-- `cifar100S2` strictly refines `cifar100S3`. -/
theorem cifar100S2_lt_cifar100S3 : cifar100S2 < cifar100S3 := by
  refine lt_of_le_of_ne (ker_le_ker_comp classToCategory categoryToSupercategory) fun heq ↦ ?_
  have hc := congrArg (fun P : Finpartition (Finset.univ : Finset Cifar100Class) ↦ P.parts.card)
    heq
  rw [card_parts_cifar100S2, card_parts_cifar100S3] at hc
  omega

/-- `cifar100S3` is strictly finer than the indiscrete partition `⊤`. -/
theorem cifar100S3_lt_top : cifar100S3 < ⊤ :=
  Finpartition.lt_top_of_two_le_card_parts cifar100S3 (by rw [card_parts_cifar100S3]; norm_num)

/-- Illustrative contrast: `"maple"` and `"oak"` belong to the same block at superclass, category,
and supercategory levels, whereas `"maple"` and `"trout"` belong to distinct blocks at all four
levels. -/
theorem cifar100_maple_oak_trout :
    cifar100S1.part .maple = cifar100S1.part .oak ∧
    cifar100S2.part .maple = cifar100S2.part .oak ∧
    cifar100S3.part .maple = cifar100S3.part .oak ∧
    cifar100S0.part .maple ≠ cifar100S0.part .trout ∧
    cifar100S1.part .maple ≠ cifar100S1.part .trout ∧
    cifar100S2.part .maple ≠ cifar100S2.part .trout ∧
    cifar100S3.part .maple ≠ cifar100S3.part .trout := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [cifar100S1_def, Finpartition.mem_part_ker_iff,
      classToSuperclass_maple, classToSuperclass_oak]
  · ext y
    simp only [cifar100S2_def, Finpartition.mem_part_ker_iff,
      classToCategory_maple, classToCategory_oak]
  · ext y
    simp only [cifar100S3_def, Finpartition.mem_part_ker_iff,
      classToSupercategory_maple, classToSupercategory_oak]
  · intro h
    have hmem : Cifar100Class.maple ∈ cifar100S0.part .trout :=
      h ▸ cifar100S0.mem_part (Finset.mem_univ _)
    rw [cifar100S0_def, Finpartition.part_bot (Finset.mem_univ _), Finset.mem_singleton] at hmem
    exact Cifar100Class.noConfusion hmem
  · intro h
    have hmem : Cifar100Class.maple ∈ cifar100S1.part .trout :=
      h ▸ cifar100S1.mem_part (Finset.mem_univ _)
    rw [cifar100S1_def, Finpartition.mem_part_ker_iff, classToSuperclass_maple,
      classToSuperclass_trout] at hmem
    exact Cifar100Superclass.noConfusion hmem
  · intro h
    have hmem : Cifar100Class.maple ∈ cifar100S2.part .trout :=
      h ▸ cifar100S2.mem_part (Finset.mem_univ _)
    rw [cifar100S2_def, Finpartition.mem_part_ker_iff, classToCategory_maple,
      classToCategory_trout] at hmem
    exact Cifar100Category.noConfusion hmem
  · intro h
    have hmem : Cifar100Class.maple ∈ cifar100S3.part .trout :=
      h ▸ cifar100S3.mem_part (Finset.mem_univ _)
    rw [cifar100S3_def, Finpartition.mem_part_ker_iff, classToSupercategory_maple,
      classToSupercategory_trout] at hmem
    exact Cifar100Supercategory.noConfusion hmem

/-! ### 2. Uniform Four-Level Random Partition and Structured Entropy Separation -/

/-- The four-level CIFAR-100 structure `{𝒮₀, 𝒮₁, 𝒮₂, 𝒮₃}`. -/
def cifar100Structure : Finset (Finpartition (Finset.univ : Finset Cifar100Class)) :=
  {cifar100S0, cifar100S1, cifar100S2, cifar100S3}

/-- Definitional unfolding of `cifar100Structure`. -/
lemma cifar100Structure_def :
    cifar100Structure = {cifar100S0, cifar100S1, cifar100S2, cifar100S3} := rfl

private lemma cifar100S0_ne_s1 : cifar100S0 ≠ cifar100S1 := cifar100S0_lt_cifar100S1.ne
private lemma cifar100S0_ne_s2 : cifar100S0 ≠ cifar100S2 :=
  (cifar100S0_lt_cifar100S1.trans cifar100S1_lt_cifar100S2).ne
private lemma cifar100S0_ne_s3 : cifar100S0 ≠ cifar100S3 :=
  ((cifar100S0_lt_cifar100S1.trans cifar100S1_lt_cifar100S2).trans cifar100S2_lt_cifar100S3).ne
private lemma cifar100S1_ne_s2 : cifar100S1 ≠ cifar100S2 := cifar100S1_lt_cifar100S2.ne
private lemma cifar100S1_ne_s3 : cifar100S1 ≠ cifar100S3 :=
  (cifar100S1_lt_cifar100S2.trans cifar100S2_lt_cifar100S3).ne
private lemma cifar100S2_ne_s3 : cifar100S2 ≠ cifar100S3 := cifar100S2_lt_cifar100S3.ne

/-- `cifar100Structure` consists of 4 pairwise distinct partitions. -/
@[simp]
theorem card_cifar100Structure : cifar100Structure.card = 4 := by
  rw [cifar100Structure_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr cifar100S2_ne_s3
  · simp [cifar100S1_ne_s2, cifar100S1_ne_s3]
  · simp [cifar100S0_ne_s1, cifar100S0_ne_s2, cifar100S0_ne_s3]

noncomputable section

/-- Normalization proof that the four uniform hierarchy weights `(4 : ℝ≥0∞)⁻¹` sum to `1`. -/
lemma sum_cifar100Weight :
    ∑ S ∈ cifar100Structure, (if S ∈ cifar100Structure then (4 : ℝ≥0∞)⁻¹ else 0) = 1 := by
  have hs0 : cifar100S0 ∉ ({cifar100S1, cifar100S2, cifar100S3} : Finset _) := by
    simp [cifar100S0_ne_s1, cifar100S0_ne_s2, cifar100S0_ne_s3]
  have hs1 : cifar100S1 ∉ ({cifar100S2, cifar100S3} : Finset _) := by
    simp [cifar100S1_ne_s2, cifar100S1_ne_s3]
  rw [cifar100Structure_def, Finset.sum_insert hs0, Finset.sum_insert hs1,
    Finset.sum_pair cifar100S2_ne_s3]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
  rw [show (4 : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹)) =
      (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The uniform random partition `Z` on `cifar100Structure`, assigning probability `0.25 = 1/4`
to each of `cifar100S0`, `cifar100S1`, `cifar100S2`, and `cifar100S3`. -/
def cifar100RandomPartition : PMF (Finpartition (Finset.univ : Finset Cifar100Class)) :=
  PMF.ofFinset (fun S ↦ if S ∈ cifar100Structure then (4 : ℝ≥0∞)⁻¹ else 0)
    cifar100Structure sum_cifar100Weight (fun _ hS ↦ by simp [hS])

/-- Definitional unfolding of `cifar100RandomPartition`. -/
lemma cifar100RandomPartition_def :
    cifar100RandomPartition =
      PMF.ofFinset (fun S ↦ if S ∈ cifar100Structure then (4 : ℝ≥0∞)⁻¹ else 0)
        cifar100Structure sum_cifar100Weight (fun _ hS ↦ by simp [hS]) := rfl

/-- Evaluation of `cifar100RandomPartition` at `cifar100S0`. -/
@[simp, grind =]
theorem cifar100RandomPartition_apply_s0 : cifar100RandomPartition cifar100S0 = (4 : ℝ≥0∞)⁻¹ := by
  simp [cifar100RandomPartition_def, cifar100Structure_def]

/-- Evaluation of `cifar100RandomPartition` at `cifar100S1`. -/
@[simp, grind =]
theorem cifar100RandomPartition_apply_s1 : cifar100RandomPartition cifar100S1 = (4 : ℝ≥0∞)⁻¹ := by
  simp [cifar100RandomPartition_def, cifar100Structure_def]

/-- Evaluation of `cifar100RandomPartition` at `cifar100S2`. -/
@[simp, grind =]
theorem cifar100RandomPartition_apply_s2 : cifar100RandomPartition cifar100S2 = (4 : ℝ≥0∞)⁻¹ := by
  simp [cifar100RandomPartition_def, cifar100Structure_def]

/-- Evaluation of `cifar100RandomPartition` at `cifar100S3`. -/
@[simp, grind =]
theorem cifar100RandomPartition_apply_s3 : cifar100RandomPartition cifar100S3 = (4 : ℝ≥0∞)⁻¹ := by
  simp [cifar100RandomPartition_def, cifar100Structure_def]

/-- Exact support characterization of `cifar100RandomPartition`. -/
@[simp]
theorem support_cifar100RandomPartition_eq :
    cifar100RandomPartition.support =
      (cifar100Structure : Set (Finpartition (Finset.univ : Finset Cifar100Class))) := by
  ext S
  rw [cifar100RandomPartition_def, PMF.support_ofFinset]
  by_cases hS : S ∈ cifar100Structure
  · simp [hS]
  · simp [hS]

/-- Shannon entropy of the uniform CIFAR-100 distribution coarsened to the superclass level
`cifar100S1` equals `Real.log 20`. -/
theorem pmfShannonEntropyReal_uniform_cifar100S1 :
    InformationTheory.pmfShannonEntropyReal
        ((PMF.uniformFintype Cifar100Class).map cifar100S1.part) =
      Real.log 20 := by
  rw [pmfShannonEntropyReal_map_part]
  have hterm : ∀ B ∈ cifar100S1.parts,
      Real.negMulLog (∑ y ∈ B, (PMF.uniformFintype Cifar100Class y).toReal) =
        (20 : ℝ)⁻¹ * Real.log 20 := fun B hB ↦ by
    have hsum : ∑ y ∈ B, (PMF.uniformFintype Cifar100Class y).toReal = (20 : ℝ)⁻¹ := by
      have hunif : ∀ y ∈ B, (PMF.uniformFintype Cifar100Class y).toReal = (100 : ℝ)⁻¹ :=
        fun y _ ↦ by
          simp [PMF.uniformFintype_apply, card_cifar100Class, ENNReal.toReal_inv]
      rw [Finset.sum_congr rfl hunif, Finset.sum_const, nsmul_eq_mul, card_block_cifar100S1 hB]
      norm_num
    rw [hsum, Real.negMulLog, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_parts_cifar100S1]
  push_cast
  ring

/-- Expansion of the structured Shannon entropy of the uniform distribution on `Cifar100Class`
under `cifar100RandomPartition` across the four hierarchy levels. -/
theorem pmfStructuredEntropy_uniform_cifar100RandomPartition_eq :
    pmfStructuredEntropy (PMF.uniformFintype Cifar100Class)
        cifar100RandomPartition =
      (4 : ℝ)⁻¹ * (Real.log 100 + Real.log 20 +
        InformationTheory.pmfShannonEntropyReal
          ((PMF.uniformFintype Cifar100Class).map cifar100S2.part) +
        InformationTheory.pmfShannonEntropyReal
          ((PMF.uniformFintype Cifar100Class).map cifar100S3.part)) := by
  rw [pmfStructuredEntropy_eq_sum_of_support_subset _
    (𝕊 := cifar100Structure) (by simp)]
  have hs0 : cifar100S0 ∉ ({cifar100S1, cifar100S2, cifar100S3} : Finset _) := by
    simp [cifar100S0_ne_s1, cifar100S0_ne_s2, cifar100S0_ne_s3]
  have hs1 : cifar100S1 ∉ ({cifar100S2, cifar100S3} : Finset _) := by
    simp [cifar100S1_ne_s2, cifar100S1_ne_s3]
  rw [cifar100Structure_def, Finset.sum_insert hs0, Finset.sum_insert hs1,
    Finset.sum_pair cifar100S2_ne_s3, cifar100RandomPartition_apply_s0,
    cifar100RandomPartition_apply_s1, cifar100RandomPartition_apply_s2,
    cifar100RandomPartition_apply_s3, ENNReal.toReal_inv, show ((4 : ℝ≥0∞).toReal) = 4 by norm_num]
  have hS0 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype Cifar100Class).map cifar100S0.part) = Real.log 100 := by
    rw [← pmfStructuredEntropy_pure, cifar100S0_def,
      pmfStructuredEntropy_pure_bot,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, card_cifar100Class]
    norm_num
  rw [hS0, pmfShannonEntropyReal_uniform_cifar100S1]
  ring

/-- The structured Shannon entropy of the uniform CIFAR-100 distribution under
`cifar100RandomPartition` is strictly positive. -/
theorem pmfStructuredEntropy_uniform_cifar100RandomPartition_pos :
    0 < pmfStructuredEntropy (PMF.uniformFintype Cifar100Class)
      cifar100RandomPartition := by
  rw [pmfStructuredEntropy_uniform_cifar100RandomPartition_eq]
  have hlog100 : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hlog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have h2 : 0 ≤ InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype Cifar100Class).map cifar100S2.part) :=
    InformationTheory.pmfShannonEntropyReal_nonneg _
  have h3 : 0 ≤ InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype Cifar100Class).map cifar100S3.part) :=
    InformationTheory.pmfShannonEntropyReal_nonneg _
  positivity

/-- The structured Shannon entropy of the uniform CIFAR-100 distribution under
`cifar100RandomPartition` is strictly less than the unstructured entropy `Real.log 100`. -/
theorem pmfStructuredEntropy_uniform_cifar100RandomPartition_lt :
    pmfStructuredEntropy (PMF.uniformFintype Cifar100Class)
        cifar100RandomPartition <
      Real.log 100 := by
  rw [pmfStructuredEntropy_uniform_cifar100RandomPartition_eq]
  have hle2 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype Cifar100Class).map cifar100S2.part) ≤ Real.log 100 := by
    have hle := InformationTheory.pmfShannonEntropyReal_map_le
      (PMF.uniformFintype Cifar100Class) cifar100S2.part
    rwa [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
      card_cifar100Class, show ((100 : ℕ) : ℝ) = 100 by norm_num] at hle
  have hle3 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype Cifar100Class).map cifar100S3.part) ≤ Real.log 100 := by
    have hle := InformationTheory.pmfShannonEntropyReal_map_le
      (PMF.uniformFintype Cifar100Class) cifar100S3.part
    rwa [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
      card_cifar100Class, show ((100 : ℕ) : ℝ) = 100 by norm_num] at hle
  have hlog_lt : Real.log 20 < Real.log 100 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end

end Papers.arxiv_2206_07122
