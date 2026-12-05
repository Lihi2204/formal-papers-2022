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

import Mathlib.Tactic.FinCases

/-!
# Three-Outcome Hospital Running Example

Formalization of the running 3-outcome hospital post-discharge classification example on `Fin 3`
(`0 = died`, `1 = readmitted`, `2 = neither`) from Section 3.1 of Brian
Lucena, *"Loss Functions for Classification using Structured Entropy"* (`arXiv:2206.07122v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Partitions, structure, block universe, and distributions: `hospitalS1`, `hospitalS2`,
  `hospitalStructure`, `hospitalBlockUniverse`, `hospitalBlockUniverse_eq`,
  `hospitalBlockUniverse_card`, `hospitalPMF`, `hospitalPMF_shannonEntropy`,
  `hospitalPartitionPMF`, `hospitalRandomBlockPMF`,
  `hospitalRandomBlockPMF_toReal_singleton_zero`, `hospitalRandomBlockPMF_toReal_singleton_one`,
  `hospitalRandomBlockPMF_toReal_singleton_two`, `hospitalRandomBlockPMF_toReal_pair_zero_one`,
  `hospitalRandomBlockPMF_support_subset`.
- Binary-entropy decomposition: `hospitalStructuredEntropy_eq`.

## Source correspondence

Corresponds to the running hospital example setup and decomposition in Section 3.1 of
`arXiv:2206.07122v1`:
- Hospital outcome space $\{1, 2, 3\}$, partitions $\mathcal{S}_1, \mathcal{S}_2$, block universe
  $\mathcal{T} = \{\{1\}, \{2\}, \{3\}, \{1, 2\}\}$, and law of $Z(Y)$: `hospitalS1`, `hospitalS2`,
  `hospitalStructure`, `hospitalBlockUniverse_eq`, `hospitalRandomBlockPMF`, and the four exact
  block-probability theorems.
- Binary-entropy decomposition $H(Y_Z) = q_1 H(Y) + (1 - q_1) h(p_1 + p_2)$:
  `hospitalStructuredEntropy_eq`.

The exact entropy maximizer $p_1 = p_2 = \frac{1}{2(1 + 2^{-q_1})}$ and limiting regimes are
proved in `Papers.arxiv_2206_07122.HospitalMaxEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2206_07122

section HospitalExample

/-- Singleton partition `{{0}, {1}, {2}}` on the three-outcome hospital space `Fin 3`
(`0 = died`, `1 = readmitted`, `2 = neither`). -/
def hospitalS1 : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥

/-- Definitional unfolding of `hospitalS1`. -/
lemma hospitalS1_def : hospitalS1 = (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) := rfl

/-- The blocks of `hospitalS1` are `{0}`, `{1}`, and `{2}`. -/
@[simp]
lemma hospitalS1_parts :
    hospitalS1.parts =
      {({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} := by
  rw [hospitalS1_def, Finpartition.parts_bot]
  ext B
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Every outcome `y : Fin 3` has singleton block `{y}` in `hospitalS1`. -/
@[simp]
lemma hospitalS1_part (y : Fin 3) : hospitalS1.part y = {y} :=
  Finpartition.part_bot (Finset.mem_univ y)

/-- The singleton partition `hospitalS1` has three blocks. -/
lemma hospitalS1_card_parts : hospitalS1.parts.card = 3 := by
  rw [hospitalS1_def, Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]

private lemma hospitalS2_existsUnique (a : Fin 3) (_ : a ∈ (Finset.univ : Finset (Fin 3))) :
    ∃! t ∈ ({({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} : Finset (Finset (Fin 3))),
      a ∈ t := by
  fin_cases a
  · refine ⟨{0, 1}, by simp, fun t ⟨ht, ha⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rfl
    · exfalso; simp at ha
  · refine ⟨{0, 1}, by simp, fun t ⟨ht, ha⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rfl
    · exfalso; simp at ha
  · refine ⟨{2}, by simp, fun t ⟨ht, ha⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exfalso; simp at ha
    · rfl

/-- Coarsened partition `{{0, 1}, {2}}` on `Fin 3`, grouping death (`0`) and readmission (`1`)
into a single block while keeping uneventful recovery (`2`) separate. -/
def hospitalS2 : Finpartition (Finset.univ : Finset (Fin 3)) :=
  Finpartition.ofExistsUnique
    ({({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} : Finset (Finset (Fin 3)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a ha ↦ by exact hospitalS2_existsUnique a ha)
    (by decide)

/-- Definitional unfolding of `hospitalS2`. -/
lemma hospitalS2_def :
    hospitalS2 =
      Finpartition.ofExistsUnique
        ({({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} : Finset (Finset (Fin 3)))
        (fun _ _ ↦ Finset.subset_univ _)
        (fun a ha ↦ by exact hospitalS2_existsUnique a ha)
        (by decide) := rfl

/-- The blocks of `hospitalS2` are `{0, 1}` and `{2}`. -/
@[simp]
lemma hospitalS2_parts :
    hospitalS2.parts =
      ({({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) :=
  rfl

/-- `hospitalS2` has two blocks. -/
lemma hospitalS2_card_parts : hospitalS2.parts.card = 2 := by
  rw [hospitalS2_parts, Finset.card_pair]
  decide

/-- The block of `hospitalS2` containing `0` (died) is `{0, 1}`. -/
@[simp]
lemma hospitalS2_part_zero : hospitalS2.part 0 = {0, 1} :=
  Finpartition.part_eq_of_mem hospitalS2 (by simp) (by simp)

/-- The block of `hospitalS2` containing `1` (readmitted) is `{0, 1}`. -/
@[simp]
lemma hospitalS2_part_one : hospitalS2.part 1 = {0, 1} :=
  Finpartition.part_eq_of_mem hospitalS2 (by simp) (by simp)

/-- The block of `hospitalS2` containing `2` (neither) is `{2}`. -/
@[simp]
lemma hospitalS2_part_two : hospitalS2.part 2 = {2} :=
  Finpartition.part_eq_of_mem hospitalS2 (by simp) (by simp)

/-- `hospitalS1` and `hospitalS2` are distinct partitions of `Fin 3`. -/
theorem hospitalS1_ne_hospitalS2 : hospitalS1 ≠ hospitalS2 := by
  intro h
  have hc := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin 3)) ↦ P.parts.card) h
  rw [hospitalS1_card_parts, hospitalS2_card_parts] at hc
  omega

/-- `hospitalS1` strictly refines `hospitalS2`. -/
theorem hospitalS1_lt_hospitalS2 : hospitalS1 < hospitalS2 :=
  lt_of_le_of_ne bot_le hospitalS1_ne_hospitalS2

/-- The two-partition hospital structure `𝕊 = {hospitalS1, hospitalS2}`. -/
def hospitalStructure : Finset (Finpartition (Finset.univ : Finset (Fin 3))) :=
  {hospitalS1, hospitalS2}

/-- Definitional unfolding of `hospitalStructure`. -/
lemma hospitalStructure_def : hospitalStructure = {hospitalS1, hospitalS2} := rfl

/-- The union of all blocks appearing in `hospitalStructure`. -/
def hospitalBlockUniverse : Finset (Finset (Fin 3)) :=
  hospitalStructure.biUnion Finpartition.parts

/-- Definitional unfolding of `hospitalBlockUniverse`. -/
lemma hospitalBlockUniverse_def :
    hospitalBlockUniverse = hospitalStructure.biUnion Finpartition.parts := rfl

/-- The block universe of `hospitalStructure` is `{{0}, {1}, {2}, {0, 1}}`. -/
theorem hospitalBlockUniverse_eq :
    hospitalBlockUniverse =
      ({({0} : Finset (Fin 3)), {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))) := by
  rw [hospitalBlockUniverse_def, hospitalStructure_def]
  ext B
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, rfl | rfl, hB⟩
    · rw [hospitalS1_parts] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl <;> simp
    · rw [hospitalS2_parts] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨hospitalS1, Or.inl rfl, by simp⟩
    · exact ⟨hospitalS1, Or.inl rfl, by simp⟩
    · exact ⟨hospitalS1, Or.inl rfl, by simp⟩
    · exact ⟨hospitalS2, Or.inr rfl, by simp⟩

/-- There are four distinct blocks in `hospitalBlockUniverse`. -/
@[simp]
theorem hospitalBlockUniverse_card : hospitalBlockUniverse.card = 4 := by
  rw [hospitalBlockUniverse_eq]
  decide

/-- Probability mass function on the three hospital outcomes `Fin 3` with probabilities
`p₁`, `p₂`, and `1 - p₁ - p₂`. -/
def hospitalPMF (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun i : Fin 3 ↦
      match i.1 with
      | 0 => ENNReal.ofReal p₁
      | 1 => ENNReal.ofReal p₂
      | _ => ENNReal.ofReal (1 - p₁ - p₂))
    (by
      rw [Fin.sum_univ_three]
      change ENNReal.ofReal p₁ + ENNReal.ofReal p₂ + ENNReal.ofReal (1 - p₁ - p₂) = 1
      rw [← ENNReal.ofReal_add hp₁ hp₂,
        ← ENNReal.ofReal_add (add_nonneg hp₁ hp₂) (by linarith : 0 ≤ 1 - p₁ - p₂)]
      have hsum : p₁ + p₂ + (1 - p₁ - p₂) = 1 := by ring
      rw [hsum, ENNReal.ofReal_one])

/-- Definitional unfolding of `hospitalPMF`. -/
lemma hospitalPMF_def (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    hospitalPMF p₁ p₂ hp₁ hp₂ hp =
      PMF.ofFintype
        (fun i : Fin 3 ↦
          match i.1 with
          | 0 => ENNReal.ofReal p₁
          | 1 => ENNReal.ofReal p₂
          | _ => ENNReal.ofReal (1 - p₁ - p₂))
        (by
          rw [Fin.sum_univ_three]
          change ENNReal.ofReal p₁ + ENNReal.ofReal p₂ + ENNReal.ofReal (1 - p₁ - p₂) = 1
          rw [← ENNReal.ofReal_add hp₁ hp₂,
            ← ENNReal.ofReal_add (add_nonneg hp₁ hp₂) (by linarith : 0 ≤ 1 - p₁ - p₂)]
          have hsum : p₁ + p₂ + (1 - p₁ - p₂) = 1 := by ring
          rw [hsum, ENNReal.ofReal_one]) := rfl

/-- Evaluation of `hospitalPMF` at outcome `0` (died). -/
@[simp]
lemma hospitalPMF_zero (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    hospitalPMF p₁ p₂ hp₁ hp₂ hp 0 = ENNReal.ofReal p₁ := rfl

/-- Evaluation of `hospitalPMF` at outcome `1` (readmitted). -/
@[simp]
lemma hospitalPMF_one (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    hospitalPMF p₁ p₂ hp₁ hp₂ hp 1 = ENNReal.ofReal p₂ := rfl

/-- Evaluation of `hospitalPMF` at outcome `2` (neither). -/
@[simp]
lemma hospitalPMF_two (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    hospitalPMF p₁ p₂ hp₁ hp₂ hp 2 = ENNReal.ofReal (1 - p₁ - p₂) := rfl

/-- Real-valued probability of outcome `0` under `hospitalPMF`. -/
lemma hospitalPMF_toReal_zero (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    (hospitalPMF p₁ p₂ hp₁ hp₂ hp 0).toReal = p₁ := by
  rw [hospitalPMF_zero, ENNReal.toReal_ofReal hp₁]

/-- Real-valued probability of outcome `1` under `hospitalPMF`. -/
lemma hospitalPMF_toReal_one (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    (hospitalPMF p₁ p₂ hp₁ hp₂ hp 1).toReal = p₂ := by
  rw [hospitalPMF_one, ENNReal.toReal_ofReal hp₂]

/-- Real-valued probability of outcome `2` under `hospitalPMF`. -/
lemma hospitalPMF_toReal_two (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) :
    (hospitalPMF p₁ p₂ hp₁ hp₂ hp 2).toReal = 1 - p₁ - p₂ := by
  rw [hospitalPMF_two, ENNReal.toReal_ofReal (by linarith)]

/-- Unstructured Shannon entropy of `hospitalPMF p₁ p₂`. -/
theorem hospitalPMF_shannonEntropy (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) :
    pmfShannonEntropyReal (hospitalPMF p₁ p₂ hp₁ hp₂ hp) =
      Real.negMulLog p₁ + Real.negMulLog p₂ + Real.negMulLog (1 - p₁ - p₂) := by
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_three,
    hospitalPMF_toReal_zero, hospitalPMF_toReal_one, hospitalPMF_toReal_two, add_assoc]

/-- Random partition on `Fin 3` assigning weight `q₁` to `hospitalS1` and `1 - q₁` to
`hospitalS2`. -/
def hospitalPartitionPMF (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    PMF (Finpartition (Finset.univ : Finset (Fin 3))) :=
  (PMF.pure hospitalS1).mix
    (show Real.toNNReal q₁ + Real.toNNReal (1 - q₁) = 1 by
      ext
      simp [Real.coe_toNNReal q₁ hq₀, Real.coe_toNNReal (1 - q₁) (sub_nonneg.2 hq₁)])
    (PMF.pure hospitalS2)

/-- Definitional unfolding of `hospitalPartitionPMF`. -/
lemma hospitalPartitionPMF_def (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    hospitalPartitionPMF q₁ hq₀ hq₁ =
      (PMF.pure hospitalS1).mix
        (show Real.toNNReal q₁ + Real.toNNReal (1 - q₁) = 1 by
          ext
          simp [Real.coe_toNNReal q₁ hq₀, Real.coe_toNNReal (1 - q₁) (sub_nonneg.2 hq₁)])
        (PMF.pure hospitalS2) := rfl

/-- Mass assigned to `hospitalS1` by `hospitalPartitionPMF`. -/
@[simp]
lemma hospitalPartitionPMF_hospitalS1 (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    hospitalPartitionPMF q₁ hq₀ hq₁ hospitalS1 = ENNReal.ofReal q₁ := by
  rw [hospitalPartitionPMF_def, PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
  simp [hospitalS1_ne_hospitalS2, ENNReal.ofReal]

/-- Mass assigned to `hospitalS2` by `hospitalPartitionPMF`. -/
@[simp]
lemma hospitalPartitionPMF_hospitalS2 (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    hospitalPartitionPMF q₁ hq₀ hq₁ hospitalS2 = ENNReal.ofReal (1 - q₁) := by
  rw [hospitalPartitionPMF_def, PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
  simp [hospitalS1_ne_hospitalS2.symm, ENNReal.ofReal]

/-- Real-valued weight of `hospitalS1` under `hospitalPartitionPMF`. -/
lemma hospitalPartitionPMF_toReal_hospitalS1 (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalPartitionPMF q₁ hq₀ hq₁ hospitalS1).toReal = q₁ := by
  rw [hospitalPartitionPMF_hospitalS1, ENNReal.toReal_ofReal hq₀]

/-- Real-valued weight of `hospitalS2` under `hospitalPartitionPMF`. -/
lemma hospitalPartitionPMF_toReal_hospitalS2 (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalPartitionPMF q₁ hq₀ hq₁ hospitalS2).toReal = 1 - q₁ := by
  rw [hospitalPartitionPMF_hospitalS2, ENNReal.toReal_ofReal (sub_nonneg.2 hq₁)]

/-- Every partition in the support of `hospitalPartitionPMF` belongs to `hospitalStructure`. -/
theorem hospitalPartitionPMF_support_subset (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalPartitionPMF q₁ hq₀ hq₁).support ⊆
      (hospitalStructure : Set (Finpartition (Finset.univ : Finset (Fin 3)))) := by
  intro S hS
  rw [PMF.mem_support_iff, hospitalPartitionPMF_def, PMF.mix_apply] at hS
  by_contra hnot
  have hne1 : S ≠ hospitalS1 := fun h ↦ hnot (by simp [hospitalStructure_def, h])
  have hne2 : S ≠ hospitalS2 := fun h ↦ hnot (by simp [hospitalStructure_def, h])
  exact hS (by simp [PMF.pure_apply, hne1, hne2])

/-- At `q₁ = 0`, `hospitalPartitionPMF` reduces to `PMF.pure hospitalS2`. -/
theorem hospitalPartitionPMF_zero :
    hospitalPartitionPMF 0 le_rfl zero_le_one = PMF.pure hospitalS2 := by
  ext S
  rw [hospitalPartitionPMF_def, PMF.mix_apply]
  simp

/-- At `q₁ = 1`, `hospitalPartitionPMF` reduces to `PMF.pure hospitalS1`. -/
theorem hospitalPartitionPMF_one :
    hospitalPartitionPMF 1 zero_le_one le_rfl = PMF.pure hospitalS1 := by
  ext S
  rw [hospitalPartitionPMF_def, PMF.mix_apply]
  simp

/-- Induced distribution of the random block `Z(Y)` in the three-state hospital example. -/
def hospitalRandomBlockPMF (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) : PMF (Finset (Fin 3)) :=
  (hospitalPartitionPMF q₁ hq₀ hq₁).bind fun S ↦
    (hospitalPMF p₁ p₂ hp₁ hp₂ hp).map fun y ↦ S.part y

/-- Definitional unfolding of `hospitalRandomBlockPMF`. -/
lemma hospitalRandomBlockPMF_def (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ =
      (hospitalPartitionPMF q₁ hq₀ hq₁).bind fun S ↦
        (hospitalPMF p₁ p₂ hp₁ hp₂ hp).map fun y ↦ S.part y := rfl

private lemma hospitalRandomBlockPMF_apply_eq (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) (B : Finset (Fin 3)) :
    hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ B =
      ENNReal.ofReal q₁ * ((hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS1.part B) +
        ENNReal.ofReal (1 - q₁) * ((hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS2.part B) := by
  rw [hospitalRandomBlockPMF_def, PMF.bind_apply, tsum_fintype,
    ← Finset.sum_subset (Finset.subset_univ hospitalStructure) fun S _ hS ↦ by
      have h0 : hospitalPartitionPMF q₁ hq₀ hq₁ S = 0 :=
        ((hospitalPartitionPMF q₁ hq₀ hq₁).apply_eq_zero_iff S).2 fun h ↦
          hS (hospitalPartitionPMF_support_subset q₁ hq₀ hq₁ h)
      simp [h0],
    hospitalStructure_def, Finset.sum_pair hospitalS1_ne_hospitalS2,
    hospitalPartitionPMF_hospitalS1, hospitalPartitionPMF_hospitalS2]

private lemma hospitalS1_map_apply (p : PMF (Fin 3)) (y : Fin 3) :
    p.map hospitalS1.part {y} = p y := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    rw [hospitalS1_part]
    simp [hy'.symm]
  · intro h
    exact absurd (Finset.mem_univ y) h

private lemma hospitalS2_map_zero_of_notMem (p : PMF (Fin 3)) {B : Finset (Fin 3)}
    (hB : B ∉ hospitalS2.parts) :
    p.map hospitalS2.part B = 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_eq_zero fun y _ ↦ by
    have hmem : hospitalS2.part y ∈ hospitalS2.parts := hospitalS2.part_mem.2 (Finset.mem_univ y)
    have hne : B ≠ hospitalS2.part y := fun h ↦ hB (h ▸ hmem)
    simp [hne]

/-- Probability that the random block `Z(Y)` equals `{0}` is `q₁ * p₁`. -/
theorem hospitalRandomBlockPMF_toReal_singleton_zero (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ {0}).toReal = q₁ * p₁ := by
  rw [hospitalRandomBlockPMF_apply_eq, hospitalS1_map_apply,
    hospitalS2_map_zero_of_notMem _ (by rw [hospitalS2_parts]; decide), mul_zero, add_zero,
    hospitalPMF_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀, ENNReal.toReal_ofReal hp₁]

/-- Probability that the random block `Z(Y)` equals `{1}` is `q₁ * p₂`. -/
theorem hospitalRandomBlockPMF_toReal_singleton_one (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ {1}).toReal = q₁ * p₂ := by
  rw [hospitalRandomBlockPMF_apply_eq, hospitalS1_map_apply,
    hospitalS2_map_zero_of_notMem _ (by rw [hospitalS2_parts]; decide), mul_zero, add_zero,
    hospitalPMF_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀, ENNReal.toReal_ofReal hp₂]

/-- Probability that the random block `Z(Y)` equals `{2}` is `1 - p₁ - p₂`
(`= q₁ * p₃ + (1 - q₁) * p₃`). -/
theorem hospitalRandomBlockPMF_toReal_singleton_two (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ {2}).toReal = 1 - p₁ - p₂ := by
  have hmap2 : (hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS2.part {2} =
      hospitalPMF p₁ p₂ hp₁ hp₂ hp 2 := by
    have hne : (({2} : Finset (Fin 3)) = {0, 1}) = False := by decide
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [hospitalS2_part_zero, hospitalS2_part_one, hospitalS2_part_two, Fin.isValue,
      hne, ite_false, ite_true, zero_add]
  rw [hospitalRandomBlockPMF_apply_eq, hospitalS1_map_apply, hmap2, hospitalPMF_two,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀,
    ENNReal.toReal_ofReal (sub_nonneg.2 hq₁), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Probability that the random block `Z(Y)` equals `{0, 1}` is `(1 - q₁) * (p₁ + p₂)`. -/
theorem hospitalRandomBlockPMF_toReal_pair_zero_one (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁ {0, 1}).toReal =
      (1 - q₁) * (p₁ + p₂) := by
  have hmap1 : (hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS1.part {0, 1} = 0 := by
    have h0 : (({0, 1} : Finset (Fin 3)) = {0}) = False := by decide
    have h1 : (({0, 1} : Finset (Fin 3)) = {1}) = False := by decide
    have h2 : (({0, 1} : Finset (Fin 3)) = {2}) = False := by decide
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [hospitalS1_part, Fin.isValue, h0, h1, h2, ite_false, add_zero]
  have hmap2 : (hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS2.part {0, 1} =
      ENNReal.ofReal p₁ + ENNReal.ofReal p₂ := by
    have hne : (({0, 1} : Finset (Fin 3)) = {2}) = False := by decide
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [hospitalS2_part_zero, hospitalS2_part_one, hospitalS2_part_two, Fin.isValue,
      hne, ite_false, ite_true, add_zero, hospitalPMF_zero, hospitalPMF_one]
  rw [hospitalRandomBlockPMF_apply_eq, hmap1, hmap2, mul_zero, zero_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hq₁),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂]

/-- Every block in the support of `hospitalRandomBlockPMF` lies in `hospitalBlockUniverse`. -/
theorem hospitalRandomBlockPMF_support_subset (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    (hospitalRandomBlockPMF p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁).support ⊆
      (hospitalBlockUniverse : Set (Finset (Fin 3))) := by
  intro B hB
  rw [hospitalRandomBlockPMF_def, PMF.mem_support_bind_iff] at hB
  obtain ⟨S, hS, hB⟩ := hB
  rw [PMF.mem_support_map_iff] at hB
  obtain ⟨y, _, rfl⟩ := hB
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S,
    Finset.mem_coe.1 (hospitalPartitionPMF_support_subset q₁ hq₀ hq₁ hS),
    S.part_mem.2 (Finset.mem_univ y)⟩)

/-- Binary-entropy decomposition of the hospital structured entropy:
`H(Y_Z) = q₁ * H(Y) + (1 - q₁) * binEntropy (p₁ + p₂)`. -/
theorem hospitalStructuredEntropy_eq (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀ hq₁) =
      q₁ * pmfShannonEntropyReal (hospitalPMF p₁ p₂ hp₁ hp₂ hp) +
        (1 - q₁) * Real.binEntropy (p₁ + p₂) := by
  rw [pmfStructuredEntropy_eq_sum_of_support_subset _
      (hospitalPartitionPMF_support_subset q₁ hq₀ hq₁),
    hospitalStructure_def, Finset.sum_pair hospitalS1_ne_hospitalS2,
    hospitalPartitionPMF_toReal_hospitalS1, hospitalPartitionPMF_toReal_hospitalS2]
  have hS1 : pmfShannonEntropyReal ((hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS1.part) =
      pmfShannonEntropyReal (hospitalPMF p₁ p₂ hp₁ hp₂ hp) := by
    rw [← pmfStructuredEntropy_pure, hospitalS1_def, pmfStructuredEntropy_pure_bot]
  have hS2 : pmfShannonEntropyReal ((hospitalPMF p₁ p₂ hp₁ hp₂ hp).map hospitalS2.part) =
      Real.binEntropy (p₁ + p₂) := by
    rw [pmfShannonEntropyReal_map_part, hospitalS2_parts,
      Finset.sum_pair (by decide : ({0, 1} : Finset (Fin 3)) ≠ {2}),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
      hospitalPMF_toReal_zero, hospitalPMF_toReal_one, hospitalPMF_toReal_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring_nf
  rw [hS1, hS2]


end HospitalExample

end Papers.arxiv_2206_07122

end
