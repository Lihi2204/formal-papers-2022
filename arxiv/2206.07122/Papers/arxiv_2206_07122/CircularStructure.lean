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
public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circular 12-Month Structure on `SimpleGraph.cycleGraph 12`

Formalization of the circular 12-month structure on `SimpleGraph.cycleGraph 12` from Section 4.2
of Brian Lucena, *"Loss Functions for Classification using
Structured Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `monthS0`, `monthS1`, `monthS2`, `monthS3`: the singleton month partition and the three shifted
  quarterly partitions of `Fin 12`.
- `monthStructure`, `card_monthStructure`: the 4-partition circular month structure
  `𝕊_B = {S₀, S₁, S₂, S₃}` on `Fin 12`.
- `isConnectedSet_of_mem_monthStructure`, `mem_connectedSets_of_mem_monthStructure`: every block of
  every partition in `monthStructure` is a connected vertex set of `SimpleGraph.cycleGraph 12`.
- `monthRandomPartition`, `support_monthRandomPartition_subset`,
  `pmfStructuredEntropy_uniform_monthRandomPartition`,
  `pmfStructuredEntropy_uniform_monthRandomPartition_pos`: the parameterized circular random
  partition with weight `p₀` on `monthS0` and `(1 - p₀) / 3` on each quarterly partition, together
  with its exact uniform structured Shannon entropy `p₀ * Real.log 12 + (1 - p₀) * Real.log 4`.

## Source correspondence

Corresponds to Section 4.2 of `arXiv:2206.07122v1`:
- Circular 12-month partitions `S₀, S₁, S₂, S₃` and structure `𝕊_B`: `monthS0`–`monthS3`,
  `monthStructure`, `card_monthStructure`, `isConnectedSet_of_mem_monthStructure`.
- Parameterized circular random partition and uniform structured entropy: `monthRandomPartition`,
  `pmfStructuredEntropy_uniform_monthRandomPartition`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open PaperLib.SimpleGraph

namespace Papers.arxiv_2206_07122

section CircularStructure

private lemma existsUnique_mem_four_parts (A B C D : Finset (Fin 12))
    (hcover : A ∪ B ∪ C ∪ D = Finset.univ)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ∀ a ∈ (Finset.univ : Finset (Fin 12)),
      ∃! t ∈ ({A, B, C, D} : Finset (Finset (Fin 12))), a ∈ t := by
  intro a ha
  have ha' : a ∈ A ∪ B ∪ C ∪ D := hcover ▸ ha
  simp only [Finset.mem_union] at ha'
  rcases ha' with ((haA | haB) | haC) | haD
  · refine ⟨A, ⟨by simp, haA⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hat (Finset.disjoint_left.mp hAB haA)
    · exact absurd hat (Finset.disjoint_left.mp hAC haA)
    · exact absurd hat (Finset.disjoint_left.mp hAD haA)
  · refine ⟨B, ⟨by simp, haB⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd hat (Finset.disjoint_right.mp hAB haB)
    · rfl
    · exact absurd hat (Finset.disjoint_left.mp hBC haB)
    · exact absurd hat (Finset.disjoint_left.mp hBD haB)
  · refine ⟨C, ⟨by simp, haC⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd hat (Finset.disjoint_right.mp hAC haC)
    · exact absurd hat (Finset.disjoint_right.mp hBC haC)
    · rfl
    · exact absurd hat (Finset.disjoint_left.mp hCD haC)
  · refine ⟨D, ⟨by simp, haD⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd hat (Finset.disjoint_right.mp hAD haD)
    · exact absurd hat (Finset.disjoint_right.mp hBD haD)
    · exact absurd hat (Finset.disjoint_right.mp hCD haD)
    · rfl

private lemma monthS1_existsUnique :
    ∀ a ∈ (Finset.univ : Finset (Fin 12)),
      ∃! t ∈ ({{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}} : Finset (Finset (Fin 12))),
        a ∈ t := by
  apply existsUnique_mem_four_parts
  · ext x; fin_cases x <;> simp
  all_goals (rw [Finset.disjoint_left]; intro x hx; fin_cases x <;> simp_all)

private lemma monthS2_existsUnique :
    ∀ a ∈ (Finset.univ : Finset (Fin 12)),
      ∃! t ∈ ({{1, 2, 3}, {4, 5, 6}, {7, 8, 9}, {10, 11, 0}} : Finset (Finset (Fin 12))),
        a ∈ t := by
  apply existsUnique_mem_four_parts
  · ext x; fin_cases x <;> simp
  all_goals (rw [Finset.disjoint_left]; intro x hx; fin_cases x <;> simp_all)

private lemma monthS3_existsUnique :
    ∀ a ∈ (Finset.univ : Finset (Fin 12)),
      ∃! t ∈ ({{2, 3, 4}, {5, 6, 7}, {8, 9, 10}, {11, 0, 1}} : Finset (Finset (Fin 12))),
        a ∈ t := by
  apply existsUnique_mem_four_parts
  · ext x; fin_cases x <;> simp
  all_goals (rw [Finset.disjoint_left]; intro x hx; fin_cases x <;> simp_all)

/-- The singleton month partition `S₀` on `Fin 12`. -/
def monthS0 : Finpartition (Finset.univ : Finset (Fin 12)) := ⊥

/-- Definitional unfolding of `monthS0`. -/
lemma monthS0_def : monthS0 = (⊥ : Finpartition (Finset.univ : Finset (Fin 12))) := by rfl

/-- The quarterly month partition `S₁ = {{1,2,3}, {4,5,6}, {7,8,9}, {10,11,12}}` on `Fin 12`. -/
def monthS1 : Finpartition (Finset.univ : Finset (Fin 12)) :=
  Finpartition.ofExistsUnique {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}}
    (fun _ _ ↦ Finset.subset_univ _)
    (by exact monthS1_existsUnique)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.Nonempty.ne_empty ⟨0, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨3, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨6, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨9, by simp⟩).symm⟩)

/-- The shifted quarterly partition `S₂ = {{2,3,4}, {5,6,7}, {8,9,10}, {11,12,1}}` on `Fin 12`. -/
def monthS2 : Finpartition (Finset.univ : Finset (Fin 12)) :=
  Finpartition.ofExistsUnique {{1, 2, 3}, {4, 5, 6}, {7, 8, 9}, {10, 11, 0}}
    (fun _ _ ↦ Finset.subset_univ _)
    (by exact monthS2_existsUnique)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.Nonempty.ne_empty ⟨1, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨4, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨7, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨10, by simp⟩).symm⟩)

/-- The shifted quarterly partition `S₃ = {{3,4,5}, {6,7,8}, {9,10,11}, {12,1,2}}` on `Fin 12`. -/
def monthS3 : Finpartition (Finset.univ : Finset (Fin 12)) :=
  Finpartition.ofExistsUnique {{2, 3, 4}, {5, 6, 7}, {8, 9, 10}, {11, 0, 1}}
    (fun _ _ ↦ Finset.subset_univ _)
    (by exact monthS3_existsUnique)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.Nonempty.ne_empty ⟨2, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨5, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨8, by simp⟩).symm,
        (Finset.Nonempty.ne_empty ⟨11, by simp⟩).symm⟩)

/-- The parts of `monthS1`. -/
@[simp, grind =]
theorem parts_monthS1 :
    monthS1.parts = ({{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}} : Finset (Finset (Fin 12))) :=
  by rfl

/-- The parts of `monthS2`. -/
@[simp, grind =]
theorem parts_monthS2 :
    monthS2.parts = ({{1, 2, 3}, {4, 5, 6}, {7, 8, 9}, {10, 11, 0}} : Finset (Finset (Fin 12))) :=
  by rfl

/-- The parts of `monthS3`. -/
@[simp, grind =]
theorem parts_monthS3 :
    monthS3.parts = ({{2, 3, 4}, {5, 6, 7}, {8, 9, 10}, {11, 0, 1}} : Finset (Finset (Fin 12))) :=
  by rfl

/-- The 4-partition circular month structure `𝕊_B = {S₀, S₁, S₂, S₃}` on `Fin 12`. -/
def monthStructure : Finset (Finpartition (Finset.univ : Finset (Fin 12))) :=
  {monthS0, monthS1, monthS2, monthS3}

/-- Definitional unfolding of `monthStructure`. -/
lemma monthStructure_def :
    monthStructure = {monthS0, monthS1, monthS2, monthS3} := by rfl

private lemma monthS0_ne_monthS1 : monthS0 ≠ monthS1 := by
  intro h
  have hmem : ({0} : Finset (Fin 12)) ∈ monthS0.parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  rw [h, parts_monthS1] at hmem
  exact absurd hmem (by decide)

private lemma monthS0_ne_monthS2 : monthS0 ≠ monthS2 := by
  intro h
  have hmem : ({0} : Finset (Fin 12)) ∈ monthS0.parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  rw [h, parts_monthS2] at hmem
  exact absurd hmem (by decide)

private lemma monthS0_ne_monthS3 : monthS0 ≠ monthS3 := by
  intro h
  have hmem : ({0} : Finset (Fin 12)) ∈ monthS0.parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  rw [h, parts_monthS3] at hmem
  exact absurd hmem (by decide)

private lemma monthS1_ne_monthS2 : monthS1 ≠ monthS2 := by
  intro h
  have hmem : ({0, 1, 2} : Finset (Fin 12)) ∈ monthS1.parts := by simp
  rw [h, parts_monthS2] at hmem
  exact absurd hmem (by decide)

private lemma monthS1_ne_monthS3 : monthS1 ≠ monthS3 := by
  intro h
  have hmem : ({0, 1, 2} : Finset (Fin 12)) ∈ monthS1.parts := by simp
  rw [h, parts_monthS3] at hmem
  exact absurd hmem (by decide)

private lemma monthS2_ne_monthS3 : monthS2 ≠ monthS3 := by
  intro h
  have hmem : ({1, 2, 3} : Finset (Fin 12)) ∈ monthS2.parts := by simp
  rw [h, parts_monthS3] at hmem
  exact absurd hmem (by decide)

/-- The circular month structure `monthStructure` consists of 4 pairwise distinct partitions. -/
theorem card_monthStructure : monthStructure.card = 4 := by
  rw [monthStructure_def]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr monthS2_ne_monthS3
  · simp [monthS1_ne_monthS2, monthS1_ne_monthS3]
  · simp [monthS0_ne_monthS1, monthS0_ne_monthS2, monthS0_ne_monthS3]

private lemma isConnectedSet_triple_cycleGraph (a : Fin 12) :
    IsConnectedSet (SimpleGraph.cycleGraph 12)
      (({a, a + 1, a + 2} : Finset (Fin 12)) : Set (Fin 12)) := by
  rw [isConnectedSet_def, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨a + 1, by simp⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · refine SimpleGraph.Adj.reachable ?_
    change (SimpleGraph.cycleGraph 12).Adj (x + 1) x
    fin_cases x <;> decide
  · exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    change (SimpleGraph.cycleGraph 12).Adj (a + 1) (a + 2)
    fin_cases a <;> decide

/-- Every block `B` of every partition `S ∈ monthStructure` is a connected vertex set in
`SimpleGraph.cycleGraph 12`. -/
theorem isConnectedSet_of_mem_monthStructure
    {S : Finpartition (Finset.univ : Finset (Fin 12))} (hS : S ∈ monthStructure)
    {B : Finset (Fin 12)} (hB : B ∈ S.parts) :
    IsConnectedSet (SimpleGraph.cycleGraph 12) (B : Set (Fin 12)) := by
  rw [monthStructure_def] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · obtain ⟨k, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    rw [Finset.coe_singleton]
    exact isConnectedSet_singleton (SimpleGraph.cycleGraph 12) k
  · rw [parts_monthS1] at hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact isConnectedSet_triple_cycleGraph 0
    · exact isConnectedSet_triple_cycleGraph 3
    · exact isConnectedSet_triple_cycleGraph 6
    · exact isConnectedSet_triple_cycleGraph 9
  · rw [parts_monthS2] at hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact isConnectedSet_triple_cycleGraph 1
    · exact isConnectedSet_triple_cycleGraph 4
    · exact isConnectedSet_triple_cycleGraph 7
    · exact isConnectedSet_triple_cycleGraph 10
  · rw [parts_monthS3] at hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact isConnectedSet_triple_cycleGraph 2
    · exact isConnectedSet_triple_cycleGraph 5
    · exact isConnectedSet_triple_cycleGraph 8
    · exact isConnectedSet_triple_cycleGraph 11

/-- Every block `B` of every partition `S ∈ monthStructure` belongs to
`(SimpleGraph.cycleGraph 12).connectedSets`. -/
theorem mem_connectedSets_of_mem_monthStructure
    {S : Finpartition (Finset.univ : Finset (Fin 12))} (hS : S ∈ monthStructure)
    {B : Finset (Fin 12)} (hB : B ∈ S.parts) :
    B ∈ connectedSets (SimpleGraph.cycleGraph 12) :=
  mem_connectedSets_iff_isConnectedSet.mpr
    (isConnectedSet_of_mem_monthStructure hS hB)

noncomputable section

private lemma sum_monthWeight {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    ∑ S ∈ monthStructure,
      (if S = monthS0 then ENNReal.ofReal p₀
       else if S ∈ ({monthS1, monthS2, monthS3} : Finset _) then ENNReal.ofReal ((1 - p₀) / 3)
       else 0) = 1 := by
  have hs0 : monthS0 ∉ ({monthS1, monthS2, monthS3} : Finset _) := by
    simp [monthS0_ne_monthS1, monthS0_ne_monthS2, monthS0_ne_monthS3]
  have hs1 : monthS1 ∉ ({monthS2, monthS3} : Finset _) := by
    simp [monthS1_ne_monthS2, monthS1_ne_monthS3]
  have hs2 : monthS2 ≠ monthS3 := monthS2_ne_monthS3
  rw [monthStructure_def, Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_pair hs2]
  simp only [↓reduceIte, monthS0_ne_monthS1.symm, monthS0_ne_monthS2.symm,
    monthS0_ne_monthS3.symm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hnonneg : 0 ≤ (1 - p₀) / 3 := by linarith
  rw [← ENNReal.ofReal_add hnonneg hnonneg,
    ← ENNReal.ofReal_add hnonneg (add_nonneg hnonneg hnonneg),
    ← ENNReal.ofReal_add hp₀ (add_nonneg hnonneg (add_nonneg hnonneg hnonneg))]
  have hsum : p₀ + ((1 - p₀) / 3 + ((1 - p₀) / 3 + (1 - p₀) / 3)) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

private lemma monthWeight_eq_zero_of_notMem (p₀ : ℝ)
    {S : Finpartition (Finset.univ : Finset (Fin 12))} (hS : S ∉ monthStructure) :
    (if S = monthS0 then ENNReal.ofReal p₀
     else if S ∈ ({monthS1, monthS2, monthS3} : Finset _) then ENNReal.ofReal ((1 - p₀) / 3)
     else 0) = 0 := by
  rw [monthStructure_def, Finset.mem_insert, not_or] at hS
  simp [hS.1, hS.2]

/-- The circular 12-month random partition with singleton weight `p₀ ∈ [0, 1]`, assigning mass
`p₀` to `monthS0` and `(1 - p₀) / 3` to each of `monthS1`, `monthS2`, and `monthS3`. -/
def monthRandomPartition (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    PMF (Finpartition (Finset.univ : Finset (Fin 12))) :=
  PMF.ofFinset
    (fun S ↦
      if S = monthS0 then ENNReal.ofReal p₀
      else if S ∈ ({monthS1, monthS2, monthS3} : Finset _) then ENNReal.ofReal ((1 - p₀) / 3)
      else 0)
    monthStructure (by exact sum_monthWeight hp₀ hp₁)
    (by intro S hS; exact monthWeight_eq_zero_of_notMem p₀ hS)

/-- Definitional unfolding of `monthRandomPartition`. -/
lemma monthRandomPartition_def (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    monthRandomPartition p₀ hp₀ hp₁ =
      PMF.ofFinset
        (fun S ↦
          if S = monthS0 then ENNReal.ofReal p₀
          else if S ∈ ({monthS1, monthS2, monthS3} : Finset _) then ENNReal.ofReal ((1 - p₀) / 3)
          else 0)
        monthStructure (by exact sum_monthWeight hp₀ hp₁)
        (by intro S hS; exact monthWeight_eq_zero_of_notMem p₀ hS) := by rfl

/-- Evaluation of `monthRandomPartition` on `monthS0`. -/
@[simp, grind =]
theorem monthRandomPartition_apply_s0 (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    monthRandomPartition p₀ hp₀ hp₁ monthS0 = ENNReal.ofReal p₀ := by
  simp [monthRandomPartition_def]

/-- Evaluation of `monthRandomPartition` on `monthS1`. -/
@[simp, grind =]
theorem monthRandomPartition_apply_s1 (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    monthRandomPartition p₀ hp₀ hp₁ monthS1 = ENNReal.ofReal ((1 - p₀) / 3) := by
  simp [monthRandomPartition_def, monthS0_ne_monthS1.symm]

/-- Evaluation of `monthRandomPartition` on `monthS2`. -/
@[simp, grind =]
theorem monthRandomPartition_apply_s2 (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    monthRandomPartition p₀ hp₀ hp₁ monthS2 = ENNReal.ofReal ((1 - p₀) / 3) := by
  simp [monthRandomPartition_def, monthS0_ne_monthS2.symm]

/-- Evaluation of `monthRandomPartition` on `monthS3`. -/
@[simp, grind =]
theorem monthRandomPartition_apply_s3 (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    monthRandomPartition p₀ hp₀ hp₁ monthS3 = ENNReal.ofReal ((1 - p₀) / 3) := by
  simp [monthRandomPartition_def, monthS0_ne_monthS3.symm]

/-- Evaluation of `monthRandomPartition` outside `monthStructure`. -/
theorem monthRandomPartition_apply_of_notMem (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1)
    {S : Finpartition (Finset.univ : Finset (Fin 12))} (hS : S ∉ monthStructure) :
    monthRandomPartition p₀ hp₀ hp₁ S = 0 := by
  rw [monthRandomPartition_def, PMF.ofFinset_apply]
  exact monthWeight_eq_zero_of_notMem p₀ hS

/-- The support of `monthRandomPartition p₀ hp₀ hp₁` is contained in `monthStructure`. -/
theorem support_monthRandomPartition_subset (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    (monthRandomPartition p₀ hp₀ hp₁).support ⊆
      (monthStructure : Set (Finpartition (Finset.univ : Finset (Fin 12)))) := by
  rw [monthRandomPartition_def, PMF.support_ofFinset]
  exact Set.inter_subset_left

private lemma pmfShannonEntropyReal_uniform_of_four_three
    {S : Finpartition (Finset.univ : Finset (Fin 12))}
    (hcard : S.parts.card = 4) (hblocks : ∀ B ∈ S.parts, B.card = 3) :
    InformationTheory.pmfShannonEntropyReal ((PMF.uniformFintype (Fin 12)).map S.part) =
      Real.log 4 := by
  rw [pmfShannonEntropyReal_map_part]
  have hterm : ∀ B ∈ S.parts,
      Real.negMulLog (∑ y ∈ B, (PMF.uniformFintype (Fin 12) y).toReal) =
        (4 : ℝ)⁻¹ * Real.log 4 := fun B hB ↦ by
    have hsum : ∑ y ∈ B, (PMF.uniformFintype (Fin 12) y).toReal = (4 : ℝ)⁻¹ := by
      have hunif : ∀ y ∈ B, (PMF.uniformFintype (Fin 12) y).toReal = (12 : ℝ)⁻¹ := fun y _ ↦ by
        simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]
      rw [Finset.sum_congr rfl hunif, Finset.sum_const, nsmul_eq_mul, hblocks B hB]
      norm_num
    rw [hsum, Real.negMulLog, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  push_cast
  ring

/-- Exact structured Shannon entropy of the uniform distribution on `Fin 12` under
`monthRandomPartition p₀ hp₀ hp₁`: `p₀ * Real.log 12 + (1 - p₀) * Real.log 4`. -/
theorem pmfStructuredEntropy_uniform_monthRandomPartition
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    pmfStructuredEntropy (PMF.uniformFintype (Fin 12))
        (monthRandomPartition p₀ hp₀ hp₁) =
      p₀ * Real.log 12 + (1 - p₀) * Real.log 4 := by
  rw [pmfStructuredEntropy_eq_sum_of_support_subset _
    (support_monthRandomPartition_subset p₀ hp₀ hp₁)]
  have hs0 : monthS0 ∉ ({monthS1, monthS2, monthS3} : Finset _) := by
    simp [monthS0_ne_monthS1, monthS0_ne_monthS2, monthS0_ne_monthS3]
  have hs1 : monthS1 ∉ ({monthS2, monthS3} : Finset _) := by
    simp [monthS1_ne_monthS2, monthS1_ne_monthS3]
  have hs2 : monthS2 ≠ monthS3 := monthS2_ne_monthS3
  rw [monthStructure_def, Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_pair hs2]
  have hS0 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin 12)).map monthS0.part) = Real.log 12 := by
    rw [← pmfStructuredEntropy_pure, monthS0_def,
      pmfStructuredEntropy_pure_bot,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have hS1 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin 12)).map monthS1.part) = Real.log 4 :=
    pmfShannonEntropyReal_uniform_of_four_three (by rw [parts_monthS1]; decide) fun B hB ↦ by
      rw [parts_monthS1] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> decide
  have hS2 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin 12)).map monthS2.part) = Real.log 4 :=
    pmfShannonEntropyReal_uniform_of_four_three (by rw [parts_monthS2]; decide) fun B hB ↦ by
      rw [parts_monthS2] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> decide
  have hS3 : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin 12)).map monthS3.part) = Real.log 4 :=
    pmfShannonEntropyReal_uniform_of_four_three (by rw [parts_monthS3]; decide) fun B hB ↦ by
      rw [parts_monthS3] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> decide
  have hq0 : (monthRandomPartition p₀ hp₀ hp₁ monthS0).toReal = p₀ := by
    rw [monthRandomPartition_apply_s0, ENNReal.toReal_ofReal hp₀]
  have hq1 : (monthRandomPartition p₀ hp₀ hp₁ monthS1).toReal = (1 - p₀) / 3 := by
    rw [monthRandomPartition_apply_s1, ENNReal.toReal_ofReal (by linarith)]
  have hq2 : (monthRandomPartition p₀ hp₀ hp₁ monthS2).toReal = (1 - p₀) / 3 := by
    rw [monthRandomPartition_apply_s2, ENNReal.toReal_ofReal (by linarith)]
  have hq3 : (monthRandomPartition p₀ hp₀ hp₁ monthS3).toReal = (1 - p₀) / 3 := by
    rw [monthRandomPartition_apply_s3, ENNReal.toReal_ofReal (by linarith)]
  rw [hq0, hq1, hq2, hq3, hS0, hS1, hS2, hS3]
  ring

/-- The structured Shannon entropy of the uniform distribution on `Fin 12` under
`monthRandomPartition p₀ hp₀ hp₁` is strictly positive for all `p₀ ∈ [0, 1]`. -/
theorem pmfStructuredEntropy_uniform_monthRandomPartition_pos
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    0 < pmfStructuredEntropy (PMF.uniformFintype (Fin 12))
      (monthRandomPartition p₀ hp₀ hp₁) := by
  rw [pmfStructuredEntropy_uniform_monthRandomPartition]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_12 : Real.log 4 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
  nlinarith

end

end CircularStructure

end Papers.arxiv_2206_07122
