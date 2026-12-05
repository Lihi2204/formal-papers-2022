module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.PriorTheorems
public import Papers.arxiv_2212_05325.Subgroups
public import Papers.arxiv_2212_05325.WalshFourier

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.MainTheorem

/-!
# Concrete Measure Families and Counterexamples on $\mathbb{Z}_2^3$ (Examples 5–9)

This module formalizes Examples 5–9 from Section 3 of `arXiv:2212.05325`, covering conditions
`CondII2`, `CondII3`, and `CondII4`, membership in $TEC(\mathbb{Z}_2^3)$, and counterexamples
failing the characterizing conditions and failing to have a trivial equivalence class.

## Main declarations

* `example5Measure`, `instIsProbabilityMeasureExample5Measure`, `example5_condII2`,
  `example5_satisfiesMainConditions`, `example5_hasTrivialEquivalenceClass`: family satisfying
  condition `CondII2` and belonging to $TEC(\mathbb{Z}_2^3)$.
* `example6Measure`, `instIsProbabilityMeasureExample6Measure`, `example6_condII3`,
  `example6_satisfiesMainConditions`, `example6_hasTrivialEquivalenceClass`: family satisfying
  condition `CondII3` and belonging to $TEC(\mathbb{Z}_2^3)$.
* `example7Measure`, `instIsProbabilityMeasureExample7Measure`, `example7_condII4`,
  `example7_satisfiesMainConditions`, `example7_hasTrivialEquivalenceClass`: family satisfying
  condition `CondII4` and belonging to $TEC(\mathbb{Z}_2^3)$.
* `example8Measure`, `instIsProbabilityMeasureExample8Measure`, `example8CounterMeasure`,
  `instIsProbabilityMeasureExample8CounterMeasure`, `example8_not_satisfiesMainConditions`,
  `example8_not_hasTrivialEquivalenceClass`: counterexample with $a_{\max} > 1/4$.
* `example9Measure`, `instIsProbabilityMeasureExample9Measure`, `example9CounterMeasure`,
  `instIsProbabilityMeasureExample9CounterMeasure`, `example9_not_satisfiesMainConditions`,
  `example9_not_hasTrivialEquivalenceClass`, `example9Measure_eq_haar`,
  `example9_haar_hasTrivialEquivalenceClass`: counterexample with $a_{\max} \le 1/4$ and the
  uniform Haar measure at $\varepsilon = 1/8$.

## Source correspondence

* `main.tex`, Section 3 (Examples 5–9, lines 630–791).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section Examples5To7

private lemma coe_subgroupCarrier (K : AddSubgroup Z2Cube) :
    (K : Set Z2Cube) = (subgroupCarrier K : Set Z2Cube) := by
  ext x
  rw [Finset.mem_coe, mem_subgroupCarrier_iff, SetLike.mem_coe]

private lemma pair_set_eq_finset {a b c d : Z2Cube} (ha : a = c) (hb : b = d) :
    ({a, b} : Set Z2Cube) = (({c, d} : Finset Z2Cube) : Set Z2Cube) := by
  subst ha hb
  simp

private lemma not_le_of_not_mem {H K : AddSubgroup Z2Cube} {x : Z2Cube}
    (hxH : x ∈ H) (hxK : ¬x ∈ K) : ¬(H ≤ K) :=
  fun hle ↦ hxK (hle hxH)

private lemma inU_four {a : Fin 8 → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) {E : Finset Z2Cube} {p q r s : Z2Cube}
    (hE : E = {p, q, r, s}) (y : Z2Cube)
    (hgt : a (cubeIndex p) + a (cubeIndex q) + a (cubeIndex r) + a (cubeIndex s) <
      2 * a (cubeIndex y))
    (hy : y ∈ ({p, q, r, s} : Finset Z2Cube) := by decide)
    (hpq : p ≠ q := by decide) (hpr : p ≠ r := by decide) (hps : p ≠ s := by decide)
    (hqr : q ≠ r := by decide) (hqs : q ≠ s := by decide) (hrs : r ≠ s := by decide) :
    InU (cubeMeasure a ha_nonneg ha_sum) E := by
  subst hE
  refine inU_of_mem hy ?_
  rw [cubeMeasure_real_singleton, cubeMeasure_real_finset,
    sum_finset_four _ hpq hpr hps hqr hqs hrs]
  exact hgt

private lemma inV_four {a : Fin 8 → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) {E : Finset Z2Cube} {p q r s : Z2Cube}
    (hE : E = {p, q, r, s}) (y : Z2Cube)
    (hlt : 1 / 2 + 2 * a (cubeIndex y) <
      a (cubeIndex p) + a (cubeIndex q) + a (cubeIndex r) + a (cubeIndex s))
    (hy : y ∈ ({p, q, r, s} : Finset Z2Cube) := by decide)
    (hpq : p ≠ q := by decide) (hpr : p ≠ r := by decide) (hps : p ≠ s := by decide)
    (hqr : q ≠ r := by decide) (hqs : q ≠ s := by decide) (hrs : r ≠ s := by decide) :
    InV (cubeMeasure a ha_nonneg ha_sum) E := by
  subst hE
  refine inV_of_mem hy ?_
  rw [cubeMeasure_real_singleton, cubeMeasure_real_finset,
    sum_finset_four _ hpq hpr hps hqr hqs hrs]
  exact hlt

private lemma condProjX1Haar_cubeMeasure_H1_K1 (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) (hK : a 0 + a 2 + a 3 + a 6 = 1 / 2)
    (hC : a 1 + a 4 + a 5 + a 7 = 1 / 2) :
    CondProjX1Haar (cubeMeasure a ha_nonneg ha_sum) H₁ K₁ := by
  rw [condProjX1Haar_iff]
  intro g hg
  rw [mem_H₁_iff] at hg
  rw [coe_subgroupCarrier K₁, subgroupCarrier_K₁, cubeMeasure_real_image_finset]
  rcases hg with rfl | rfl
  · have himg : ({x₀, x₂, x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₀ + x) =
        {x₀, x₂, x₃, x₆} := by decide
    rw [himg, sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, hK]
  · have himg : ({x₀, x₂, x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₁ + x) =
        {x₁, x₄, x₅, x₇} := by decide
    rw [himg, sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), cubeIndex_x₁, cubeIndex_x₄, cubeIndex_x₅, cubeIndex_x₇, hC]

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the fifth parametric family with
$0 \le \varepsilon \le 1/24$. -/
noncomputable def example5Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 => 8 / 24 + 3 * ε
  | 1 => 7 / 24 + 3 * ε
  | 2 | 3 | 6 => 2 / 24 - ε
  | 4 | 5 | 7 => 1 / 24 - ε

/-- Nonnegativity of `example5Weights` for $0 \le \varepsilon \le 1/24$. -/
lemma example5Weights_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) (i : Fin 8) :
    0 ≤ example5Weights ε i := by
  fin_cases i <;> simp only [example5Weights] <;> linarith

/-- Unit total mass of `example5Weights`. -/
lemma example5Weights_sum (ε : ℝ) : ∑ i : Fin 8, example5Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example5Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example5Weights ε`. -/
noncomputable def example5Measure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) : Measure Z2Cube :=
  cubeMeasure (example5Weights ε) (example5Weights_nonneg hε0 hε1) (example5Weights_sum ε)

instance instIsProbabilityMeasureExample5Measure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) :
    IsProbabilityMeasure (example5Measure ε hε0 hε1) := by
  rw [example5Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Lower bound $a_{\max} > 1/4$ for `example5Measure`. -/
theorem example5_maxMass_gt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) :
    1 / 4 < maxMass (example5Measure ε hε0 hε1) := by
  refine lt_maxMass_of_mem 0 ?_
  rw [example5Measure, cubeMeasure_mass]; simp only [example5Weights]; linarith

/-- Verification of `CondII2` for `example5Measure`. -/
theorem example5_condII2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) :
    CondII2 (example5Measure ε hε0 hε1) H₁ := by
  rw [condII2_iff]
  refine ⟨⟨K₁, K₁_mem_A2, ?_, ?_⟩, ?_⟩
  · intro hle
    have h1 : x₁ ∈ K₁ := hle ((mem_H₁_iff x₁).mpr (Or.inr rfl))
    rw [mem_K₁_iff] at h1; revert h1; decide
  · rw [inW_iff]
    refine ⟨x₁, (mem_H₁_iff x₁).mpr (Or.inr rfl), by decide, ?_⟩
    have hpair : ∀ {s t : Z2Cube}, x₁ + s = t → x₀ ≠ t → x₁ ≠ s →
        example5Weights ε 0 + example5Weights ε (cubeIndex t) =
          example5Weights ε 1 + example5Weights ε (cubeIndex s) →
        (example5Measure ε hε0 hε1).real {0, x₁ + s} =
          (example5Measure ε hε0 hε1).real {x₁, s} := by
      intro s t hst h0t h1s hw
      rw [pair_set_eq_finset (by decide : (0 : Z2Cube) = x₀) hst, pair_set_eq_finset rfl rfl,
        example5Measure, cubeMeasure_real_finset, cubeMeasure_real_finset,
        sum_finset_two _ h0t, sum_finset_two _ h1s, cubeIndex_x₀, cubeIndex_x₁, hw]
    intro s hs hs0
    rw [mem_K₁_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd (by decide : x₀ = 0) hs0
    · exact hpair (by decide : x₁ + x₂ = x₄) (by decide) (by decide)
        (by simp [example5Weights]; ring)
    · exact hpair (by decide : x₁ + x₃ = x₅) (by decide) (by decide)
        (by simp [example5Weights]; ring)
    · exact hpair (by decide : x₁ + x₆ = x₇) (by decide) (by decide)
        (by simp [example5Weights]; ring)
  · intro K hK hnotle
    have hnot_sub : ∀ {S : AddSubgroup Z2Cube}, x₁ ∈ S → ¬(H₁ ≤ S) → False :=
      fun {S} hx1 hle ↦ hle fun z hz ↦ by
        rw [mem_H₁_iff] at hz
        rcases hz with rfl | rfl
        · rw [show x₀ = (0 : Z2Cube) by decide]; exact S.zero_mem
        · exact hx1
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₁ x₀ (by simp [example5Weights]; linarith))
    · exact absurd ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl))) (fun h ↦ hnot_sub h hnotle)
    · exact absurd ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl))) (fun h ↦ hnot_sub h hnotle)
    · exact absurd ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl))) (fun h ↦ hnot_sub h hnotle)
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₅ x₀ (by simp [example5Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₆ x₀ (by simp [example5Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₇ x₀ (by simp [example5Weights]; linarith))

/-- `example5Measure` satisfies `SatisfiesMainConditions`. -/
theorem example5_satisfiesMainConditions {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) :
    SatisfiesMainConditions (example5Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inr ⟨example5_maxMass_gt hε0 hε1, Or.inr (Or.inl (example5_condII2 hε0 hε1))⟩⟩

/-- `example5Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $0 \le \varepsilon \le 1/24$. -/
theorem example5_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 24) :
    HasTrivialEquivalenceClass (example5Measure ε hε0 hε1) := by
  have hmax : maxMass (example5Measure ε hε0 hε1) = mass (example5Measure ε hε0 hε1) 0 := by
    rw [maxMass_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun k : Fin 8 ↦ mass (example5Measure ε hε0 hε1) k) (Finset.mem_univ 0))
    rw [example5Measure, cubeMeasure_mass, cubeMeasure_mass]
    fin_cases i <;> simp only [example5Weights] <;> linarith
  exact (theorem4 _ hmax).mpr (example5_satisfiesMainConditions hε0 hε1)

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the sixth parametric family with
$1/16 < \varepsilon < 1/8$. -/
noncomputable def example6Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 => 1 / 4 + ε
  | 1 | 4 | 5 | 7 => 1 / 8 - ε
  | 2 | 3 => 1 / 8 + ε
  | 6 => ε

/-- Nonnegativity of `example6Weights` for $1/16 < \varepsilon < 1/8$. -/
lemma example6Weights_nonneg {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) (i : Fin 8) :
    0 ≤ example6Weights ε i := by
  fin_cases i <;> simp only [example6Weights] <;> linarith

/-- Unit total mass of `example6Weights`. -/
lemma example6Weights_sum (ε : ℝ) : ∑ i : Fin 8, example6Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example6Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example6Weights ε`. -/
noncomputable def example6Measure (ε : ℝ) (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) : Measure Z2Cube :=
  cubeMeasure (example6Weights ε) (example6Weights_nonneg hε0 hε1) (example6Weights_sum ε)

instance instIsProbabilityMeasureExample6Measure {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) :
    IsProbabilityMeasure (example6Measure ε hε0 hε1) := by
  rw [example6Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Lower bound $a_{\max} > 1/4$ for `example6Measure`. -/
theorem example6_maxMass_gt {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) :
    1 / 4 < maxMass (example6Measure ε hε0 hε1) := by
  refine lt_maxMass_of_mem 0 ?_
  rw [example6Measure, cubeMeasure_mass]; simp only [example6Weights]; linarith

/-- Verification of `CondII3` for `example6Measure` with $E = \{x_2, x_3\}$. -/
theorem example6_condII3 {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) :
    CondII3 (example6Measure ε hε0 hε1) H₁ K₁ := by
  rw [condII3_iff]
  refine ⟨⟨{x₂, x₃}, ?_, by decide, ?_⟩, ?_⟩
  · intro x hx; rw [mem_K₁_iff]; revert x hx; decide
  · intro g hg
    have hdiff : subgroupCarrier K₁ \ {x₂, x₃} = {x₀, x₆} := by
      rw [subgroupCarrier_K₁]; decide
    rw [hdiff, example6Measure, cubeMeasure_real_finset, cubeMeasure_real_finset]
    rw [mem_H₁_iff] at hg
    rcases hg with rfl | rfl
    · have hi1 : ({x₂, x₃} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₂, x₃} := by decide
      have hi2 : ({x₀, x₆} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₆} := by decide
      rw [hi1, hi2, sum_finset_two _ (by decide), sum_finset_two _ (by decide)]
      simp only [cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, example6Weights]; ring
    · have hi1 : ({x₂, x₃} : Finset Z2Cube).image (fun x ↦ x₁ + x) = {x₄, x₅} := by decide
      have hi2 : ({x₀, x₆} : Finset Z2Cube).image (fun x ↦ x₁ + x) = {x₁, x₇} := by decide
      rw [hi1, hi2, sum_finset_two _ (by decide), sum_finset_two _ (by decide)]
      simp only [cubeIndex_x₁, cubeIndex_x₄, cubeIndex_x₅, cubeIndex_x₇, example6Weights]
  · intro K hK hneK1
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneK1
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₂ x₀ (by simp [example6Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₃ x₀ (by simp [example6Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₄ x₀ (by simp [example6Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₅ x₀ (by simp [example6Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₆ x₀ (by simp [example6Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₇ x₀ (by simp [example6Weights]; linarith))

/-- `example6Measure` satisfies `SatisfiesMainConditions`. -/
theorem example6_satisfiesMainConditions {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) :
    SatisfiesMainConditions (example6Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inr ⟨example6_maxMass_gt hε0 hε1, Or.inr (Or.inr (Or.inl (example6_condII3 hε0 hε1)))⟩⟩

/-- `example6Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $1/16 < \varepsilon < 1/8$. -/
theorem example6_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 1 / 16 < ε) (hε1 : ε < 1 / 8) :
    HasTrivialEquivalenceClass (example6Measure ε hε0 hε1) := by
  have hmax : maxMass (example6Measure ε hε0 hε1) = mass (example6Measure ε hε0 hε1) 0 := by
    rw [maxMass_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun k : Fin 8 ↦ mass (example6Measure ε hε0 hε1) k) (Finset.mem_univ 0))
    rw [example6Measure, cubeMeasure_mass, cubeMeasure_mass]
    fin_cases i <;> simp only [example6Weights] <;> linarith
  exact (theorem4 _ hmax).mpr (example6_satisfiesMainConditions hε0 hε1)

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the seventh parametric family with
$0 < \varepsilon < 3/16$. -/
noncomputable def example7Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 => 1 / 2 - ε
  | 2 | 3 | 6 => ε / 3
  | 1 | 4 | 5 | 7 => 1 / 8

/-- Nonnegativity of `example7Weights` for $0 < \varepsilon < 3/16$. -/
lemma example7Weights_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) (i : Fin 8) :
    0 ≤ example7Weights ε i := by
  fin_cases i <;> simp only [example7Weights] <;> linarith

/-- Unit total mass of `example7Weights`. -/
lemma example7Weights_sum (ε : ℝ) : ∑ i : Fin 8, example7Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example7Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example7Weights ε`. -/
noncomputable def example7Measure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 3 / 16) : Measure Z2Cube :=
  cubeMeasure (example7Weights ε) (example7Weights_nonneg hε0 hε1) (example7Weights_sum ε)

instance instIsProbabilityMeasureExample7Measure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) :
    IsProbabilityMeasure (example7Measure ε hε0 hε1) := by
  rw [example7Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Lower bound $a_{\max} > 1/4$ for `example7Measure`. -/
theorem example7_maxMass_gt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) :
    1 / 4 < maxMass (example7Measure ε hε0 hε1) := by
  refine lt_maxMass_of_mem 0 ?_
  rw [example7Measure, cubeMeasure_mass]; simp only [example7Weights]; linarith

/-- Verification of `CondII4` for `example7Measure`. -/
theorem example7_condII4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) :
    CondII4 (example7Measure ε hε0 hε1) H₁ K₁ := by
  rw [condII4_iff]
  refine ⟨condProjX1Haar_cubeMeasure_H1_K1 _ _ _
      (by simp only [example7Weights]; ring) (by simp only [example7Weights]; ring), ?_, ?_⟩
  · intro K hK hneK1
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneK1
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₂ x₃ (by simp [example7Weights]; linarith))
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₃ x₂ (by simp [example7Weights]; linarith))
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₄ x₆ (by simp [example7Weights]; linarith))
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₅ x₃ (by simp [example7Weights]; linarith))
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₆ x₂ (by simp [example7Weights]; linarith))
    · exact Or.inl (inV_four _ _ subgroupCarrier_K₇ x₆ (by simp [example7Weights]; linarith))
  · intro K hK
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₁ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₂ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₃ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₄ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₅ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₆ x₀ (by simp [example7Weights]; linarith))
    · exact Or.inl (inU_four _ _ subgroupCarrier_K₇ x₀ (by simp [example7Weights]; linarith))

/-- `example7Measure` satisfies `SatisfiesMainConditions`. -/
theorem example7_satisfiesMainConditions {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) :
    SatisfiesMainConditions (example7Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inr ⟨example7_maxMass_gt hε0 hε1, Or.inr (Or.inr (Or.inr (example7_condII4 hε0 hε1)))⟩⟩

/-- `example7Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $0 < \varepsilon < 3/16$. -/
theorem example7_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 16) :
    HasTrivialEquivalenceClass (example7Measure ε hε0 hε1) := by
  have hmax : maxMass (example7Measure ε hε0 hε1) = mass (example7Measure ε hε0 hε1) 0 := by
    rw [maxMass_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun k : Fin 8 ↦ mass (example7Measure ε hε0 hε1) k) (Finset.mem_univ 0))
    rw [example7Measure, cubeMeasure_mass, cubeMeasure_mass]
    fin_cases i <;> simp only [example7Weights] <;> linarith
  exact (theorem4 _ hmax).mpr (example7_satisfiesMainConditions hε0 hε1)

end Examples5To7

section Counterexamples8And9

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the first counterexample family with
$0 < \varepsilon \le 1/20$. -/
noncomputable def example8Weights (ε : ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then 1 / 4 + ε else (3 / 4 - ε) / 7

/-- Nonnegativity of `example8Weights` for $0 < \varepsilon \le 1/20$. -/
lemma example8Weights_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) (i : Fin 8) :
    0 ≤ example8Weights ε i := by
  by_cases hi : i = 0 <;> simp [example8Weights, hi] <;> linarith

/-- Unit total mass of `example8Weights`. -/
lemma example8Weights_sum (ε : ℝ) : ∑ i : Fin 8, example8Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example8Weights]; norm_num; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example8Weights ε`. -/
noncomputable def example8Measure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) : Measure Z2Cube :=
  cubeMeasure (example8Weights ε) (example8Weights_nonneg hε0 hε1) (example8Weights_sum ε)

instance instIsProbabilityMeasureExample8Measure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    IsProbabilityMeasure (example8Measure ε hε0 hε1) := by
  rw [example8Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Lower bound $a_{\max} > 1/4$ for `example8Measure`. -/
theorem example8_maxMass_gt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    1 / 4 < maxMass (example8Measure ε hε0 hε1) := by
  refine lt_maxMass_of_mem 0 ?_
  rw [example8Measure, cubeMeasure_mass]; simp only [example8Weights, ↓reduceIte]; linarith

private lemma example8_not_inU_of_card_four {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    {E : Finset Z2Cube} (hcard : E.card = 4) :
    ¬InU (example8Measure ε hε0 hε1) E := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  refine not_inU_of_forall hne fun y hy ↦ ?_
  have hpt_ge : ∀ z : Z2Cube, (3 / 4 - ε) / 7 ≤ example8Weights ε (cubeIndex z) := fun z ↦ by
    by_cases hz : cubeIndex z = 0 <;> simp [example8Weights, hz]; linarith
  have hpt_ne : ∀ z : Z2Cube, z ≠ x₀ → example8Weights ε (cubeIndex z) = (3 / 4 - ε) / 7 :=
    fun z hz ↦ by
      have hiz : cubeIndex z ≠ 0 := fun h ↦
        hz (by rw [← cubeElem_cubeIndex z, h, cubeElem_def 0])
      simp [example8Weights, hiz]
  rw [example8Measure, cubeMeasure_real_singleton, cubeMeasure_real_finset]
  by_cases hx0 : x₀ ∈ E
  · have hpt_le : example8Weights ε (cubeIndex y) ≤ 1 / 4 + ε := by
      by_cases hy0 : cubeIndex y = 0 <;> simp [example8Weights, hy0]; linarith
    have hsum_erase : 3 * ((3 / 4 - ε) / 7) ≤
        ∑ z ∈ E.erase x₀, example8Weights ε (cubeIndex z) := by
      have hle : ∑ _z ∈ E.erase x₀, (3 / 4 - ε) / 7 ≤
          ∑ z ∈ E.erase x₀, example8Weights ε (cubeIndex z) :=
        Finset.sum_le_sum fun z _ ↦ hpt_ge z
      simpa [Finset.card_erase_of_mem hx0, hcard] using hle
    have hsum_eq := (Finset.add_sum_erase E (fun z ↦ example8Weights ε (cubeIndex z)) hx0).symm
    have h0 : example8Weights ε (cubeIndex x₀) = 1 / 4 + ε := by simp [example8Weights]
    linarith
  · have hsum_eq : ∑ z ∈ E, example8Weights ε (cubeIndex z) = 4 * ((3 / 4 - ε) / 7) := by
      rw [Finset.sum_congr rfl fun z hz ↦ hpt_ne z (fun h ↦ hx0 (h ▸ hz)),
        Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    rw [hpt_ne y (fun h ↦ hx0 (h ▸ hy)), hsum_eq]
    linarith

private lemma example8_not_inU_carrier_or_compl {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    ¬(InU (example8Measure ε hε0 hε1) (subgroupCarrier K) ∨
      InU (example8Measure ε hε0 hε1) (cosetCompl K)) := by
  have hKcard : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  have hCcard : (cosetCompl K).card = 4 := by
    have hpart := card_subgroupCarrier_add_cosetCompl K
    have h8 : Fintype.card Z2Cube = 8 := by decide
    omega
  rintro (h1 | h2)
  · exact example8_not_inU_of_card_four hε0 hε1 hKcard h1
  · exact example8_not_inU_of_card_four hε0 hε1 hCcard h2

/-- `example8Measure` fails `CondII1`. -/
theorem example8_not_condII1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    ¬CondII1 (example8Measure ε hε0 hε1) := by
  rw [condII1_iff]
  exact fun h ↦ example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h K₁ K₁_mem_A2).1

/-- `example8Measure` fails `CondII2` for every $X_1 \in \mathfrak{A}_1$. -/
theorem example8_not_condII2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) :
    ¬CondII2 (example8Measure ε hε0 hε1) X₁ := by
  rw [condII2_iff]
  intro ⟨_, h2⟩
  rcases (mem_A1_iff X₁).mp hX₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h2 K₁ K₁_mem_A2
      (not_le_of_not_mem ((mem_H₁_iff x₁).mpr (Or.inr rfl)) (by rw [mem_K₁_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₂_mem_A2 (h2 K₂ K₂_mem_A2
      (not_le_of_not_mem ((mem_H₂_iff x₂).mpr (Or.inr rfl)) (by rw [mem_K₂_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₃_mem_A2 (h2 K₃ K₃_mem_A2
      (not_le_of_not_mem ((mem_H₃_iff x₃).mpr (Or.inr rfl)) (by rw [mem_K₃_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h2 K₁ K₁_mem_A2
      (not_le_of_not_mem ((mem_H₄_iff x₄).mpr (Or.inr rfl)) (by rw [mem_K₁_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h2 K₁ K₁_mem_A2
      (not_le_of_not_mem ((mem_H₅_iff x₅).mpr (Or.inr rfl)) (by rw [mem_K₁_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₂_mem_A2 (h2 K₂ K₂_mem_A2
      (not_le_of_not_mem ((mem_H₆_iff x₆).mpr (Or.inr rfl)) (by rw [mem_K₂_iff]; decide)))
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h2 K₁ K₁_mem_A2
      (not_le_of_not_mem ((mem_H₇_iff x₇).mpr (Or.inr rfl)) (by rw [mem_K₁_iff]; decide)))

/-- `example8Measure` fails `CondII3` for all $X_1 \in \mathfrak{A}_1$ and
$X_2 \in \mathfrak{A}_2$. -/
theorem example8_not_condII3 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    (X₁ : AddSubgroup Z2Cube) {X₂ : AddSubgroup Z2Cube} (_hX₂ : X₂ ∈ A2) :
    ¬CondII3 (example8Measure ε hε0 hε1) X₁ X₂ := by
  rw [condII3_iff]
  intro ⟨_, h2⟩
  by_cases hX1 : X₂ = K₁
  · subst hX1
    have hne : K₂ ≠ K₁ := by
      intro h
      have h1 : x₁ ∈ K₁ := h ▸ ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl)))
      rw [mem_K₁_iff] at h1; revert h1; decide
    exact example8_not_inU_carrier_or_compl hε0 hε1 K₂_mem_A2 (h2 K₂ K₂_mem_A2 hne)
  · exact example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h2 K₁ K₁_mem_A2 (Ne.symm hX1))

/-- `example8Measure` fails `CondII4` for all $X_1 \in \mathfrak{A}_1$ and
$X_2 \in \mathfrak{A}_2$. -/
theorem example8_not_condII4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    (X₁ X₂ : AddSubgroup Z2Cube) :
    ¬CondII4 (example8Measure ε hε0 hε1) X₁ X₂ := by
  rw [condII4_iff]
  exact fun ⟨_, _, h3⟩ ↦ example8_not_inU_carrier_or_compl hε0 hε1 K₁_mem_A2 (h3 K₁ K₁_mem_A2)

/-- `example8Measure` fails `SatisfiesMainConditions`. -/
theorem example8_not_satisfiesMainConditions {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    ¬SatisfiesMainConditions (example8Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  rintro ⟨X₁, hX₁, X₂, hX₂, _, ⟨hle, _⟩ | ⟨_, hII1 | hII2 | hII3 | hII4⟩⟩
  · linarith [example8_maxMass_gt hε0 hε1]
  · exact example8_not_condII1 hε0 hε1 hII1
  · exact example8_not_condII2 hε0 hε1 hX₁ hII2
  · exact example8_not_condII3 hε0 hε1 X₁ hX₂ hII3
  · exact example8_not_condII4 hε0 hε1 X₁ X₂ hII4

/-- Non-shift equivalent weight tuple on $\mathbb{Z}_2^3$ obtained by negating the Fourier
coefficient at $x_1$ for `example8Weights`. -/
noncomputable def example8CounterWeights (ε : ℝ) : Fin 8 → ℝ
  | 0 => (3 + 10 * ε) / 14
  | 2 | 3 | 6 => (1 - 6 * ε) / 14
  | 1 | 4 | 5 | 7 => (1 + ε) / 7

/-- Nonnegativity of `example8CounterWeights` for $0 < \varepsilon \le 1/20$. -/
lemma example8CounterWeights_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) (i : Fin 8) :
    0 ≤ example8CounterWeights ε i := by
  fin_cases i <;> simp only [example8CounterWeights] <;> linarith

/-- Unit total mass of `example8CounterWeights`. -/
lemma example8CounterWeights_sum (ε : ℝ) : ∑ i : Fin 8, example8CounterWeights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example8CounterWeights]; ring

/-- Non-shift probability measure on $\mathbb{Z}_2^3$ equivalent to `example8Measure`. -/
noncomputable def example8CounterMeasure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    Measure Z2Cube :=
  cubeMeasure (example8CounterWeights ε) (example8CounterWeights_nonneg hε0 hε1)
    (example8CounterWeights_sum ε)

instance instIsProbabilityMeasureExample8CounterMeasure {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 20) :
    IsProbabilityMeasure (example8CounterMeasure ε hε0 hε1) := by
  rw [example8CounterMeasure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- `example8CounterMeasure` has the same characteristic-function modulus as `example8Measure`. -/
theorem example8_areEquivalent_counterMeasure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    AreEquivalent (example8Measure ε hε0 hε1) (example8CounterMeasure ε hε0 hε1) := by
  rw [areEquivalent_z2Pow_iff]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := walshCharFun_z2Cube_eval (example8Measure ε hε0 hε1)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ :=
    walshCharFun_z2Cube_eval (example8CounterMeasure ε hε0 hε1)
  simp only [example8Measure, example8CounterMeasure, cubeMeasure_mass,
    example8Weights, example8CounterWeights] at h0 h1 h2 h3 h4 h5 h6 h7 c0 c1 c2 c3 c4 c5 c6 c7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 c0 c1 c2 c3 c4 c5 c6 c7
  have habs : ∀ a b : ℝ, a = -b → |a| = |b| := fun a b h ↦ by rw [h, abs_neg]
  intro y
  dsimp only [example8Measure, example8CounterMeasure]
  rcases z2Cube_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c0, h0]; congr 1; ring
  · exact habs _ _ (by linarith)
  all_goals first
    | (rw [c2, h2]; congr 1; ring) | (rw [c3, h3]; congr 1; ring) | (rw [c4, h4]; congr 1; ring)
    | (rw [c5, h5]; congr 1; ring) | (rw [c6, h6]; congr 1; ring) | (rw [c7, h7]; congr 1; ring)

/-- `example8Measure` does not belong to $TEC(\mathbb{Z}_2^3)$. -/
theorem example8_not_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    ¬HasTrivialEquivalenceClass (example8Measure ε hε0 hε1) := by
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  intro ⟨_, htriv⟩
  have heq : ∀ y : Z2Cube, |walshCharFun (example8CounterMeasure ε hε0 hε1) y| =
      |walshCharFun (example8Measure ε hε0 hε1) y| :=
    (areEquivalent_z2Pow_iff _ _).mp (example8_areEquivalent_counterMeasure hε0 hε1)
  obtain ⟨x, hx⟩ := htriv (example8CounterMeasure ε hε0 hε1) inferInstance heq
  have hmass := congr_arg (fun ν : Measure Z2Cube ↦ ν.real {x}) hx
  rw [example8CounterMeasure, cubeMeasure_real_singleton,
    shiftMeasure_z2Pow_real_singleton, z2Pow_add_self, show (0 : Z2Cube) = x₀ by decide,
    example8Measure, cubeMeasure_real_singleton, cubeIndex_x₀] at hmass
  generalize cubeIndex x = i at hmass
  fin_cases i <;>
    simp only [example8CounterWeights, example8Weights, Fin.isValue] at hmass <;>
    norm_num at hmass <;> linarith

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the second counterexample family with
$0 \le \varepsilon \le 1/4$. -/
noncomputable def example9Weights (ε : ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then 1 / 4 - ε else (3 / 4 + ε) / 7

/-- Nonnegativity of `example9Weights` for $0 \le \varepsilon \le 1/4$. -/
lemma example9Weights_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (i : Fin 8) :
    0 ≤ example9Weights ε i := by
  by_cases hi : i = 0 <;> simp [example9Weights, hi] <;> linarith

/-- Unit total mass of `example9Weights`. -/
lemma example9Weights_sum (ε : ℝ) : ∑ i : Fin 8, example9Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example9Weights]; norm_num; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example9Weights ε`. -/
noncomputable def example9Measure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) : Measure Z2Cube :=
  cubeMeasure (example9Weights ε) (example9Weights_nonneg hε0 hε1) (example9Weights_sum ε)

instance instIsProbabilityMeasureExample9Measure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    IsProbabilityMeasure (example9Measure ε hε0 hε1) := by
  rw [example9Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Maximum point mass bound $a_{\max} \le 1/4$ for `example9Measure`. -/
theorem example9_maxMass_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    maxMass (example9Measure ε hε0 hε1) ≤ 1 / 4 := by
  refine maxMass_le_of_forall fun i ↦ ?_
  rw [example9Measure, cubeMeasure_mass]
  by_cases hi : i = 0 <;> simp [example9Weights, hi] <;> linarith

private lemma pair_proj_example9 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {H : AddSubgroup Z2Cube} {g : Z2Cube} (hg : g ≠ x₀) (hH : subgroupCarrier H = {x₀, g}) :
    (example9Measure ε hε0 hε1).real ((fun x ↦ (0 : Z2Cube) + x) '' (H : Set Z2Cube)) =
      (1 / 4 - ε) + (3 / 4 + ε) / 7 := by
  rw [coe_subgroupCarrier H, hH, example9Measure, cubeMeasure_real_image_finset]
  have himg : ({x₀, g} : Finset Z2Cube).image (fun x ↦ (0 : Z2Cube) + x) = {x₀, g} := by
    ext z; simp [eq_comm]
  have hi : cubeIndex g ≠ 0 := fun h ↦ hg (by rw [← cubeElem_cubeIndex g, h, cubeElem_def 0])
  rw [himg, sum_finset_two _ hg.symm, cubeIndex_x₀]
  simp [example9Weights, hi]

/-- Failure of `CondI1` for `example9Measure` whenever
$\varepsilon \in [0, 1/8) \cup (1/8, 1/4]$. -/
theorem example9_not_condI1 {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (1 / 8) (1 / 4))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {X₁ X₂ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) (_hX₂ : X₂ ∈ A2) (_hdisj : Disjoint X₁ X₂) :
    ¬CondI1 (example9Measure ε hε0 hε1) X₁ X₂ := by
  rw [condI1_iff]
  have hne18 : ε ≠ 1 / 8 := by rcases hε with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  intro hI1
  have h0 := hI1 0 X₂.zero_mem
  have hcard : (subgroupCarrier X₁).card = 2 := (mem_A1_iff_card X₁).mp hX₁
  have hx0 : x₀ ∈ subgroupCarrier X₁ := by
    rw [mem_subgroupCarrier_iff, show x₀ = (0 : Z2Cube) by decide]
    exact X₁.zero_mem
  obtain ⟨g, hg, hg0⟩ := Finset.exists_mem_ne (by omega : 1 < (subgroupCarrier X₁).card) x₀
  have hsub : ({x₀, g} : Finset Z2Cube) ⊆ subgroupCarrier X₁ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : subgroupCarrier X₁ = {x₀, g} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hg0.symm, hcard])).symm
  rw [pair_proj_example9 hε0 hε1 hg0 heq] at h0
  apply hne18
  linarith

/-- `example9Measure` fails `SatisfiesMainConditions` for
$\varepsilon \in [0, 1/8) \cup (1/8, 1/4]$. -/
theorem example9_not_satisfiesMainConditions
    {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (1 / 8) (1 / 4))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    ¬SatisfiesMainConditions (example9Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  rintro ⟨X₁, hX₁, X₂, hX₂, hdisj, ⟨_, hI1, _⟩ | ⟨hgt, _⟩⟩
  · exact example9_not_condI1 hε hε0 hε1 hX₁ hX₂ hdisj hI1
  · linarith [example9_maxMass_le hε0 hε1]

/-- Complementary weight tuple $b_i = 1/4 - a_i$ on $\mathbb{Z}_2^3$ for `example9Weights`. -/
noncomputable def example9CounterWeights (ε : ℝ) (i : Fin 8) : ℝ :=
  1 / 4 - example9Weights ε i

/-- Nonnegativity of `example9CounterWeights` for $0 \le \varepsilon \le 1/4$. -/
lemma example9CounterWeights_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (i : Fin 8) :
    0 ≤ example9CounterWeights ε i := by
  by_cases hi : i = 0 <;> simp [example9CounterWeights, example9Weights, hi] <;> linarith

/-- Unit total mass of `example9CounterWeights`. -/
lemma example9CounterWeights_sum (ε : ℝ) : ∑ i : Fin 8, example9CounterWeights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example9CounterWeights, example9Weights]; norm_num; ring

/-- Non-shift probability measure on $\mathbb{Z}_2^3$ with weights $b_i = 1/4 - a_i$ equivalent
to `example9Measure`. -/
noncomputable def example9CounterMeasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Measure Z2Cube :=
  cubeMeasure (example9CounterWeights ε) (example9CounterWeights_nonneg hε0 hε1)
    (example9CounterWeights_sum ε)

instance instIsProbabilityMeasureExample9CounterMeasure {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 4) :
    IsProbabilityMeasure (example9CounterMeasure ε hε0 hε1) := by
  rw [example9CounterMeasure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- `example9CounterMeasure` has the same characteristic-function modulus as `example9Measure`. -/
theorem example9_areEquivalent_counterMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    AreEquivalent (example9Measure ε hε0 hε1) (example9CounterMeasure ε hε0 hε1) := by
  rw [areEquivalent_z2Pow_iff]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := walshCharFun_z2Cube_eval (example9Measure ε hε0 hε1)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ :=
    walshCharFun_z2Cube_eval (example9CounterMeasure ε hε0 hε1)
  simp only [example9Measure, example9CounterMeasure, cubeMeasure_mass,
    example9CounterWeights, example9Weights] at h0 h1 h2 h3 h4 h5 h6 h7 c0 c1 c2 c3 c4 c5 c6 c7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 c0 c1 c2 c3 c4 c5 c6 c7
  have habs : ∀ a b : ℝ, a = -b → |a| = |b| := fun a b h ↦ by rw [h, abs_neg]
  intro y
  dsimp only [example9Measure, example9CounterMeasure]
  rcases z2Cube_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c0, h0]; congr 1; ring
  all_goals exact habs _ _ (by linarith)

/-- `example9Measure` does not belong to $TEC(\mathbb{Z}_2^3)$ for
$\varepsilon \in [0, 1/8) \cup (1/8, 1/4]$. -/
theorem example9_not_hasTrivialEquivalenceClass
    {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (1 / 8) (1 / 4))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    ¬HasTrivialEquivalenceClass (example9Measure ε hε0 hε1) := by
  have hne18 : ε ≠ 1 / 8 := by rcases hε with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  intro ⟨_, htriv⟩
  have heq : ∀ y : Z2Cube, |walshCharFun (example9CounterMeasure ε hε0 hε1) y| =
      |walshCharFun (example9Measure ε hε0 hε1) y| :=
    (areEquivalent_z2Pow_iff _ _).mp (example9_areEquivalent_counterMeasure hε0 hε1)
  obtain ⟨x, hx⟩ := htriv (example9CounterMeasure ε hε0 hε1) inferInstance heq
  have hmass := congr_arg (fun ν : Measure Z2Cube ↦ ν.real {x}) hx
  rw [example9CounterMeasure, cubeMeasure_real_singleton,
    shiftMeasure_z2Pow_real_singleton, z2Pow_add_self, show (0 : Z2Cube) = x₀ by decide,
    example9Measure, cubeMeasure_real_singleton, cubeIndex_x₀] at hmass
  by_cases hi : cubeIndex x = 0 <;>
    simp only [example9CounterWeights, example9Weights, hi, ↓reduceIte] at hmass <;>
    apply hne18 <;> linarith

/-- At $\varepsilon = 1/8$, `example9Measure` assigns uniform point mass $1/8$ to every element
of $\mathbb{Z}_2^3$. -/
theorem example9_haar_real_singleton (x : Z2Cube) :
    (example9Measure (1 / 8) (by norm_num) (by norm_num)).real {x} = 1 / 8 := by
  rw [example9Measure, cubeMeasure_real_singleton]
  by_cases hx : cubeIndex x = 0 <;> simp [example9Weights, hx] <;> norm_num

/-- At $\varepsilon = 1/8$, `example9Measure` equals the normalized Haar measure on
$\mathbb{Z}_2^3$. -/
theorem example9Measure_eq_haar :
    example9Measure (1 / 8) (by norm_num) (by norm_num) = haarZ2Pow 3 := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 : (example9Measure (1 / 8) (by norm_num) (by norm_num)).real {x} = 1 / 8 :=
    example9_haar_real_singleton x
  have h2 : (haarZ2Pow 3).real {x} = 1 / 8 := by
    rw [haarZ2Pow_real_singleton 3 x]; norm_num
  rw [Measure.real_def] at h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h1.trans h2.symm)

/-- At $\varepsilon = 1/8$, `example9Measure` satisfies `SatisfiesMainConditions`. -/
theorem example9_haar_satisfiesMainConditions :
    SatisfiesMainConditions (example9Measure (1 / 8) (by norm_num) (by norm_num)) := by
  have hmax : maxMass (example9Measure (1 / 8) (by norm_num) (by norm_num)) ≤ 1 / 4 := by
    refine maxMass_le_of_forall fun i ↦ ?_
    rw [example9Measure, cubeMeasure_mass]
    by_cases hi : i = 0 <;> simp [example9Weights, hi]; norm_num
  have hI1 : CondI1 (example9Measure (1 / 8) (by norm_num) (by norm_num)) H₁ K₁ := by
    rw [condI1_iff]
    intro y _
    rw [coe_subgroupCarrier H₁, subgroupCarrier_H₁, ← Finset.coe_image,
      ← sum_measureReal_singleton]
    have hcard : (({x₀, x₁} : Finset Z2Cube).image (fun x ↦ y + x)).card = 2 := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h]
      decide
    simp_rw [example9_haar_real_singleton, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hProj : CondProjX1Haar (example9Measure (1 / 8) (by norm_num) (by norm_num)) H₁ K₁ :=
    condProjX1Haar_cubeMeasure_H1_K1 _ _ _
      (by simp only [example9Weights]; norm_num) (by simp only [example9Weights]; norm_num)
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inl ⟨hmax, hI1, Or.inl hProj⟩⟩

/-- At $\varepsilon = 1/8$, `example9Measure` is the uniform Haar measure on $\mathbb{Z}_2^3$
and belongs to $TEC(\mathbb{Z}_2^3)$. -/
theorem example9_haar_hasTrivialEquivalenceClass :
    HasTrivialEquivalenceClass (example9Measure (1 / 8) (by norm_num) (by norm_num)) := by
  let μ₀ := example9Measure (1 / 8) (by norm_num) (by norm_num)
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  refine ⟨inferInstance, fun ν hν heq ↦ ⟨0, ?_⟩⟩
  have hshift0 : shiftMeasure μ₀ 0 = μ₀ := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [shiftMeasure_z2Pow_singleton, add_zero]
  rw [hshift0]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := walshCharFun_z2Cube_eval μ₀
  simp only [μ₀, example9Measure, cubeMeasure_mass,
    example9Weights] at m0 m1 m2 m3 m4 m5 m6 m7
  norm_num at m0 m1 m2 m3 m4 m5 m6 m7
  dsimp only [μ₀, example9Measure] at heq ⊢
  have hν0 : walshCharFun ν 0 = 1 := by
    rw [walshCharFun_def]
    simp_rw [z2Sign_zero_right, mul_one, sum_measureReal_singleton]
    rw [Finset.coe_univ]
    exact probReal_univ
  have h0_eq : (0 : Z2Cube) = x₀ := by decide
  refine measure_eq_of_walshCharFun_eq fun y ↦ ?_
  rcases z2Cube_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [m0, ← h0_eq, hν0]
  · have h := heq x₁; rw [m1, abs_zero] at h; rw [m1, abs_eq_zero.mp h]
  · have h := heq x₂; rw [m2, abs_zero] at h; rw [m2, abs_eq_zero.mp h]
  · have h := heq x₃; rw [m3, abs_zero] at h; rw [m3, abs_eq_zero.mp h]
  · have h := heq x₄; rw [m4, abs_zero] at h; rw [m4, abs_eq_zero.mp h]
  · have h := heq x₅; rw [m5, abs_zero] at h; rw [m5, abs_eq_zero.mp h]
  · have h := heq x₆; rw [m6, abs_zero] at h; rw [m6, abs_eq_zero.mp h]
  · have h := heq x₇; rw [m7, abs_zero] at h; rw [m7, abs_eq_zero.mp h]

end Counterexamples8And9

end Papers.arxiv_2212_05325
