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
import Papers.arxiv_2212_05325.MainTheoremNorm
import Papers.arxiv_2212_05325.SymmetryInvariance

/-!
# Concrete Measure Families on $\mathbb{Z}_2^3$ (Examples 1–4)

This module formalizes Examples 1–4 from Section 3 of `arXiv:2212.05325`, illustrating
conditions `CondI1`, `CondProjX1Haar`, `CondI2b`, `CondI2c`, and `CondII1` ($a_{\max} > 5/6$),
and verifying membership in $TEC(\mathbb{Z}_2^3)$ via `theorem4`, `theorem4_general`, and
`corollary1`.

## Main declarations

* `example1Measure`..`example3Measure` and `instIsProbabilityMeasureExample1Measure`..
  `instIsProbabilityMeasureExample3Measure`: parametric probability measure families on
  $\mathbb{Z}_2^3$.
* `example1Measure_zero_eq_haar`: equality of `example1Measure` at $\varepsilon = 0$ with
  normalized Haar measure `haarZ2Pow 3`.
* `example1_satisfiesMainConditions`..`example3_satisfiesMainConditions` and
  `example1_hasTrivialEquivalenceClass`..`example3_hasTrivialEquivalenceClass`: verification of
  branch I of `SatisfiesMainConditions` and membership in $TEC(\mathbb{Z}_2^3)$.
* `example4_condII1`, `example4_satisfiesMainConditions`, `example4_hasTrivialEquivalenceClass`:
  verification of `CondII1`, `SatisfiesMainConditions`, and $TEC(\mathbb{Z}_2^3)$ whenever
  $a_{\max} > 5/6$.

## Source correspondence

* `main.tex`, Section 3 (Examples 1–4, lines 537–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section Examples1To4

private lemma coe_subgroupCarrier (K : AddSubgroup Z2Cube) :
    (K : Set Z2Cube) = (subgroupCarrier K : Set Z2Cube) := by
  ext x
  rw [Finset.mem_coe, mem_subgroupCarrier_iff, SetLike.mem_coe]

private lemma condI1_cubeMeasure_H1_K1 (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) (h01 : a 0 + a 1 = 1 / 4) (h24 : a 2 + a 4 = 1 / 4)
    (h35 : a 3 + a 5 = 1 / 4) (h67 : a 6 + a 7 = 1 / 4) :
    CondI1 (cubeMeasure a ha_nonneg ha_sum) H₁ K₁ := by
  rw [condI1_iff]
  intro y hy
  rw [mem_K₁_iff] at hy
  rw [coe_subgroupCarrier H₁, subgroupCarrier_H₁, cubeMeasure_real_image_finset]
  rcases hy with rfl | rfl | rfl | rfl
  · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₁} := by decide
    rw [himg, sum_finset_two _ (by decide), cubeIndex_x₀, cubeIndex_x₁, h01]
  · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₂ + x) = {x₂, x₄} := by decide
    rw [himg, sum_finset_two _ (by decide), cubeIndex_x₂, cubeIndex_x₄, h24]
  · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₃ + x) = {x₃, x₅} := by decide
    rw [himg, sum_finset_two _ (by decide), cubeIndex_x₃, cubeIndex_x₅, h35]
  · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₆ + x) = {x₆, x₇} := by decide
    rw [himg, sum_finset_two _ (by decide), cubeIndex_x₆, cubeIndex_x₇, h67]

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the first parametric family with
$0 \le \varepsilon \le 1/32$. -/
noncomputable def example1Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 => 1 / 8 + 4 * ε
  | 1 => 1 / 8 - 4 * ε
  | 2 => 1 / 8 - 3 * ε
  | 3 => 1 / 8 - 2 * ε
  | 4 => 1 / 8 + 3 * ε
  | 5 => 1 / 8 + 2 * ε
  | 6 => 1 / 8 + ε
  | 7 => 1 / 8 - ε

/-- Nonnegativity of `example1Weights` for $0 \le \varepsilon \le 1/32$. -/
lemma example1Weights_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) (i : Fin 8) :
    0 ≤ example1Weights ε i := by
  fin_cases i <;> simp only [example1Weights] <;> linarith

/-- Unit total mass of `example1Weights`. -/
lemma example1Weights_sum (ε : ℝ) : ∑ i : Fin 8, example1Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example1Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example1Weights ε`. -/
noncomputable def example1Measure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) : Measure Z2Cube :=
  cubeMeasure (example1Weights ε) (example1Weights_nonneg hε0 hε1) (example1Weights_sum ε)

instance instIsProbabilityMeasureExample1Measure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    IsProbabilityMeasure (example1Measure ε hε0 hε1) := by
  rw [example1Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- At $\varepsilon = 0$, `example1Measure` is the normalized Haar measure on $\mathbb{Z}_2^3$. -/
theorem example1Measure_zero_eq_haar :
    example1Measure 0 (le_refl 0) (by norm_num) = haarZ2Pow 3 := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 : (example1Measure 0 (le_refl 0) (by norm_num)).real {x} = 1 / 8 := by
    rw [example1Measure, cubeMeasure_real_singleton]
    generalize cubeIndex x = i
    fin_cases i <;> simp [example1Weights]
  have h2 : (haarZ2Pow 3).real {x} = 1 / 8 := by
    rw [haarZ2Pow_real_singleton 3 x]; norm_num
  rw [Measure.real_def] at h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h1.trans h2.symm)

/-- Maximum point mass bound $a_{\max} \le 1/4$ for `example1Measure`. -/
theorem example1_maxMass_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    maxMass (example1Measure ε hε0 hε1) ≤ 1 / 4 := by
  refine maxMass_le_of_forall fun i ↦ ?_
  rw [example1Measure, cubeMeasure_mass]
  fin_cases i <;> simp only [example1Weights] <;> linarith

/-- Verification of `CondI1` for `example1Measure` with $X_1 = \{x_0, x_1\}$ and
$X_2 = \{x_0, x_2, x_3, x_6\}$. -/
theorem example1_condI1 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    CondI1 (example1Measure ε hε0 hε1) H₁ K₁ :=
  condI1_cubeMeasure_H1_K1 _ _ _
    (by simp only [example1Weights]; ring) (by simp only [example1Weights]; ring)
    (by simp only [example1Weights]; ring) (by simp only [example1Weights]; ring)

/-- Verification of `CondProjX1Haar` for `example1Measure` with $X_1 = \{x_0, x_1\}$ and
$X_2 = \{x_0, x_2, x_3, x_6\}$. -/
theorem example1_condProjX1Haar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    CondProjX1Haar (example1Measure ε hε0 hε1) H₁ K₁ := by
  rw [condProjX1Haar_iff]
  intro g hg
  rw [mem_H₁_iff] at hg
  rw [example1Measure, coe_subgroupCarrier K₁, subgroupCarrier_K₁, cubeMeasure_real_image_finset]
  rcases hg with rfl | rfl
  · have himg : ({x₀, x₂, x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₀ + x) =
        {x₀, x₂, x₃, x₆} := by decide
    rw [himg, sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, example1Weights]; ring
  · have himg : ({x₀, x₂, x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₁ + x) =
        {x₁, x₄, x₅, x₇} := by decide
    rw [himg, sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [cubeIndex_x₁, cubeIndex_x₄, cubeIndex_x₅, cubeIndex_x₇, example1Weights]; ring

/-- `example1Measure` satisfies `SatisfiesMainConditions`. -/
theorem example1_satisfiesMainConditions {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    SatisfiesMainConditions (example1Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inl ⟨example1_maxMass_le hε0 hε1, example1_condI1 hε0 hε1,
      Or.inl (example1_condProjX1Haar hε0 hε1)⟩⟩

/-- `example1Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $0 \le \varepsilon \le 1/32$. -/
theorem example1_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 32) :
    HasTrivialEquivalenceClass (example1Measure ε hε0 hε1) := by
  have hmax : maxMass (example1Measure ε hε0 hε1) = mass (example1Measure ε hε0 hε1) 0 := by
    rw [maxMass_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun k : Fin 8 ↦ mass (example1Measure ε hε0 hε1) k) (Finset.mem_univ 0))
    rw [example1Measure, cubeMeasure_mass, cubeMeasure_mass]
    fin_cases i <;> simp only [example1Weights] <;> linarith
  exact (theorem4 _ hmax).mpr (example1_satisfiesMainConditions hε0 hε1)

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the second parametric family with
$0 < \varepsilon < 1/8$. -/
noncomputable def example2Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 | 3 => 1 / 4 - ε
  | 1 | 5 => ε
  | 2 | 6 => 2 * ε
  | 4 | 7 => 1 / 4 - 2 * ε

/-- Nonnegativity of `example2Weights` for $0 < \varepsilon < 1/8$. -/
lemma example2Weights_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (i : Fin 8) :
    0 ≤ example2Weights ε i := by
  fin_cases i <;> simp only [example2Weights] <;> linarith

/-- Unit total mass of `example2Weights`. -/
lemma example2Weights_sum (ε : ℝ) : ∑ i : Fin 8, example2Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example2Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example2Weights ε`. -/
noncomputable def example2Measure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 8) : Measure Z2Cube :=
  cubeMeasure (example2Weights ε) (example2Weights_nonneg hε0 hε1) (example2Weights_sum ε)

instance instIsProbabilityMeasureExample2Measure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    IsProbabilityMeasure (example2Measure ε hε0 hε1) := by
  rw [example2Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Maximum point mass bound $a_{\max} \le 1/4$ for `example2Measure`. -/
theorem example2_maxMass_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    maxMass (example2Measure ε hε0 hε1) ≤ 1 / 4 := by
  refine maxMass_le_of_forall fun i ↦ ?_
  rw [example2Measure, cubeMeasure_mass]
  fin_cases i <;> simp only [example2Weights] <;> linarith

/-- Failure of `CondProjX1Haar` for `example2Measure`. -/
theorem example2_not_condProjX1Haar {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    ¬CondProjX1Haar (example2Measure ε hε0 hε1) H₁ K₁ := by
  rw [condProjX1Haar_iff]
  intro h
  have hx0 := h x₀ ((mem_H₁_iff x₀).mpr (Or.inl rfl))
  rw [example2Measure, coe_subgroupCarrier K₁, subgroupCarrier_K₁,
    cubeMeasure_real_image_finset] at hx0
  have himg : ({x₀, x₂, x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₀ + x) =
      {x₀, x₂, x₃, x₆} := by decide
  rw [himg, sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)] at hx0
  simp only [cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, example2Weights] at hx0
  linarith

/-- Verification of `CondI1` for `example2Measure`. -/
theorem example2_condI1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    CondI1 (example2Measure ε hε0 hε1) H₁ K₁ :=
  condI1_cubeMeasure_H1_K1 _ _ _
    (by simp only [example2Weights]; ring) (by simp only [example2Weights]; ring)
    (by simp only [example2Weights]; ring) (by simp only [example2Weights]; ring)

/-- Verification of `CondI2b` for `example2Measure`. -/
theorem example2_condI2b {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    CondI2b (example2Measure ε hε0 hε1) K₁ := by
  rw [condI2b_iff]
  refine ⟨{x₀, x₂}, ?_, by decide, ?_⟩
  · intro x hx; rw [mem_K₁_iff]; revert x hx; decide
  · have hdiff : subgroupCarrier K₁ \ {x₀, x₂} = {x₃, x₆} := by
      rw [subgroupCarrier_K₁]; decide
    rw [← Finset.coe_sdiff, hdiff, example2Measure, cubeMeasure_real_finset,
      cubeMeasure_real_finset, sum_finset_two _ (by decide), sum_finset_two _ (by decide)]
    simp only [cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, example2Weights]

/-- `example2Measure` satisfies `SatisfiesMainConditions`. -/
theorem example2_satisfiesMainConditions {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    SatisfiesMainConditions (example2Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inl ⟨example2_maxMass_le hε0 hε1, example2_condI1 hε0 hε1,
      Or.inr (Or.inl (example2_condI2b hε0 hε1))⟩⟩

/-- `example2Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $0 < \varepsilon < 1/8$. -/
theorem example2_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    HasTrivialEquivalenceClass (example2Measure ε hε0 hε1) := by
  by_cases hε : ε ≤ 1 / 12
  · have hmax : maxMass (example2Measure ε hε0 hε1) = mass (example2Measure ε hε0 hε1) 0 := by
      rw [maxMass_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (Finset.le_sup' (fun k : Fin 8 ↦ mass (example2Measure ε hε0 hε1) k) (Finset.mem_univ 0))
      rw [example2Measure, cubeMeasure_mass, cubeMeasure_mass]
      fin_cases i <;> simp only [example2Weights] <;> linarith
    exact (theorem4 _ hmax).mpr (example2_satisfiesMainConditions hε0 hε1)
  · have hε_gt : 1 / 12 < ε := lt_of_not_ge hε
    let μ' := shiftMeasure (example2Measure ε hε0 hε1) x₂
    have hpt : ∀ z : Z2Cube, μ'.real {z} = example2Weights ε (cubeIndex (z + x₂)) := fun z ↦ by
      dsimp only [μ']
      rw [shiftMeasure_z2Pow_real_singleton, example2Measure, cubeMeasure_real_singleton]
    have hm : mass μ' 0 = 2 * ε ∧ mass μ' 1 = 1 / 4 - 2 * ε ∧ mass μ' 2 = 1 / 4 - ε ∧
        mass μ' 3 = 2 * ε ∧ mass μ' 4 = ε ∧ mass μ' 5 = 1 / 4 - 2 * ε ∧
        mass μ' 6 = 1 / 4 - ε ∧ mass μ' 7 = ε := by
      simp only [mass_def, cubeElem_def, hpt]
      have hx02 : x₀ + x₂ = x₂ := by decide
      have hx12 : x₁ + x₂ = x₄ := by decide
      have hx22 : x₂ + x₂ = x₀ := by decide
      have hx32 : x₃ + x₂ = x₆ := by decide
      have hx42 : x₄ + x₂ = x₁ := by decide
      have hx52 : x₅ + x₂ = x₇ := by decide
      have hx62 : x₆ + x₂ = x₃ := by decide
      have hx72 : x₇ + x₂ = x₅ := by decide
      rw [hx02, hx12, hx22, hx32, hx42, hx52, hx62, hx72]
      simp only [cubeIndex_x₀, cubeIndex_x₁, cubeIndex_x₂, cubeIndex_x₃,
        cubeIndex_x₄, cubeIndex_x₅, cubeIndex_x₆, cubeIndex_x₇, example2Weights]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := hm
    have hmax' : maxMass μ' = mass μ' 0 := by
      rw [maxMass_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (Finset.le_sup' (fun k : Fin 8 ↦ mass μ' k) (Finset.mem_univ 0))
      fin_cases i
      · rfl
      · change mass μ' 1 ≤ mass μ' 0; rw [m0, m1]; linarith
      · change mass μ' 2 ≤ mass μ' 0; rw [m0, m2]; linarith
      · change mass μ' 3 ≤ mass μ' 0; rw [m0, m3]
      · change mass μ' 4 ≤ mass μ' 0; rw [m0, m4]; linarith
      · change mass μ' 5 ≤ mass μ' 0; rw [m0, m5]; linarith
      · change mass μ' 6 ≤ mass μ' 0; rw [m0, m6]; linarith
      · change mass μ' 7 ≤ mass μ' 0; rw [m0, m7]; linarith
    have hle' : maxMass μ' ≤ 1 / 4 := by rw [hmax', m0]; linarith
    have hI1' : CondI1 μ' H₁ K₁ := by
      rw [condI1_iff]
      intro y hy
      rw [mem_K₁_iff] at hy
      rw [coe_subgroupCarrier H₁, subgroupCarrier_H₁, ← Finset.coe_image,
        ← sum_measureReal_singleton]
      simp only [mass_def, cubeElem_def] at m0 m1 m2 m3 m4 m5 m6 m7
      rcases hy with rfl | rfl | rfl | rfl
      · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₁} := by decide
        rw [himg, sum_finset_two _ (by decide), m0, m1]; ring
      · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₂ + x) = {x₂, x₄} := by decide
        rw [himg, sum_finset_two _ (by decide), m2, m4]; ring
      · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₃ + x) = {x₃, x₅} := by decide
        rw [himg, sum_finset_two _ (by decide), m3, m5]; ring
      · have himg : ({x₀, x₁} : Finset Z2Cube).image (fun x ↦ x₆ + x) = {x₆, x₇} := by decide
        rw [himg, sum_finset_two _ (by decide), m6, m7]; ring
    have hI2b' : CondI2b μ' K₁ := by
      rw [condI2b_iff]
      refine ⟨{x₀, x₂}, fun x hx ↦ by rw [mem_K₁_iff]; revert x hx; decide, by decide, ?_⟩
      have hdiff : subgroupCarrier K₁ \ {x₀, x₂} = {x₃, x₆} := by
        rw [subgroupCarrier_K₁]; decide
      rw [← Finset.coe_sdiff, hdiff, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
        sum_finset_two _ (by decide), sum_finset_two _ (by decide)]
      simp only [mass_def, cubeElem_def] at m0 m2 m3 m6
      rw [m0, m2, m3, m6]
    have hS' : SatisfiesMainConditions μ' := by
      rw [satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
        Or.inl ⟨hle', hI1', Or.inr (Or.inl hI2b')⟩⟩
    exact (hasTrivialEquivalenceClass_shiftMeasure (example2Measure ε hε0 hε1) x₂).mp
      ((theorem4 μ' hmax').mpr hS')

/-- Point-mass weights on $\mathbb{Z}_2^3$ for the third parametric family with
$0 < \varepsilon < 1/28$. -/
noncomputable def example3Weights (ε : ℝ) : Fin 8 → ℝ
  | 0 => 1 / 4 - ε
  | 1 => ε
  | 2 | 3 | 6 => 2 * ε
  | 4 | 5 | 7 => 1 / 4 - 2 * ε

/-- Nonnegativity of `example3Weights` for $0 < \varepsilon < 1/28$. -/
lemma example3Weights_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) (i : Fin 8) :
    0 ≤ example3Weights ε i := by
  fin_cases i <;> simp only [example3Weights] <;> linarith

/-- Unit total mass of `example3Weights`. -/
lemma example3Weights_sum (ε : ℝ) : ∑ i : Fin 8, example3Weights ε i = 1 := by
  simp only [Fin.sum_univ_eight, example3Weights]; ring

/-- Probability measure on $\mathbb{Z}_2^3$ with weights `example3Weights ε`. -/
noncomputable def example3Measure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 28) : Measure Z2Cube :=
  cubeMeasure (example3Weights ε) (example3Weights_nonneg hε0 hε1) (example3Weights_sum ε)

instance instIsProbabilityMeasureExample3Measure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    IsProbabilityMeasure (example3Measure ε hε0 hε1) := by
  rw [example3Measure]; exact instIsProbabilityMeasureCubeMeasure _ _ _

/-- Maximum point mass bound $a_{\max} \le 1/4$ for `example3Measure`. -/
theorem example3_maxMass_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    maxMass (example3Measure ε hε0 hε1) ≤ 1 / 4 := by
  refine maxMass_le_of_forall fun i ↦ ?_
  rw [example3Measure, cubeMeasure_mass]
  fin_cases i <;> simp only [example3Weights] <;> linarith

/-- Verification of `CondI1` for `example3Measure`. -/
theorem example3_condI1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    CondI1 (example3Measure ε hε0 hε1) H₁ K₁ :=
  condI1_cubeMeasure_H1_K1 _ _ _
    (by simp only [example3Weights]; ring) (by simp only [example3Weights]; ring)
    (by simp only [example3Weights]; ring) (by simp only [example3Weights]; ring)

/-- Verification of `CondI2c` for `example3Measure` with $K_0 = K_1$ and
$(z_2, z_3, z_4) = (x_5, x_4, x_7)$. -/
theorem example3_condI2c {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    CondI2c (example3Measure ε hε0 hε1) H₁ := by
  rw [condI2c_iff]
  refine ⟨K₁, K₁_mem_A2, disjoint_H1_K1, ?_, ?_⟩
  · apply inU_of_mem (y := x₀) (by rw [subgroupCarrier_K₁]; decide)
    rw [example3Measure, subgroupCarrier_K₁, cubeMeasure_real_singleton, cubeMeasure_real_finset,
      sum_finset_four _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [cubeIndex_x₀, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₆, example3Weights]
    linarith
  · intro K hK hdisj hneK1
    have hdisj_x1 : x₁ ∈ K → False := fun h2 ↦
      absurd (AddSubgroup.disjoint_def.mp hdisj ((mem_H₁_iff x₁).mpr (Or.inr rfl)) h2)
        (by decide)
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneK1
    · exact absurd ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl))) hdisj_x1
    · exact absurd ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl))) hdisj_x1
    · exact absurd ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl))) hdisj_x1
    · refine ⟨x₅, by rw [cosetCompl_K₅]; decide, by rw [mem_H₁_iff]; decide,
        by rw [mem_K₁_iff]; decide, ?_⟩
      refine setMaxMass_eq_of_four cosetCompl_K₅ (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [example3Measure, cubeMeasure_real_singleton,
           cubeIndex_x₁, cubeIndex_x₂, cubeIndex_x₅, cubeIndex_x₆, example3Weights]
         linarith)
    · refine ⟨x₄, by rw [cosetCompl_K₆]; decide, by rw [mem_H₁_iff]; decide,
        by rw [mem_K₁_iff]; decide, ?_⟩
      refine setMaxMass_eq_of_four cosetCompl_K₆ (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [example3Measure, cubeMeasure_real_singleton,
           cubeIndex_x₁, cubeIndex_x₃, cubeIndex_x₄, cubeIndex_x₆, example3Weights]
         linarith)
    · refine ⟨x₇, by rw [cosetCompl_K₇]; decide, by rw [mem_H₁_iff]; decide,
        by rw [mem_K₁_iff]; decide, ?_⟩
      refine setMaxMass_eq_of_four cosetCompl_K₇ (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [example3Measure, cubeMeasure_real_singleton,
           cubeIndex_x₁, cubeIndex_x₂, cubeIndex_x₃, cubeIndex_x₇, example3Weights]
         linarith)

/-- `example3Measure` satisfies `SatisfiesMainConditions`. -/
theorem example3_satisfiesMainConditions {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    SatisfiesMainConditions (example3Measure ε hε0 hε1) := by
  rw [satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inl ⟨example3_maxMass_le hε0 hε1, example3_condI1 hε0 hε1,
      Or.inr (Or.inr (example3_condI2c hε0 hε1))⟩⟩

/-- `example3Measure` belongs to $TEC(\mathbb{Z}_2^3)$ for $0 < \varepsilon < 1/28$. -/
theorem example3_hasTrivialEquivalenceClass {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 28) :
    HasTrivialEquivalenceClass (example3Measure ε hε0 hε1) := by
  have hmax : maxMass (example3Measure ε hε0 hε1) = mass (example3Measure ε hε0 hε1) 0 := by
    rw [maxMass_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun k : Fin 8 ↦ mass (example3Measure ε hε0 hε1) k) (Finset.mem_univ 0))
    rw [example3Measure, cubeMeasure_mass, cubeMeasure_mass]
    fin_cases i <;> simp only [example3Weights] <;> linarith
  exact (theorem4 _ hmax).mpr (example3_satisfiesMainConditions hε0 hε1)

/-- Any probability measure on $\mathbb{Z}_2^3$ with $a_{\max} > 5/6$ satisfies `CondII1`. -/
theorem example4_condII1 (μ : Measure Z2Cube) [IsProbabilityMeasure μ] (hmax : 5 / 6 < maxMass μ) :
    CondII1 μ :=
  condII1_of_gt_five_sixths μ hmax

/-- Any probability measure on $\mathbb{Z}_2^3$ with $a_{\max} > 5/6$ satisfies
`SatisfiesMainConditions`. -/
theorem example4_satisfiesMainConditions (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : 5 / 6 < maxMass μ) :
    SatisfiesMainConditions μ :=
  satisfiesMainConditions_of_gt_five_sixths μ hmax

/-- Any probability measure on $\mathbb{Z}_2^3$ with $a_{\max} > 5/6$ belongs to
$TEC(\mathbb{Z}_2^3)$ (`main.tex:627-628`). -/
theorem example4_hasTrivialEquivalenceClass (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : 5 / 6 < maxMass μ) :
    HasTrivialEquivalenceClass μ :=
  corollary1 μ hmax

end Examples1To4

end Papers.arxiv_2212_05325
