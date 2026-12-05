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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2212_05325.FourierFamilies
import Papers.arxiv_2212_05325.FourierSystems
import Papers.arxiv_2212_05325.MainTheoremCases
import Papers.arxiv_2212_05325.MainTheoremNorm
import Papers.arxiv_2212_05325.Subgroups
import Papers.arxiv_2212_05325.SymmetryInvariance
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Main Characterization Theorem and Corollary 1 on $\mathbb{Z}_2^3$

This module completes the proof of Theorem 4 (`theorem4`, `theorem4_general`) and Corollary 1
(`corollary1`) from Section 2 of `arXiv:2212.05325`, establishing the necessity direction for
$a_{\max} > 1/4$ (`case_gt_bwd`), combining it with `theorem4_case_le` and `case_gt_fwd`, removing
the normalization hypothesis $a_{\max} = a_0$ via translation invariance, and proving that any
measure with $a_{\max} > 5/6$ belongs to $TEC(\mathbb{Z}_2^3)$.

## Main declarations

* `theorem4`: full equivalence `HasTrivialEquivalenceClass μ ↔ SatisfiesMainConditions μ` under
  $a_{\max} = a_0$.
* `theorem4_general`: general equivalence for any probability measure on $\mathbb{Z}_2^3$ via
  translation to a translate attaining $a_{\max} = a_0$.
* `corollary1`: sufficiency of $a_{\max} > 5/6$ for membership in $TEC(\mathbb{Z}_2^3)$.

## Source correspondence

* `main.tex`, Section 2 (`Theorem 4` and `Corollary 1`,
  lines 460–532) and Section 5 (lines 984–1002).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section CaseGtQuarterBwd

private lemma x₀_eq_zero : x₀ = 0 := by rw [x₀_def]; decide

private lemma real_x0_eq_mass_zero (μ : Measure Z2Cube) : μ.real {x₀} = mass μ 0 := by
  rw [mass_def, cubeElem_def 0]

private lemma map_addEquiv_gt_props (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    [IsProbabilityMeasure μ] (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4) :
    IsProbabilityMeasure (μ.map e.symm) ∧
      maxMass (μ.map e.symm) = mass (μ.map e.symm) 0 ∧
      maxMass (μ.map e.symm) > 1 / 4 :=
  ⟨isProbabilityMeasure_map_addEquiv e.symm μ,
   by rw [maxMass_map_addEquiv, mass_zero_map_addEquiv, hmax],
   by rwa [maxMass_map_addEquiv]⟩

private lemma not_inW_of_forall_inU (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0)
    (hU : ∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))
    {H K : AddSubgroup Z2Cube} (hH : H ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint H K) :
    ¬InW μ H K := by
  obtain ⟨e, he1, he2⟩ := exists_addEquiv_H1_K1 hH hK hdisj
  let μ' := μ.map e.symm
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_map_addEquiv e.symm μ
  have hmax' : maxMass μ' = mass μ' 0 := by
    rw [maxMass_map_addEquiv, mass_zero_map_addEquiv, hmax]
  have hU' := (forall_inU_map_addEquiv e.symm μ).mpr hU
  intro hW
  have hW' : InW μ' H₁ K₁ := by
    rw [← symm_map_addEquiv_eq e he1, ← symm_map_addEquiv_eq e he2, inW_map_addEquiv]
    exact hW
  obtain ⟨hw1, hw2, hw3⟩ := (inW_pair_four_iff μ' mem_H₁_iff (by decide)
    (by rw [mem_K₁_iff]; decide) subgroupCarrier_K₁).mp hW'
  have hx12 : x₁ + x₂ = x₄ := by decide
  have hx13 : x₁ + x₃ = x₅ := by decide
  have hx16 : x₁ + x₆ = x₇ := by decide
  rw [hx12] at hw1; rw [hx13] at hw2; rw [hx16] at hw3
  rcases hU' K₂ K₂_mem_A2 with hU2 | hUC2
  · rw [inU_subgroup_iff_x0 μ' hmax', real_subgroupCarrier_four μ' subgroupCarrier_K₂
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU2
    have h5 : 0 ≤ μ'.real {x₅} := measureReal_nonneg
    linarith
  · rw [cosetCompl_K₂, inU_four_iff μ' (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hUC2
    dsimp only at hUC2
    have h2 : 0 ≤ μ'.real {x₂} := measureReal_nonneg
    have h4 : 0 ≤ μ'.real {x₄} := measureReal_nonneg
    have h6 : 0 ≤ μ'.real {x₆} := measureReal_nonneg
    have h7 : 0 ≤ μ'.real {x₇} := measureReal_nonneg
    rcases hUC2 with h | h | h | h <;> linarith

private lemma not_half_K1_of_forall_inU (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0)
    (hU : ∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))
    (hK1_half : μ.real (subgroupCarrier K₁ : Set Z2Cube) = 1 / 2)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (hne : K ≠ K₁) :
    μ.real (subgroupCarrier K : Set Z2Cube) ≠ 1 / 2 := by
  intro hK_half
  have htot := real_sum_eight μ
  rw [real_subgroupCarrier_four μ subgroupCarrier_K₁ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)] at hK1_half
  have hnn : ∀ x : Z2Cube, 0 ≤ μ.real {x} := fun _ ↦ measureReal_nonneg
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne rfl
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₂ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₅ K₅_mem_A2 with hU5 | hUC5
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₅
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU5
      linarith [hnn x₃]
    · rw [cosetCompl_K₅, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC5
      dsimp only at hUC5
      rcases hUC5 with h | h | h | h <;> linarith [hnn x₁, hnn x₂, hnn x₅, hnn x₆]
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₃ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₆ K₆_mem_A2 with hU6 | hUC6
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₆
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU6
      linarith [hnn x₂]
    · rw [cosetCompl_K₆, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC6
      dsimp only at hUC6
      rcases hUC6 with h | h | h | h <;> linarith [hnn x₁, hnn x₃, hnn x₄, hnn x₆]
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₄ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₇ K₇_mem_A2 with hU7 | hUC7
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₇
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU7
      linarith [hnn x₆]
    · rw [cosetCompl_K₇, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC7
      dsimp only at hUC7
      rcases hUC7 with h | h | h | h <;> linarith [hnn x₁, hnn x₂, hnn x₃, hnn x₇]
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₅ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₂ K₂_mem_A2 with hU2 | hUC2
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₂
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU2
      linarith [hnn x₃]
    · rw [cosetCompl_K₂, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC2
      dsimp only at hUC2
      rcases hUC2 with h | h | h | h <;> linarith [hnn x₂, hnn x₄, hnn x₆, hnn x₇]
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₃ K₃_mem_A2 with hU3 | hUC3
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₃
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU3
      linarith [hnn x₂]
    · rw [cosetCompl_K₃, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC3
      dsimp only at hUC3
      rcases hUC3 with h | h | h | h <;> linarith [hnn x₃, hnn x₅, hnn x₆, hnn x₇]
  · rw [real_subgroupCarrier_four μ subgroupCarrier_K₇ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at hK_half
    rcases hU K₄ K₄_mem_A2 with hU4 | hUC4
    · rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₄
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU4
      linarith [hnn x₆]
    · rw [cosetCompl_K₄, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC4
      dsimp only at hUC4
      rcases hUC4 with h | h | h | h <;> linarith [hnn x₂, hnn x₃, hnn x₄, hnn x₅]

private lemma condII2_H1_K1_of_inW_gt (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4) (hW : InW μ H₁ K₁) :
    CondII2 μ H₁ := by
  have ha0_gt : 1 / 4 < μ.real {x₀} := by rwa [real_x0_eq_mass_zero, ← hmax]
  have htot := real_sum_eight μ
  obtain ⟨hw1, hw2, hw3⟩ := (inW_pair_four_iff μ mem_H₁_iff (by decide)
    (by rw [mem_K₁_iff]; decide) subgroupCarrier_K₁).mp hW
  have hx12 : x₁ + x₂ = x₄ := by decide
  have hx13 : x₁ + x₃ = x₅ := by decide
  have hx16 : x₁ + x₆ = x₇ := by decide
  rw [hx12] at hw1; rw [hx13] at hw2; rw [hx16] at hw3
  rw [condII2_iff]
  refine ⟨⟨K₁, K₁_mem_A2, fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₁_iff]; decide), hW⟩, fun K hK hnle ↦ ?_⟩
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (inU_of_mem (y := x₁) (by rw [cosetCompl_K₁]; decide)
      (by rw [real_cosetCompl_four μ cosetCompl_K₁ (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]; linarith))
  · exact absurd ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (fun hm ↦ hnle fun z hz ↦ by
        rcases (mem_H₁_iff z).mp hz with rfl | rfl
        · exact (mem_K₂_iff x₀).mpr (Or.inl rfl)
        · exact hm)
  · exact absurd ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (fun hm ↦ hnle fun z hz ↦ by
        rcases (mem_H₁_iff z).mp hz with rfl | rfl
        · exact (mem_K₃_iff x₀).mpr (Or.inl rfl)
        · exact hm)
  · exact absurd ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (fun hm ↦ hnle fun z hz ↦ by
        rcases (mem_H₁_iff z).mp hz with rfl | rfl
        · exact (mem_K₄_iff x₀).mpr (Or.inl rfl)
        · exact hm)
  · exact Or.inl (inU_of_mem (y := x₀) (by rw [subgroupCarrier_K₅]; decide)
      (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₅ (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]; linarith))
  · exact Or.inl (inU_of_mem (y := x₀) (by rw [subgroupCarrier_K₆]; decide)
      (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]; linarith))
  · exact Or.inl (inU_of_mem (y := x₀) (by rw [subgroupCarrier_K₇]; decide)
      (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₇ (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]; linarith))

private lemma satisfiesMainConditions_of_inW_H1_gt (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (hnle : ¬(H₁ ≤ K)) (hW : InW μ H₁ K) :
    SatisfiesMainConditions μ := by
  have hdisj : Disjoint H₁ K := (not_le_iff_disjoint_A1_A2 K H₁_mem_A1).mp hnle
  obtain ⟨e, he1, he2⟩ := exists_addEquiv_fix_H1 hK hdisj
  let μ' := μ.map e.symm
  obtain ⟨_, hmax', hgt'⟩ := map_addEquiv_gt_props e μ hmax hgt
  have hW' : InW μ' H₁ K₁ := by
    rw [← symm_map_addEquiv_eq e he1, ← symm_map_addEquiv_eq e he2, inW_map_addEquiv]
    exact hW
  rw [← satisfiesMainConditions_map_addEquiv e.symm μ, satisfiesMainConditions_iff]
  exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
    Or.inr ⟨hgt', Or.inr (Or.inl (condII2_H1_K1_of_inW_gt μ' hmax' hgt' hW'))⟩⟩

private lemma two_pair_eqs (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {g v p q : Z2Cube} {H K : AddSubgroup Z2Cube}
    (hx0 : x₀ ∈ H) (hg : g ∈ H)
    (hdiff : subgroupCarrier K \ {x₀, v} = {p, q})
    (hv0 : v ≠ x₀) (hpq : p ≠ q)
    (hbal : ∀ y ∈ H,
      μ.real (({x₀, v} : Finset Z2Cube).image (fun x ↦ y + x) : Set Z2Cube) =
        μ.real ((subgroupCarrier K \ {x₀, v}).image (fun x ↦ y + x) : Set Z2Cube)) :
    (μ.real {x₀} + μ.real {v} = μ.real {p} + μ.real {q}) ∧
      (μ.real {g} + μ.real {g + v} = μ.real {g + p} + μ.real {g + q}) := by
  have himg : ∀ (y a b : Z2Cube), a ≠ b →
      μ.real (({a, b} : Finset Z2Cube).image (fun x ↦ y + x) : Set Z2Cube) =
        μ.real {y + a} + μ.real {y + b} := fun y a b hab ↦ by
    rw [← sum_measureReal_singleton, Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he),
      sum_finset_two _ hab]
  have hz0 : ∀ z : Z2Cube, x₀ + z = z := fun z ↦ by rw [x₀_eq_zero, zero_add]
  have hgx0 : g + x₀ = g := by rw [x₀_eq_zero, add_zero]
  have h0 := hbal x₀ hx0
  have h1 := hbal g hg
  rw [hdiff, himg x₀ x₀ v hv0.symm, himg x₀ p q hpq, hz0, hz0, hz0, hz0] at h0
  rw [hdiff, himg g x₀ v hv0.symm, himg g p q hpq, hgx0] at h1
  exact ⟨h0, h1⟩

private lemma extract_two_pair_of_not_inU (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hC : ∀ K ∈ A2, ∀ x_j : Z2Cube,
      (∃ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) < 0) ∨
      ∃ g : Z2Cube, ∀ x : Z2Cube,
        coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g})
    {H K : AddSubgroup Z2Cube} (hH : H ∈ A1) (hK : K ∈ A2) (hdisj : Disjoint H K)
    (hnU : ¬(InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))) :
    ∃ v ∈ subgroupCarrier K, v ≠ x₀ ∧
      ∀ g ∈ H, μ.real (({x₀, v} : Finset Z2Cube).image (fun x ↦ g + x) : Set Z2Cube) =
        μ.real ((subgroupCarrier K \ {x₀, v}).image (fun x ↦ g + x) : Set Z2Cube) := by
  have hCtriv : ∃ g : Z2Cube, ∀ x : Z2Cube,
      coeffC K (fun z ↦ μ.real {z}) (x + 0) = μ.real {x + g} :=
    (hC K hK 0).resolve_left ((familyC_no_solution_iff μ hK 0).not.mpr hnU)
  rcases (familyC_trivial_iff μ hH hK hdisj 0).mp hCtriv with
    ⟨E, hEK, hEcard, hEeq⟩ | ⟨X₁', _, _, hI1, _⟩
  · exact exists_two_subset_x0 μ ((mem_A2_iff_card K).mp hK) E hEK hEcard hEeq
  · exact absurd hI1 (not_condI1_of_gt_quarter μ hmax hgt X₁' K)

private lemma case_gt_bwd_two_not_inU_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hTEC : HasTrivialEquivalenceClass μ)
    (hnU3 : ¬(InU μ (subgroupCarrier K₃) ∨ InU μ (cosetCompl K₃)))
    (hnU2 : ¬(InU μ (subgroupCarrier K₂) ∨ InU μ (cosetCompl K₂))) :
    SatisfiesMainConditions μ := by
  obtain ⟨_, hC, _⟩ := (hasTrivialEquivalenceClass_iff_systems μ).mp hTEC
  have hd3 : Disjoint H₃ K₃ := disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₃_iff]; decide)
  have hd2 : Disjoint H₂ K₂ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₂_iff]; decide)
  obtain ⟨v₃, hv3_mem, hv3_0, hv3_bal⟩ :=
    extract_two_pair_of_not_inU μ hmax hgt hC H₃_mem_A1 K₃_mem_A2 hd3 hnU3
  obtain ⟨v₂, hv2_mem, hv2_0, hv2_bal⟩ :=
    extract_two_pair_of_not_inU μ hmax hgt hC H₂_mem_A1 K₂_mem_A2 hd2 hnU2
  have hv3_cases : v₃ = x₁ ∨ v₃ = x₂ ∨ v₃ = x₄ := by
    rw [subgroupCarrier_K₃] at hv3_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv3_mem
    exact hv3_mem.resolve_left hv3_0
  have hv2_cases : v₂ = x₁ ∨ v₂ = x₃ ∨ v₂ = x₅ := by
    rw [subgroupCarrier_K₂] at hv2_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_mem
    exact hv2_mem.resolve_left hv2_0
  have hx31 : x₃ + x₁ = x₅ := by decide
  have hx32 : x₃ + x₂ = x₆ := by decide
  have hx34 : x₃ + x₄ = x₇ := by decide
  have hx21 : x₂ + x₁ = x₄ := by decide
  have hx23 : x₂ + x₃ = x₆ := by decide
  have hx25 : x₂ + x₅ = x₇ := by decide
  have h3_eqs :
      (μ.real {x₀} + μ.real {x₁} = μ.real {x₂} + μ.real {x₄} ∧
        μ.real {x₃} + μ.real {x₅} = μ.real {x₆} + μ.real {x₇}) ∨
      (μ.real {x₀} + μ.real {x₂} = μ.real {x₁} + μ.real {x₄} ∧
        μ.real {x₃} + μ.real {x₆} = μ.real {x₅} + μ.real {x₇}) ∨
      (μ.real {x₀} + μ.real {x₄} = μ.real {x₁} + μ.real {x₂} ∧
        μ.real {x₃} + μ.real {x₇} = μ.real {x₅} + μ.real {x₆}) := by
    rcases hv3_cases with rfl | rfl | rfl
    · have hp := two_pair_eqs μ (p := x₂) (q := x₄)
        ((mem_H₃_iff x₀).mpr (Or.inl rfl)) ((mem_H₃_iff x₃).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₃]; decide) (by decide) (by decide) hv3_bal
      rw [hx31, hx32, hx34] at hp; exact Or.inl hp
    · have hp := two_pair_eqs μ (p := x₁) (q := x₄)
        ((mem_H₃_iff x₀).mpr (Or.inl rfl)) ((mem_H₃_iff x₃).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₃]; decide) (by decide) (by decide) hv3_bal
      rw [hx32, hx31, hx34] at hp; exact Or.inr (Or.inl hp)
    · have hp := two_pair_eqs μ (p := x₁) (q := x₂)
        ((mem_H₃_iff x₀).mpr (Or.inl rfl)) ((mem_H₃_iff x₃).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₃]; decide) (by decide) (by decide) hv3_bal
      rw [hx34, hx31, hx32] at hp; exact Or.inr (Or.inr hp)
  have h2_eqs :
      (μ.real {x₀} + μ.real {x₁} = μ.real {x₃} + μ.real {x₅} ∧
        μ.real {x₂} + μ.real {x₄} = μ.real {x₆} + μ.real {x₇}) ∨
      (μ.real {x₀} + μ.real {x₃} = μ.real {x₁} + μ.real {x₅} ∧
        μ.real {x₂} + μ.real {x₆} = μ.real {x₄} + μ.real {x₇}) ∨
      (μ.real {x₀} + μ.real {x₅} = μ.real {x₁} + μ.real {x₃} ∧
        μ.real {x₂} + μ.real {x₇} = μ.real {x₄} + μ.real {x₆}) := by
    rcases hv2_cases with rfl | rfl | rfl
    · have hp := two_pair_eqs μ (p := x₃) (q := x₅)
        ((mem_H₂_iff x₀).mpr (Or.inl rfl)) ((mem_H₂_iff x₂).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₂]; decide) (by decide) (by decide) hv2_bal
      rw [hx21, hx23, hx25] at hp; exact Or.inl hp
    · have hp := two_pair_eqs μ (p := x₁) (q := x₅)
        ((mem_H₂_iff x₀).mpr (Or.inl rfl)) ((mem_H₂_iff x₂).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₂]; decide) (by decide) (by decide) hv2_bal
      rw [hx23, hx21, hx25] at hp; exact Or.inr (Or.inl hp)
    · have hp := two_pair_eqs μ (p := x₁) (q := x₃)
        ((mem_H₂_iff x₀).mpr (Or.inl rfl)) ((mem_H₂_iff x₂).mpr (Or.inr rfl))
        (by rw [subgroupCarrier_K₂]; decide) (by decide) (by decide) hv2_bal
      rw [hx25, hx21, hx23] at hp; exact Or.inr (Or.inr hp)
  have ha0_gt : 1 / 4 < μ.real {x₀} := by rwa [real_x0_eq_mass_zero, ← hmax]
  have htot := real_sum_eight μ
  have hnn : ∀ x : Z2Cube, 0 ≤ μ.real {x} := fun _ ↦ measureReal_nonneg
  have hx12 : x₁ + x₂ = x₄ := by decide
  have hx13 : x₁ + x₃ = x₅ := by decide
  have hx14 : x₁ + x₄ = x₂ := by decide
  have hx15 : x₁ + x₅ = x₃ := by decide
  have hx16 : x₁ + x₆ = x₇ := by decide
  have hx17 : x₁ + x₇ = x₆ := by decide
  have hnot1 : ¬(H₁ ≤ K₁) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₁_iff]; decide)
  have hnot5 : ¬(H₁ ≤ K₅) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₅_iff]; decide)
  have hnot6 : ¬(H₁ ≤ K₆) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₆_iff]; decide)
  have hnot7 : ¬(H₁ ≤ K₇) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₇_iff]; decide)
  rcases h3_eqs with ⟨e3a, e3b⟩ | ⟨e3a, e3b⟩ | ⟨e3a, e3b⟩ <;>
    rcases h2_eqs with ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩
  · exfalso; linarith [hnn x₀, hnn x₁, hnn x₂, hnn x₃, hnn x₄, hnn x₅, hnn x₆, hnn x₇]
  · exfalso; linarith [hnn x₃]
  · exfalso; linarith [hnn x₅]
  · exfalso; linarith [hnn x₂]
  · refine satisfiesMainConditions_of_inW_H1_gt μ hmax hgt K₇_mem_A2 hnot7 ?_
    rw [inW_pair_four_iff μ mem_H₁_iff (by decide) (by rw [mem_K₇_iff]; decide) subgroupCarrier_K₇,
      hx14, hx15, hx16]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine satisfiesMainConditions_of_inW_H1_gt μ hmax hgt K₅_mem_A2 hnot5 ?_
    rw [inW_pair_four_iff μ mem_H₁_iff (by decide) (by rw [mem_K₅_iff]; decide) subgroupCarrier_K₅,
      hx13, hx14, hx17]
    exact ⟨by linarith, by linarith, by linarith⟩
  · exfalso; linarith [hnn x₄]
  · refine satisfiesMainConditions_of_inW_H1_gt μ hmax hgt K₆_mem_A2 hnot6 ?_
    rw [inW_pair_four_iff μ mem_H₁_iff (by decide) (by rw [mem_K₆_iff]; decide) subgroupCarrier_K₆,
      hx12, hx15, hx17]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine satisfiesMainConditions_of_inW_H1_gt μ hmax hgt K₁_mem_A2 hnot1 ?_
    rw [inW_pair_four_iff μ mem_H₁_iff (by decide) (by rw [mem_K₁_iff]; decide) subgroupCarrier_K₁,
      hx12, hx13, hx16]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma case_gt_bwd (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hTEC : HasTrivialEquivalenceClass μ) :
    SatisfiesMainConditions μ := by
  obtain ⟨_, hC, _⟩ := (hasTrivialEquivalenceClass_iff_systems μ).mp hTEC
  by_cases hU_all : ∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)
  · by_cases hV_all : ∀ K ∈ A2, InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K)
    · have hII1 : CondII1 μ := by
        rw [condII1_iff]; exact fun K hK ↦ ⟨hU_all K hK, hV_all K hK⟩
      rw [satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inr ⟨hgt, Or.inl hII1⟩⟩
    · push Not at hV_all
      obtain ⟨X₂, hX₂, hnV⟩ := hV_all
      obtain ⟨X₁, hX₁, hdisj⟩ := exists_A1_disjoint hX₂
      obtain ⟨e, he1, he2⟩ := exists_addEquiv_H1_K1 hX₁ hX₂ hdisj
      let μ' := μ.map e.symm
      obtain ⟨_, hmax', hgt'⟩ := map_addEquiv_gt_props e μ hmax hgt
      have hU_all' : ∀ K ∈ A2, InU μ' (subgroupCarrier K) ∨ InU μ' (cosetCompl K) :=
        (forall_inU_map_addEquiv e.symm μ).mpr hU_all
      have hnV1 : ¬(InV μ' (subgroupCarrier K₁) ∨ InV μ' (cosetCompl K₁)) := by
        rw [← symm_map_addEquiv_eq e he2, inV_subgroup_map_addEquiv, inV_cosetCompl_map_addEquiv]
        exact not_or.mpr hnV
      have hTEC' : HasTrivialEquivalenceClass μ' :=
        (hasTrivialEquivalenceClass_map_addEquiv e.symm μ).mpr hTEC
      obtain ⟨_, _, hD'⟩ := (hasTrivialEquivalenceClass_iff_systems μ').mp hTEC'
      have half_of_not_inV : ∀ {K : AddSubgroup Z2Cube}, K ∈ A2 →
          ¬(InV μ' (subgroupCarrier K) ∨ InV μ' (cosetCompl K)) →
          μ'.real (subgroupCarrier K : Set Z2Cube) = 1 / 2 := fun {K} hK hnVK ↦ by
        obtain ⟨H, hH, hdisjH⟩ := exists_A1_disjoint hK
        have hDtriv : ∃ g : Z2Cube, ∀ x : Z2Cube,
            coeffD K (fun z ↦ μ'.real {z}) (x + 0) = μ'.real {x + g} :=
          (hD' K hK 0).resolve_left ((familyD_no_solution_iff μ' hK 0).not.mpr hnVK)
        rcases (familyD_trivial_iff μ' hH hK hdisjH 0).mp hDtriv with hProj | ⟨H', hH', hd', hW'⟩
        · exact (condProjX1Haar_iff_half μ' hH hK hdisjH).mp hProj
        · exact absurd hW' (not_inW_of_forall_inU μ' hmax' hU_all' hH' hK hd')
      have hK1_half : μ'.real (subgroupCarrier K₁ : Set Z2Cube) = 1 / 2 :=
        half_of_not_inV K₁_mem_A2 hnV1
      have hProj' : CondProjX1Haar μ' H₁ K₁ :=
        (condProjX1Haar_iff_half μ' H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1).mpr hK1_half
      have hV_ne' : ∀ K ∈ A2, K ≠ K₁ → InV μ' (subgroupCarrier K) ∨ InV μ' (cosetCompl K) := by
        intro K hK hne
        by_contra hnVK
        exact not_half_K1_of_forall_inU μ' hmax' hU_all' hK1_half hK hne
          (half_of_not_inV hK hnVK)
      have hII4' : CondII4 μ' H₁ K₁ := by
        rw [condII4_iff]; exact ⟨hProj', hV_ne', hU_all'⟩
      rw [← satisfiesMainConditions_map_addEquiv e.symm μ, satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
        Or.inr ⟨hgt', Or.inr (Or.inr (Or.inr hII4'))⟩⟩
  · push Not at hU_all
    obtain ⟨Xₐ, hXₐ, hnUₐ⟩ := hU_all
    by_cases hother : ∃ X_b ∈ A2, X_b ≠ Xₐ ∧
        ¬(InU μ (subgroupCarrier X_b) ∨ InU μ (cosetCompl X_b))
    · obtain ⟨X_b, hX_b, hne, hnU_b⟩ := hother
      obtain ⟨e, heA, heB⟩ := exists_addEquiv_K3_K2 hXₐ hX_b hne.symm
      let μ' := μ.map e.symm
      obtain ⟨_, hmax', hgt'⟩ := map_addEquiv_gt_props e μ hmax hgt
      have hTEC' : HasTrivialEquivalenceClass μ' :=
        (hasTrivialEquivalenceClass_map_addEquiv e.symm μ).mpr hTEC
      have hnU3 : ¬(InU μ' (subgroupCarrier K₃) ∨ InU μ' (cosetCompl K₃)) := by
        rw [← symm_map_addEquiv_eq e heA, inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv]
        exact not_or.mpr hnUₐ
      have hnU2 : ¬(InU μ' (subgroupCarrier K₂) ∨ InU μ' (cosetCompl K₂)) := by
        rwa [← symm_map_addEquiv_eq e heB, inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv]
      rw [← satisfiesMainConditions_map_addEquiv e.symm μ]
      exact case_gt_bwd_two_not_inU_norm μ' hmax' hgt' hTEC' hnU3 hnU2
    · push Not at hother
      obtain ⟨X₁, hX₁, hdisj⟩ := exists_A1_disjoint hXₐ
      have hCtriv : ∃ g : Z2Cube, ∀ x : Z2Cube,
          coeffC Xₐ (fun z ↦ μ.real {z}) (x + 0) = μ.real {x + g} :=
        (hC Xₐ hXₐ 0).resolve_left ((familyC_no_solution_iff μ hXₐ 0).not.mpr (not_or.mpr hnUₐ))
      rcases (familyC_trivial_iff μ hX₁ hXₐ hdisj 0).mp hCtriv with
        ⟨E, hEX, hEcard, hEeq⟩ | ⟨X₁', _, _, hI1, _⟩
      · have hII3 : CondII3 μ X₁ Xₐ := by
          rw [condII3_iff]; exact ⟨⟨E, hEX, hEcard, hEeq⟩, hother⟩
        rw [satisfiesMainConditions_iff]
        exact ⟨X₁, hX₁, Xₐ, hXₐ, hdisj, Or.inr ⟨hgt, Or.inr (Or.inr (Or.inl hII3))⟩⟩
      · exact absurd hI1 (not_condI1_of_gt_quarter μ hmax hgt X₁' Xₐ)

end CaseGtQuarterBwd

section MainTheorems

private theorem theorem4_case_gt (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4) :
    HasTrivialEquivalenceClass μ ↔ SatisfiesMainConditions μ := by
  constructor
  · exact case_gt_bwd μ hmax hgt
  · intro hS
    exact case_gt_fwd μ hmax hgt hS

/-- Theorem 4 of `arXiv:2212.05325` (`main.tex` lines 464–512): under the normalization
$a_{\max} = a_0$, a probability measure $\mu \in M^1(\mathbb{Z}_2^3)$ has a trivial equivalence
class if and only if there exists a direct-sum decomposition $\mathbb{Z}_2^3 = X_1 \oplus X_2$
with $X_1 \in \mathfrak{A}_1$, $X_2 \in \mathfrak{A}_2$ satisfying Conditions I.1 and I.2
(when $a_{\max} \le 1/4$) or one of Conditions II.1–II.4 (when $a_{\max} > 1/4$). -/
theorem theorem4 (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) :
    HasTrivialEquivalenceClass μ ↔ SatisfiesMainConditions μ := by
  rcases le_or_gt (maxMass μ) (1 / 4) with hle | hgt
  · exact theorem4_case_le μ hmax hle
  · exact theorem4_case_gt μ hmax hgt

/-- General form of Theorem 4 without the normalization assumption $a_{\max} = a_0$: a
probability measure $\mu \in M^1(\mathbb{Z}_2^3)$ has a trivial equivalence class if and only
if some translate $\mu_x$ achieves $a_{\max}(\mu_x) = (\mu_x)(\{0\})$ and satisfies
`SatisfiesMainConditions (shiftMeasure μ x)`. -/
theorem theorem4_general (μ : Measure Z2Cube) [IsProbabilityMeasure μ] :
    HasTrivialEquivalenceClass μ ↔
      ∃ x : Z2Cube, maxMass (shiftMeasure μ x) = mass (shiftMeasure μ x) 0 ∧
        SatisfiesMainConditions (shiftMeasure μ x) := by
  constructor
  · intro hTEC
    obtain ⟨x, hx⟩ := exists_shiftMeasure_maxMass_eq_mass_zero μ
    refine ⟨x, hx, (theorem4 (shiftMeasure μ x) hx).mp ?_⟩
    exact (hasTrivialEquivalenceClass_shiftMeasure μ x).mpr hTEC
  · rintro ⟨x, hx, hS⟩
    exact (hasTrivialEquivalenceClass_shiftMeasure μ x).mp
      ((theorem4 (shiftMeasure μ x) hx).mpr hS)

/-- Corollary 1 of `arXiv:2212.05325` (`main.tex` line 522): any probability measure
$\mu \in M^1(\mathbb{Z}_2^3)$ with maximum point mass $a_{\max} > 5/6$ belongs to
$TEC(\mathbb{Z}_2^3)$. -/
theorem corollary1 (μ : Measure Z2Cube) [IsProbabilityMeasure μ] (hmax : 5 / 6 < maxMass μ) :
    HasTrivialEquivalenceClass μ := by
  obtain ⟨x, hx⟩ := exists_shiftMeasure_maxMass_eq_mass_zero μ
  have hmax_shift : 5 / 6 < maxMass (shiftMeasure μ x) := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 8 ↦ mass μ i)
    let j := cubeIndex (cubeElem i₀ - x)
    have hj_mass : mass (shiftMeasure μ x) j = maxMass μ := by
      rw [mass_def, cubeElem_cubeIndex, shiftMeasure_def, Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        ← Measure.real_def]
      have hpre : (fun w : Z2Cube ↦ w - x) ⁻¹' ({cubeElem i₀ - x} : Set Z2Cube) =
          {cubeElem i₀} := by
        ext w; simp [sub_eq_iff_eq_add]
      rw [hpre, ← mass_def, ← hi₀, maxMass_def]
    exact lt_maxMass_of_mem j (hj_mass.symm ▸ hmax)
  exact (hasTrivialEquivalenceClass_shiftMeasure μ x).mp
    ((theorem4 (shiftMeasure μ x) hx).mpr
      (satisfiesMainConditions_of_gt_five_sixths _ hmax_shift))

end MainTheorems

end Papers.arxiv_2212_05325
