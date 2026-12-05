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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2212_05325.FourierFamilies
import Papers.arxiv_2212_05325.FourierSystems
import Papers.arxiv_2212_05325.MainTheoremNorm
import Papers.arxiv_2212_05325.SignPatterns
import Papers.arxiv_2212_05325.Subgroups
import Papers.arxiv_2212_05325.SymmetryInvariance
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Theorem 4 Case $a_{\max} \le 1/4$ and Forward Direction for $a_{\max} > 1/4$

This module proves the full equivalence for Theorem 4 when $a_{\max} \le 1/4$
(`theorem4_case_le`), and establishes the sufficiency direction of Theorem 4 when
$a_{\max} > 1/4$ (`case_gt_fwd`), using the canonical scoped discrete topology on $\mathbb{Z}_2^3$.

## Main declarations

* `not_condI1_of_gt_quarter`: impossibility of `CondI1` when $a_{\max} = a_0 > 1/4$.
* `theorem4_case_le`: proof of Theorem 4 when $a_{\max} \le 1/4$.
* `case_gt_fwd`: forward direction `SatisfiesMainConditions μ → HasTrivialEquivalenceClass μ`
  when $a_{\max} > 1/4$.

## Source correspondence

* `main.tex`, Sections 2 and 5 (Theorem 4, lines 460–512 and
  984–999).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section SystemsBridge

private lemma x₀_eq_zero : x₀ = 0 := by rw [x₀_def]; decide

private def emb (e : Z2Cube ≃+ Z2Cube) : Z2Cube ↪ Z2Cube := ⟨e, e.injective⟩

private lemma emb_apply (e : Z2Cube ≃+ Z2Cube) (x : Z2Cube) : emb e x = e x := rfl

private lemma coe_emb (e : Z2Cube ≃+ Z2Cube) : (emb e : Z2Cube → Z2Cube) = e := rfl

private lemma real_x0_eq_mass_zero (μ : Measure Z2Cube) : μ.real {x₀} = mass μ 0 := by
  rw [mass_def, cubeElem_def 0]

private lemma subgroupCarrier_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (H : AddSubgroup Z2Cube) :
    subgroupCarrier (H.map e.toAddMonoidHom) = (subgroupCarrier H).map (emb e) := by
  ext z
  simp only [mem_subgroupCarrier_iff, Finset.mem_map, emb_apply, AddSubgroup.mem_map,
    AddEquiv.coe_toAddMonoidHom]

private lemma map_addEquiv_mem_A2 (e : Z2Cube ≃+ Z2Cube) {K : AddSubgroup Z2Cube}
    (hK : K ∈ A2) :
    K.map e.toAddMonoidHom ∈ A2 := by
  rw [mem_A2_iff_card, subgroupCarrier_map_addEquiv, Finset.card_map]
  exact (mem_A2_iff_card K).mp hK

/-- Condition `CondI1 μ X₁ X₂` is impossible when `maxMass μ = mass μ 0` and
`maxMass μ > 1 / 4`. -/
theorem not_condI1_of_gt_quarter (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (X₁ X₂ : AddSubgroup Z2Cube) : ¬CondI1 μ X₁ X₂ := by
  intro hI1
  have h0 : μ.real ((fun x ↦ (0 : Z2Cube) + x) '' (X₁ : Set Z2Cube)) = 1 / 4 :=
    (condI1_iff μ X₁ X₂).mp hI1 0 X₂.zero_mem
  have himg : ((fun x ↦ (0 : Z2Cube) + x) '' (X₁ : Set Z2Cube)) = (X₁ : Set Z2Cube) := by
    ext z; simp
  rw [himg] at h0
  have hx0_sub : ({x₀} : Set Z2Cube) ⊆ (X₁ : Set Z2Cube) := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz, x₀_eq_zero]; exact X₁.zero_mem
  have hle := measureReal_mono hx0_sub (measure_ne_top μ _)
  have ha0 : 1 / 4 < μ.real {x₀} := by rwa [real_x0_eq_mass_zero, ← hmax]
  linarith

end SystemsBridge

section CaseLeQuarter

private lemma condI2c_of_inU_K1 (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4) (hI1 : CondI1 μ H₁ K₁)
    (hU1 : InU μ (subgroupCarrier K₁)) :
    CondI2c μ H₁ := by
  obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
  have hle_x0 : μ.real {x₀} ≤ 1 / 4 := by rwa [real_x0_eq_mass_zero, ← hmax]
  have hK1_sum : μ.real (subgroupCarrier K₁ : Set Z2Cube) =
      μ.real {x₀} + μ.real {x₂} + μ.real {x₃} + μ.real {x₆} :=
    real_subgroupCarrier_four μ subgroupCarrier_K₁ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  rw [inU_subgroup_iff_x0 μ hmax, hK1_sum] at hU1
  have ha2 : 0 ≤ μ.real {x₂} := measureReal_nonneg
  have ha3 : 0 ≤ μ.real {x₃} := measureReal_nonneg
  have ha6 : 0 ≤ μ.real {x₆} := measureReal_nonneg
  rw [condI2c_iff]
  refine ⟨K₁, K₁_mem_A2, disjoint_H1_K1,
    (inU_subgroup_iff_x0 μ hmax).mpr (by rw [hK1_sum]; exact hU1), ?_⟩
  intro K hK hdisj hneK1
  have hx1_not : x₁ ∉ K := fun h ↦ absurd
    (AddSubgroup.disjoint_def.mp hdisj ((mem_H₁_iff x₁).mpr (Or.inr rfl)) h) (by decide)
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hneK1
  · exact absurd ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · exact absurd ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · exact absurd ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl))) hx1_not
  · refine ⟨x₅, by rw [cosetCompl_K₅]; decide, by rw [mem_H₁_iff]; decide,
      by rw [mem_K₁_iff]; decide, ?_⟩
    exact setMaxMass_eq_of_four cosetCompl_K₅ (by decide)
      (by linarith) (by linarith) (le_refl _) (by linarith)
  · refine ⟨x₄, by rw [cosetCompl_K₆]; decide, by rw [mem_H₁_iff]; decide,
      by rw [mem_K₁_iff]; decide, ?_⟩
    exact setMaxMass_eq_of_four cosetCompl_K₆ (by decide)
      (by linarith) (by linarith) (le_refl _) (by linarith)
  · refine ⟨x₇, by rw [cosetCompl_K₇]; decide, by rw [mem_H₁_iff]; decide,
      by rw [mem_K₁_iff]; decide, ?_⟩
    exact setMaxMass_eq_of_four cosetCompl_K₇ (by decide)
      (by linarith) (by linarith) (by linarith) (le_refl _)

private lemma condI1_H1_K1_k234_C_D (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hI1 : CondI1 μ H₁ K₁) :
    (∀ x_j, ∃ g, ∀ x, coeffC K₂ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
    (∀ x_j, ∃ g, ∀ x, coeffC K₃ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
    (∀ x_j, ∃ g, ∀ x, coeffC K₄ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
    (∀ x_j, ∃ g, ∀ x, coeffD K₂ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
    (∀ x_j, ∃ g, ∀ x, coeffD K₃ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
    (∀ x_j, ∃ g, ∀ x, coeffD K₄ (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) := by
  obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
  have hd2 : Disjoint H₂ K₂ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₂_iff]; decide)
  have hd3 : Disjoint H₃ K₃ := disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₃_iff]; decide)
  have hd4 : Disjoint H₂ K₄ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₄_iff]; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact c_triv_of_two_pair μ H₂_mem_A1 K₂_mem_A2 hd2 mem_H₂_iff (p := x₃) (q := x₅)
      ((mem_K₂_iff x₀).mpr (Or.inl rfl)) ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (by decide) (by decide) (by rw [subgroupCarrier_K₂]; decide) (by linarith)
      (by
        have ha : x₂ + x₀ = x₂ := by decide
        have hb : x₂ + x₁ = x₄ := by decide
        have hc : x₂ + x₃ = x₆ := by decide
        have hd : x₂ + x₅ = x₇ := by decide
        rw [ha, hb, hc, hd]
        linarith)
  · exact c_triv_of_two_pair μ H₃_mem_A1 K₃_mem_A2 hd3 mem_H₃_iff (p := x₂) (q := x₄)
      ((mem_K₃_iff x₀).mpr (Or.inl rfl)) ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (by decide) (by decide) (by rw [subgroupCarrier_K₃]; decide) (by linarith)
      (by
        have ha : x₃ + x₀ = x₃ := by decide
        have hb : x₃ + x₁ = x₅ := by decide
        have hc : x₃ + x₂ = x₆ := by decide
        have hd : x₃ + x₄ = x₇ := by decide
        rw [ha, hb, hc, hd]
        linarith)
  · exact c_triv_of_two_pair μ H₂_mem_A1 K₄_mem_A2 hd4 mem_H₂_iff (p := x₆) (q := x₇)
      ((mem_K₄_iff x₀).mpr (Or.inl rfl)) ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl)))
      (by decide) (by decide) (by rw [subgroupCarrier_K₄]; decide) (by linarith)
      (by
        have ha : x₂ + x₀ = x₂ := by decide
        have hb : x₂ + x₁ = x₄ := by decide
        have hc : x₂ + x₆ = x₃ := by decide
        have hd : x₂ + x₇ = x₅ := by decide
        rw [ha, hb, hc, hd]
        linarith)
  · exact d_triv_of_half μ H₂_mem_A1 K₂_mem_A2 hd2 <| by
      rw [real_subgroupCarrier_four μ subgroupCarrier_K₂ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; linarith
  · exact d_triv_of_half μ H₃_mem_A1 K₃_mem_A2 hd3 <| by
      rw [real_subgroupCarrier_four μ subgroupCarrier_K₃ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; linarith
  · exact d_triv_of_half μ H₂_mem_A1 K₄_mem_A2 hd4 <| by
      rw [real_subgroupCarrier_four μ subgroupCarrier_K₄ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; linarith

private lemma case_le_fwd_proj (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hI1 : CondI1 μ H₁ K₁) (hProj : CondProjX1Haar μ H₁ K₁) :
    HasTrivialEquivalenceClass μ := by
  obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
  have hK1_half : μ.real (subgroupCarrier K₁ : Set Z2Cube) = 1 / 2 :=
    (condProjX1Haar_iff_half μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1).mp hProj
  rw [real_subgroupCarrier_four μ subgroupCarrier_K₁ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)] at hK1_half
  obtain ⟨hC2, hC3, hC4, hD2, hD3, hD4⟩ := condI1_H1_K1_k234_C_D μ hI1
  have hd15 : Disjoint H₁ K₅ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₅_iff]; decide)
  have hd16 : Disjoint H₁ K₆ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₆_iff]; decide)
  have hd17 : Disjoint H₁ K₇ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₇_iff]; decide)
  have hd55 : Disjoint H₅ K₅ := disjoint_of_mem_iff_not_mem mem_H₅_iff (by rw [mem_K₅_iff]; decide)
  have hd46 : Disjoint H₄ K₆ := disjoint_of_mem_iff_not_mem mem_H₄_iff (by rw [mem_K₆_iff]; decide)
  have hd77 : Disjoint H₇ K₇ := disjoint_of_mem_iff_not_mem mem_H₇_iff (by rw [mem_K₇_iff]; decide)
  rw [hasTrivialEquivalenceClass_iff_systems]
  refine ⟨fun x_j ↦ Or.inr ((familyB_trivial_iff μ x_j).mpr
      ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, hI1⟩),
    fun K hK x_j ↦ Or.inr ?_, fun K hK x_j ↦ Or.inr ?_⟩
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (familyC_trivial_iff μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 x_j).mpr
        (Or.inr ⟨H₁, H₁_mem_A1, disjoint_H1_K1, hI1, hProj⟩)
    · exact hC2 x_j
    · exact hC3 x_j
    · exact hC4 x_j
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₅_mem_A2 hd15 mem_H₁_iff (p := x₄) (q := x₇)
        ((mem_K₅_iff x₀).mpr (Or.inl rfl)) ((mem_K₅_iff x₃).mpr (Or.inr (Or.inl rfl)))
        (by decide) (by decide) (by rw [subgroupCarrier_K₅]; decide) (by linarith)
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₃ = x₅ := by decide
          have hc : x₁ + x₄ = x₂ := by decide
          have hd : x₁ + x₇ = x₆ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₆_mem_A2 hd16 mem_H₁_iff (p := x₅) (q := x₇)
        ((mem_K₆_iff x₀).mpr (Or.inl rfl)) ((mem_K₆_iff x₂).mpr (Or.inr (Or.inl rfl)))
        (by decide) (by decide) (by rw [subgroupCarrier_K₆]; decide) (by linarith)
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₂ = x₄ := by decide
          have hc : x₁ + x₅ = x₃ := by decide
          have hd : x₁ + x₇ = x₆ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₇_mem_A2 hd17 mem_H₁_iff (p := x₄) (q := x₅)
        ((mem_K₇_iff x₀).mpr (Or.inl rfl)) ((mem_K₇_iff x₆).mpr (Or.inr (Or.inr (Or.inr rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₇]; decide) (by linarith)
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₆ = x₇ := by decide
          have hc : x₁ + x₄ = x₂ := by decide
          have hd : x₁ + x₅ = x₃ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (familyD_trivial_iff μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 x_j).mpr (Or.inl hProj)
    · exact hD2 x_j
    · exact hD3 x_j
    · exact hD4 x_j
    · exact d_triv_of_inW μ H₅_mem_A1 K₅_mem_A2 hd55
        ((inW_pair_four_iff μ mem_H₅_iff (by decide) (by rw [mem_K₅_iff]; decide)
          subgroupCarrier_K₅).mpr <| by
          have ha : x₅ + x₃ = x₁ := by decide
          have hb : x₅ + x₄ = x₆ := by decide
          have hc : x₅ + x₇ = x₂ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j
    · exact d_triv_of_inW μ H₄_mem_A1 K₆_mem_A2 hd46
        ((inW_pair_four_iff μ mem_H₄_iff (by decide) (by rw [mem_K₆_iff]; decide)
          subgroupCarrier_K₆).mpr <| by
          have ha : x₄ + x₂ = x₁ := by decide
          have hb : x₄ + x₅ = x₆ := by decide
          have hc : x₄ + x₇ = x₃ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j
    · exact d_triv_of_inW μ H₇_mem_A1 K₇_mem_A2 hd77
        ((inW_pair_four_iff μ mem_H₇_iff (by decide) (by rw [mem_K₇_iff]; decide)
          subgroupCarrier_K₇).mpr <| by
          have ha : x₇ + x₄ = x₃ := by decide
          have hb : x₇ + x₅ = x₂ := by decide
          have hc : x₇ + x₆ = x₁ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j

private lemma case_le_fwd_i2b_x2 (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hI1 : CondI1 μ H₁ K₁) (hbal : μ.real {x₀} + μ.real {x₂} = μ.real {x₃} + μ.real {x₆}) :
    HasTrivialEquivalenceClass μ := by
  obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
  obtain ⟨hC2, hC3, hC4, hD2, hD3, hD4⟩ := condI1_H1_K1_k234_C_D μ hI1
  have hd15 : Disjoint H₁ K₅ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₅_iff]; decide)
  have hd16 : Disjoint H₁ K₆ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₆_iff]; decide)
  have hd17 : Disjoint H₁ K₇ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₇_iff]; decide)
  have hd41 : Disjoint H₄ K₁ := disjoint_of_mem_iff_not_mem mem_H₄_iff (by rw [mem_K₁_iff]; decide)
  have hd65 : Disjoint H₆ K₅ := disjoint_of_mem_iff_not_mem mem_H₆_iff (by rw [mem_K₅_iff]; decide)
  have hd37 : Disjoint H₃ K₇ := disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₇_iff]; decide)
  have hK6_half : μ.real (subgroupCarrier K₆ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hI1_K6 : CondI1 μ H₁ K₆ := (condI1_H1_iff μ K₆_mem_A2 hd16).mpr hI1
  have hProj_K6 : CondProjX1Haar μ H₁ K₆ :=
    (condProjX1Haar_iff_half μ H₁_mem_A1 K₆_mem_A2 hd16).mpr hK6_half
  rw [hasTrivialEquivalenceClass_iff_systems]
  refine ⟨fun x_j ↦ Or.inr ((familyB_trivial_iff μ x_j).mpr
      ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, hI1⟩),
    fun K hK x_j ↦ Or.inr ?_, fun K hK x_j ↦ Or.inr ?_⟩
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 mem_H₁_iff (p := x₃) (q := x₆)
        ((mem_K₁_iff x₀).mpr (Or.inl rfl)) ((mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)))
        (by decide) (by decide) (by rw [subgroupCarrier_K₁]; decide) hbal
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₂ = x₄ := by decide
          have hc : x₁ + x₃ = x₅ := by decide
          have hd : x₁ + x₆ = x₇ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
    · exact hC2 x_j
    · exact hC3 x_j
    · exact hC4 x_j
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₅_mem_A2 hd15 mem_H₁_iff (p := x₃) (q := x₄)
        ((mem_K₅_iff x₀).mpr (Or.inl rfl)) ((mem_K₅_iff x₇).mpr (Or.inr (Or.inr (Or.inr rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₅]; decide) (by linarith)
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₇ = x₆ := by decide
          have hc : x₁ + x₃ = x₅ := by decide
          have hd : x₁ + x₄ = x₂ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
    · exact (familyC_trivial_iff μ H₁_mem_A1 K₆_mem_A2 hd16 x_j).mpr
        (Or.inr ⟨H₁, H₁_mem_A1, hd16, hI1_K6, hProj_K6⟩)
    · exact c_triv_of_two_pair μ H₁_mem_A1 K₇_mem_A2 hd17 mem_H₁_iff (p := x₄) (q := x₆)
        ((mem_K₇_iff x₀).mpr (Or.inl rfl)) ((mem_K₇_iff x₅).mpr (Or.inr (Or.inr (Or.inl rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₇]; decide) (by linarith)
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₅ = x₃ := by decide
          have hc : x₁ + x₄ = x₂ := by decide
          have hd : x₁ + x₆ = x₇ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact d_triv_of_inW μ H₄_mem_A1 K₁_mem_A2 hd41
        ((inW_pair_four_iff μ mem_H₄_iff (by decide) (by rw [mem_K₁_iff]; decide)
          subgroupCarrier_K₁).mpr <| by
          have ha : x₄ + x₂ = x₁ := by decide
          have hb : x₄ + x₃ = x₇ := by decide
          have hc : x₄ + x₆ = x₅ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j
    · exact hD2 x_j
    · exact hD3 x_j
    · exact hD4 x_j
    · exact d_triv_of_inW μ H₆_mem_A1 K₅_mem_A2 hd65
        ((inW_pair_four_iff μ mem_H₆_iff (by decide) (by rw [mem_K₅_iff]; decide)
          subgroupCarrier_K₅).mpr <| by
          have ha : x₆ + x₃ = x₂ := by decide
          have hb : x₆ + x₄ = x₅ := by decide
          have hc : x₆ + x₇ = x₁ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j
    · exact d_triv_of_half μ H₁_mem_A1 K₆_mem_A2 hd16 hK6_half x_j
    · exact d_triv_of_inW μ H₃_mem_A1 K₇_mem_A2 hd37
        ((inW_pair_four_iff μ mem_H₃_iff (by decide) (by rw [mem_K₇_iff]; decide)
          subgroupCarrier_K₇).mpr <| by
          have ha : x₃ + x₄ = x₇ := by decide
          have hb : x₃ + x₅ = x₁ := by decide
          have hc : x₃ + x₆ = x₂ := by decide
          rw [ha, hb, hc]
          exact ⟨by linarith, by linarith, by linarith⟩) x_j

private lemma case_le_fwd_i2c_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4) (hI1 : CondI1 μ H₁ K₁)
    (hU1 : InU μ (subgroupCarrier K₁)) :
    HasTrivialEquivalenceClass μ := by
  obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
  have hle_x0 : μ.real {x₀} ≤ 1 / 4 := by rwa [real_x0_eq_mass_zero, ← hmax]
  rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₁
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hU1
  obtain ⟨hC2, hC3, hC4, hD2, hD3, hD4⟩ := condI1_H1_K1_k234_C_D μ hI1
  rw [hasTrivialEquivalenceClass_iff_systems]
  refine ⟨fun x_j ↦ Or.inr ((familyB_trivial_iff μ x_j).mpr
      ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, hI1⟩),
    fun K hK x_j ↦ ?_, fun K hK x_j ↦ ?_⟩
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ((familyC_no_solution_iff μ K₁_mem_A2 x_j).mpr (Or.inl ?_))
      rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₁
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hU1
    · exact Or.inr (hC2 x_j)
    · exact Or.inr (hC3 x_j)
    · exact Or.inr (hC4 x_j)
    · refine Or.inl ((familyC_no_solution_iff μ K₅_mem_A2 x_j).mpr (Or.inr ?_))
      exact inU_of_mem (y := x₅) (by rw [cosetCompl_K₅]; decide)
        (by rw [real_cosetCompl_four μ cosetCompl_K₅ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyC_no_solution_iff μ K₆_mem_A2 x_j).mpr (Or.inr ?_))
      exact inU_of_mem (y := x₄) (by rw [cosetCompl_K₆]; decide)
        (by rw [real_cosetCompl_four μ cosetCompl_K₆ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyC_no_solution_iff μ K₇_mem_A2 x_j).mpr (Or.inr ?_))
      exact inU_of_mem (y := x₇) (by rw [cosetCompl_K₇]; decide)
        (by rw [real_cosetCompl_four μ cosetCompl_K₇ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ((familyD_no_solution_iff μ K₁_mem_A2 x_j).mpr (Or.inr ?_))
      exact inV_of_mem (y := x₁) (by rw [cosetCompl_K₁]; decide)
        (by rw [real_cosetCompl_four μ cosetCompl_K₁ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · exact Or.inr (hD2 x_j)
    · exact Or.inr (hD3 x_j)
    · exact Or.inr (hD4 x_j)
    · refine Or.inl ((familyD_no_solution_iff μ K₅_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₃) (by rw [subgroupCarrier_K₅]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₅ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyD_no_solution_iff μ K₆_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₂) (by rw [subgroupCarrier_K₆]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyD_no_solution_iff μ K₇_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₆) (by rw [subgroupCarrier_K₇]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₇ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)

private lemma map_addEquiv_le_condI1 (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    [IsProbabilityMeasure μ] (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4)
    {X₁ X₂ : AddSubgroup Z2Cube} (he1 : H₁.map e.toAddMonoidHom = X₁)
    (he2 : K₁.map e.toAddMonoidHom = X₂) (hI1 : CondI1 μ X₁ X₂) :
    IsProbabilityMeasure (μ.map e.symm) ∧
      maxMass (μ.map e.symm) = mass (μ.map e.symm) 0 ∧
      maxMass (μ.map e.symm) ≤ 1 / 4 ∧
      CondI1 (μ.map e.symm) H₁ K₁ :=
  ⟨isProbabilityMeasure_map_addEquiv e.symm μ,
   by rw [maxMass_map_addEquiv, mass_zero_map_addEquiv, hmax],
   by rwa [maxMass_map_addEquiv],
   by rw [← symm_map_addEquiv_eq e he1, ← symm_map_addEquiv_eq e he2, condI1_map_addEquiv]
      exact hI1⟩

private lemma case_le_fwd_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4) (hI1 : CondI1 μ H₁ K₁)
    (hI2 : CondProjX1Haar μ H₁ K₁ ∨ CondI2b μ K₁ ∨ CondI2c μ H₁) :
    HasTrivialEquivalenceClass μ := by
  rcases hI2 with hProj | hI2b | hI2c
  · exact case_le_fwd_proj μ hI1 hProj
  · rw [condI2b_iff] at hI2b
    rcases hI2b with ⟨E, hEK1, hE_card, hE_eq⟩
    obtain ⟨v, hv_mem, hv0, hv_eq⟩ := exists_two_subset_x0 μ (H := ⊥)
      ((mem_A2_iff_card K₁).mp K₁_mem_A2) E hEK1 hE_card (fun g hg ↦ by
        rw [AddSubgroup.mem_bot.mp hg]
        have himg : ∀ S : Finset Z2Cube, S.image (fun x ↦ (0 : Z2Cube) + x) = S :=
          fun S ↦ by ext z; simp
        rw [himg, himg, Finset.coe_sdiff]; exact hE_eq)
    have hv_cases : v = x₂ ∨ v = x₃ ∨ v = x₆ := by
      rw [subgroupCarrier_K₁] at hv_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      exact hv_mem.resolve_left hv0
    obtain ⟨e, heH, heK, hex2⟩ := exists_addEquiv_fix_H1_K1_pair hv_cases
    let μ' := μ.map e.symm
    have : IsProbabilityMeasure μ' := isProbabilityMeasure_map_addEquiv e.symm μ
    have hI1' : CondI1 μ' H₁ K₁ := by
      rw [← symm_map_addEquiv_eq e heH, ← symm_map_addEquiv_eq e heK, condI1_map_addEquiv]
      exact hI1
    have hbal_orig : μ.real {x₀} + μ.real {v} =
        μ.real ((subgroupCarrier K₁ \ {x₀, v} : Finset Z2Cube) : Set Z2Cube) := by
      have hb0 := hv_eq 0 (AddSubgroup.mem_bot.mpr rfl)
      have hne : x₀ ≠ v := hv0.symm
      have himg1 : ({x₀, v} : Finset Z2Cube).image (fun x ↦ (0 : Z2Cube) + x) = {x₀, v} := by
        ext z; simp
      have himg2 : (subgroupCarrier K₁ \ {x₀, v}).image (fun x ↦ (0 : Z2Cube) + x) =
          subgroupCarrier K₁ \ {x₀, v} := by ext z; simp
      rw [himg1, himg2, ← sum_measureReal_singleton, sum_finset_two _ hne] at hb0
      exact hb0
    have hbal : μ'.real {x₀} + μ'.real {x₂} = μ'.real {x₃} + μ'.real {x₆} := by
      have hreal : ∀ z : Z2Cube, μ'.real {z} = μ.real {e z} := fun z ↦ by
        rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton z), ← Measure.real_def]
        exact congrArg (fun s ↦ μ.real s) (by ext w; simp [e.symm_apply_eq])
      have he0 : e x₀ = x₀ := by rw [x₀_eq_zero, map_zero]
      have hdiff_sub : subgroupCarrier K₁ \ {x₀, v} =
          ((subgroupCarrier K₁ \ {x₀, x₂} : Finset Z2Cube).map (emb e)) := by
        have himgK : (subgroupCarrier K₁).map (emb e) = subgroupCarrier K₁ := by
          rw [← subgroupCarrier_map_addEquiv e K₁, heK]
        have hpair : ({x₀, v} : Finset Z2Cube) =
            ({x₀, x₂} : Finset Z2Cube).map (emb e) := by
          ext z; simp [emb_apply, he0, hex2]
        conv_lhs => rw [← himgK, hpair, ← Finset.map_sdiff]
      have hdiff_eq : subgroupCarrier K₁ \ {x₀, x₂} = {x₃, x₆} := by
        rw [subgroupCarrier_K₁]; decide
      rw [hdiff_eq] at hdiff_sub
      rw [hreal x₀, hreal x₂, hreal x₃, hreal x₆, he0, hex2, hbal_orig, hdiff_sub,
        ← sum_measureReal_singleton, Finset.sum_map,
        sum_finset_two _ (by decide), emb_apply, emb_apply]
    rw [← hasTrivialEquivalenceClass_map_addEquiv e.symm μ]
    exact case_le_fwd_i2b_x2 μ' hI1' hbal
  · rw [condI2c_iff] at hI2c
    rcases hI2c with ⟨K₀, hK₀, hdisj₀, hU₀, _⟩
    obtain ⟨e, heH, heK⟩ := exists_addEquiv_fix_H1 hK₀ hdisj₀
    let μ' := μ.map e.symm
    obtain ⟨_, hmax', hle', hI1'⟩ :=
      map_addEquiv_le_condI1 e μ hmax hle heH heK ((condI1_H1_iff μ hK₀ hdisj₀).mpr hI1)
    have hU1' : InU μ' (subgroupCarrier K₁) := by
      rw [← symm_map_addEquiv_eq e heK, inU_subgroup_map_addEquiv]; exact hU₀
    rw [← hasTrivialEquivalenceClass_map_addEquiv e.symm μ]
    exact case_le_fwd_i2c_norm μ' hmax' hle' hI1' hU1'

private lemma case_le_bwd_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4) (hI1 : CondI1 μ H₁ K₁)
    (hC : ∀ K ∈ A2, ∀ x_j : Z2Cube,
      (∃ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) < 0) ∨
      ∃ g : Z2Cube, ∀ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) :
    SatisfiesMainConditions μ := by
  by_cases hU : InU μ (subgroupCarrier K₁) ∨ InU μ (cosetCompl K₁)
  · rcases hU with hUK1 | hUC1
    · rw [satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
        Or.inl ⟨hle, hI1, Or.inr (Or.inr (condI2c_of_inU_K1 μ hmax hle hI1 hUK1))⟩⟩
    · obtain ⟨h01, h24, h35, h67⟩ := (condI1_H1_K1_iff μ).mp hI1
      have hle_x0 : μ.real {x₀} ≤ 1 / 4 := by rwa [real_x0_eq_mass_zero, ← hmax]
      have hx2_le := real_singleton_le_x0 hmax x₂
      have hx3_le := real_singleton_le_x0 hmax x₃
      have hx6_le := real_singleton_le_x0 hmax x₆
      rw [cosetCompl_K₁, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC1
      dsimp only at hUC1
      have hK0 : ∃ K₀ ∈ A2, Disjoint H₁ K₀ ∧ InU μ (subgroupCarrier K₀) := by
        rcases hUC1 with h1 | h4 | h5 | h7
        · exfalso; linarith
        · refine ⟨K₆, K₆_mem_A2,
            disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₆_iff]; decide), ?_⟩
          rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₆
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          linarith
        · refine ⟨K₅, K₅_mem_A2,
            disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₅_iff]; decide), ?_⟩
          rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₅
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          linarith
        · refine ⟨K₇, K₇_mem_A2,
            disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₇_iff]; decide), ?_⟩
          rw [inU_subgroup_iff_x0 μ hmax, real_subgroupCarrier_four μ subgroupCarrier_K₇
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          linarith
      obtain ⟨K₀, hK₀, hdisj₀, hU₀⟩ := hK0
      obtain ⟨e, heH, heK⟩ := exists_addEquiv_fix_H1 hK₀ hdisj₀
      let μ' := μ.map e.symm
      obtain ⟨_, hmax', hle', hI1'⟩ :=
        map_addEquiv_le_condI1 e μ hmax hle heH heK ((condI1_H1_iff μ hK₀ hdisj₀).mpr hI1)
      have hU1' : InU μ' (subgroupCarrier K₁) := by
        rw [← symm_map_addEquiv_eq e heK, inU_subgroup_map_addEquiv]; exact hU₀
      have hI2c' := condI2c_of_inU_K1 μ' hmax' hle' hI1' hU1'
      have hS' : SatisfiesMainConditions μ' := by
        rw [satisfiesMainConditions_iff]
        exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
          Or.inl ⟨hle', hI1', Or.inr (Or.inr hI2c')⟩⟩
      rw [← satisfiesMainConditions_map_addEquiv e.symm μ]
      exact hS'
  · have hC1_triv : ∃ g, ∀ x, coeffC K₁ (fun z ↦ μ.real {z}) (x + 0) = μ.real {x + g} :=
      (hC K₁ K₁_mem_A2 0).resolve_left ((familyC_no_solution_iff μ K₁_mem_A2 0).not.mpr hU)
    rcases (familyC_trivial_iff μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 0).mp hC1_triv with
      ⟨E, hEK1, hE_card, hE_eq⟩ | ⟨X₁', hX₁', hdisj', _, hProj'⟩
    · have hI2b : CondI2b μ K₁ := by
        rw [condI2b_iff]
        refine ⟨E, hEK1, hE_card, ?_⟩
        have hb := hE_eq 0 H₁.zero_mem
        have himg1 : E.image (fun x ↦ (0 : Z2Cube) + x) = E := by ext z; simp
        have himg2 : (subgroupCarrier K₁ \ E).image (fun x ↦ (0 : Z2Cube) + x) =
            subgroupCarrier K₁ \ E := by ext z; simp
        rw [himg1, himg2, Finset.coe_sdiff] at hb
        exact hb
      rw [satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
        Or.inl ⟨hle, hI1, Or.inr (Or.inl hI2b)⟩⟩
    · have hhalf : μ.real (subgroupCarrier K₁ : Set Z2Cube) = 1 / 2 :=
        (condProjX1Haar_iff_half μ hX₁' K₁_mem_A2 hdisj').mp hProj'
      have hProj : CondProjX1Haar μ H₁ K₁ :=
        (condProjX1Haar_iff_half μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1).mpr hhalf
      rw [satisfiesMainConditions_iff]
      exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inl ⟨hle, hI1, Or.inl hProj⟩⟩

/-- Proof of Theorem 4 in the case $a_{\max} \le 1/4$. -/
theorem theorem4_case_le (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hle : maxMass μ ≤ 1 / 4) :
    HasTrivialEquivalenceClass μ ↔ SatisfiesMainConditions μ := by
  constructor
  · intro hTEC
    obtain ⟨hB, _, _⟩ := (hasTrivialEquivalenceClass_iff_systems μ).mp hTEC
    have hB0 : ∃ g : Z2Cube, ∀ x : Z2Cube, 1 / 4 - μ.real {x + 0} = μ.real {x + g} :=
      (hB 0).resolve_left (fun hneg ↦ by
        obtain ⟨x, hx⟩ := hneg
        exact absurd ((familyB_nonneg_iff μ 0).mpr hle x) (not_le_of_gt hx))
    obtain ⟨X₁, hX₁, X₂, hX₂, hdisj, hI1⟩ := (familyB_trivial_iff μ 0).mp hB0
    obtain ⟨e, he1, he2⟩ := exists_addEquiv_H1_K1 hX₁ hX₂ hdisj
    let μ' := μ.map e.symm
    obtain ⟨_, hmax', hle', hI1'⟩ := map_addEquiv_le_condI1 e μ hmax hle he1 he2 hI1
    have hTEC' : HasTrivialEquivalenceClass μ' :=
      (hasTrivialEquivalenceClass_map_addEquiv e.symm μ).mpr hTEC
    rw [hasTrivialEquivalenceClass_iff_systems] at hTEC'
    rw [← satisfiesMainConditions_map_addEquiv e.symm μ]
    exact case_le_bwd_norm μ' hmax' hle' hI1' hTEC'.2.1
  · intro hS
    rw [satisfiesMainConditions_iff] at hS
    rcases hS with ⟨X₁, hX₁, X₂, hX₂, hdisj, ⟨_, hI1, hI2⟩ | ⟨hgt, _⟩⟩
    · obtain ⟨e, he1, he2⟩ := exists_addEquiv_H1_K1 hX₁ hX₂ hdisj
      let μ' := μ.map e.symm
      obtain ⟨_, hmax', hle', hI1'⟩ := map_addEquiv_le_condI1 e μ hmax hle he1 he2 hI1
      have hI2' : CondProjX1Haar μ' H₁ K₁ ∨ CondI2b μ' K₁ ∨ CondI2c μ' H₁ := by
        rcases hI2 with hProj | h2b | h2c
        · left
          rw [← symm_map_addEquiv_eq e he1, ← symm_map_addEquiv_eq e he2,
            condProjX1Haar_map_addEquiv]
          exact hProj
        · right; left
          rw [condI2b_iff] at h2b ⊢
          rcases h2b with ⟨E, hEX, hcard, hEeq⟩
          refine ⟨E.map (emb e.symm), fun z hz ↦ ?_,
            by rw [Finset.card_map, hcard], ?_⟩
          · rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
            rw [← symm_map_addEquiv_eq e he2]; exact ⟨w, hEX w hw, rfl⟩
          · have heq1 : (E.map (emb e.symm) : Set Z2Cube) = ⇑e.symm '' (E : Set Z2Cube) := by
              rw [Finset.coe_map, coe_emb]
            have hdiff_sub : subgroupCarrier K₁ \ (E.map (emb e.symm)) =
                (subgroupCarrier X₂ \ E).map (emb e.symm) := by
              rw [← symm_map_addEquiv_eq e he2]
              ext z; simp only [Finset.mem_sdiff, Finset.mem_map, emb_apply,
                mem_subgroupCarrier_iff, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
              constructor
              · rintro ⟨⟨w, hwX, rfl⟩, hnot⟩
                exact ⟨w, ⟨hwX, fun hwE ↦ hnot ⟨w, hwE, rfl⟩⟩, rfl⟩
              · rintro ⟨w, ⟨hwX, hwE⟩, rfl⟩
                exact ⟨⟨w, hwX, rfl⟩, fun ⟨u, huE, hue⟩ ↦ hwE (e.symm.injective hue ▸ huE)⟩
            have himg : ∀ S : Set Z2Cube, μ'.real (⇑e.symm '' S) = μ.real S := fun S ↦ by
              rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
                MeasurableSet.of_discrete, Set.preimage_image_eq _ e.symm.injective,
                Measure.real_def]
            rw [← Finset.coe_sdiff] at hEeq
            rw [← Finset.coe_sdiff, hdiff_sub, heq1, Finset.coe_map, coe_emb, himg, himg]
            exact hEeq
        · right; right
          classical
          rw [condI2c_iff] at h2c ⊢
          rcases h2c with ⟨K₀, hK₀, hdisj₀, hU₀, hall₀⟩
          refine ⟨K₀.map e.symm.toAddMonoidHom, map_addEquiv_mem_A2 e.symm hK₀, ?_, ?_, ?_⟩
          · rw [← symm_map_addEquiv_eq e he1, AddSubgroup.disjoint_def]
            intro z hz1 hz2
            rw [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom] at hz1 hz2
            rcases hz1 with ⟨a, ha, rfl⟩
            rcases hz2 with ⟨b, hb, hba⟩
            have hab : a = b := e.symm.injective hba.symm
            rw [AddSubgroup.disjoint_def.mp hdisj₀ ha (hab ▸ hb), map_zero]
          · rwa [inU_subgroup_map_addEquiv]
          · intro L hL hdisjL hneL
            let K := L.map e.toAddMonoidHom
            have hK_mem : K ∈ A2 := map_addEquiv_mem_A2 e hL
            have hdisjK : Disjoint X₁ K := by
              rw [← he1, AddSubgroup.disjoint_def]
              rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
              have hab : a = b := e.injective hba.symm
              rw [AddSubgroup.disjoint_def.mp hdisjL ha (hab ▸ hb), map_zero]
            have hneK : K ≠ K₀ := fun heq ↦ hneL (by
              ext z
              have hz : z ∈ L ↔ e z ∈ K := by
                simp only [K, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
                exact ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw⟩
              rw [hz, heq]
              simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
              exact ⟨fun h ↦ ⟨e z, h, e.symm_apply_apply z⟩,
                fun ⟨w, hw, hwz⟩ ↦ (e.symm_apply_eq.mp hwz) ▸ hw⟩)
            obtain ⟨z, hzC, hzX, hzK₀, hzmax⟩ := hall₀ K hK_mem hdisjK hneK
            have hL_eq : L = K.map e.symm.toAddMonoidHom := by ext w; simp [K]
            refine ⟨e.symm z, ?_, ?_, ?_, ?_⟩
            · rw [hL_eq, mem_cosetCompl_iff]
              simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, not_exists, not_and]
              intro w hw hwe
              exact (mem_cosetCompl_iff K z).mp hzC (e.symm.injective hwe ▸ hw)
            · intro hmem; rw [← symm_map_addEquiv_eq e he1] at hmem
              rcases hmem with ⟨w, hw, hwe⟩; exact hzX (e.symm.injective hwe ▸ hw)
            · intro hmem; rcases hmem with ⟨w, hw, hwe⟩; exact hzK₀ (e.symm.injective hwe ▸ hw)
            · rw [hL_eq]
              have hcos : cosetCompl (K.map e.symm.toAddMonoidHom) =
                  (cosetCompl K).map (emb e.symm) := by
                ext w; simp only [mem_cosetCompl_iff, Finset.mem_map, emb_apply,
                  AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
                exact ⟨fun hn ↦ ⟨e w, fun hm ↦ hn ⟨e w, hm, e.symm_apply_apply w⟩,
                    e.symm_apply_apply w⟩,
                  fun ⟨u, hu, huw⟩ ⟨v, hv, hvu⟩ ↦ hu (e.symm.injective (huw.trans hvu.symm) ▸ hv)⟩
              have hneC : (cosetCompl K).Nonempty := (subgroupCarrier_A2_nonempty hK_mem).2
              rw [hcos, setMaxMass_of_nonempty μ' (Finset.map_nonempty.mpr hneC), Finset.sup'_map]
              have hs1 : (cosetCompl K).sup' hneC ((fun x ↦ μ'.real {x}) ∘ ⇑(emb e.symm)) =
                  (cosetCompl K).sup' hneC (fun x ↦ μ.real {x}) :=
                Finset.sup'_congr hneC rfl fun x _ ↦ by
                  rw [Function.comp_apply, emb_apply, Measure.real_def,
                    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
                    ← Measure.real_def]
                  exact congrArg (fun s ↦ μ.real s) (by ext w; simp [e.symm_apply_eq])
              rw [hs1, ← setMaxMass_of_nonempty μ hneC, hzmax]
              conv_rhs =>
                rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
                  (measurableSet_singleton _), ← Measure.real_def]
              exact congrArg (fun s ↦ μ.real s) (by ext w; simp [e.symm_apply_eq])
      rw [← hasTrivialEquivalenceClass_map_addEquiv e.symm μ]
      exact case_le_fwd_norm μ' hmax' hle' hI1' hI2'
    · exfalso; linarith

end CaseLeQuarter

section CaseGtQuarterFwd

private lemma case_gt_fwd_ii2_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hW : InW μ H₁ K₁)
    (hall : ∀ K ∈ A2, ¬(H₁ ≤ K) → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) :
    HasTrivialEquivalenceClass μ := by
  have ha0_gt : 1 / 4 < μ.real {x₀} := by rwa [real_x0_eq_mass_zero, ← hmax]
  have htot := real_sum_eight μ
  obtain ⟨hw1, hw2, hw3⟩ := (inW_pair_four_iff μ mem_H₁_iff (by decide)
    (by rw [mem_K₁_iff]; decide) subgroupCarrier_K₁).mp hW
  have hx12 : x₁ + x₂ = x₄ := by decide
  have hx13 : x₁ + x₃ = x₅ := by decide
  have hx16 : x₁ + x₆ = x₇ := by decide
  rw [hx12] at hw1; rw [hx13] at hw2; rw [hx16] at hw3
  have hK5_half : μ.real (subgroupCarrier K₅ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₅ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hK6_half : μ.real (subgroupCarrier K₆ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hK7_half : μ.real (subgroupCarrier K₇ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₇ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hd2 : Disjoint H₂ K₂ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₂_iff]; decide)
  have hd3 : Disjoint H₃ K₃ := disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₃_iff]; decide)
  have hd4 : Disjoint H₂ K₄ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₄_iff]; decide)
  have hd15 : Disjoint H₁ K₅ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₅_iff]; decide)
  have hd16 : Disjoint H₁ K₆ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₆_iff]; decide)
  have hd17 : Disjoint H₁ K₇ := disjoint_of_mem_iff_not_mem mem_H₁_iff (by rw [mem_K₇_iff]; decide)
  have hnot1 : ¬(H₁ ≤ K₁) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₁_iff]; decide)
  have hnot5 : ¬(H₁ ≤ K₅) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₅_iff]; decide)
  have hnot6 : ¬(H₁ ≤ K₆) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₆_iff]; decide)
  have hnot7 : ¬(H₁ ≤ K₇) := fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
    (by rw [mem_K₇_iff]; decide)
  rw [hasTrivialEquivalenceClass_iff_systems]
  refine ⟨fun x_j ↦ Or.inl ((familyB_nonneg_iff μ x_j).not.mpr (not_le.mpr hgt) |> fun h ↦ by
      push Not at h; exact h), fun K hK x_j ↦ ?_, fun K hK x_j ↦ ?_⟩
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((familyC_no_solution_iff μ K₁_mem_A2 x_j).mpr (hall K₁ K₁_mem_A2 hnot1))
    · exact Or.inr (c_triv_of_two_pair μ H₂_mem_A1 K₂_mem_A2 hd2 mem_H₂_iff (p := x₁) (q := x₃)
        ((mem_K₂_iff x₀).mpr (Or.inl rfl)) ((mem_K₂_iff x₅).mpr (Or.inr (Or.inr (Or.inr rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₂]; decide) (by linarith)
        (by
          have ha : x₂ + x₀ = x₂ := by decide
          have hb : x₂ + x₅ = x₇ := by decide
          have hc : x₂ + x₁ = x₄ := by decide
          have hd : x₂ + x₃ = x₆ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j)
    · exact Or.inr (c_triv_of_two_pair μ H₃_mem_A1 K₃_mem_A2 hd3 mem_H₃_iff (p := x₁) (q := x₂)
        ((mem_K₃_iff x₀).mpr (Or.inl rfl)) ((mem_K₃_iff x₄).mpr (Or.inr (Or.inr (Or.inr rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₃]; decide) (by linarith)
        (by
          have ha : x₃ + x₀ = x₃ := by decide
          have hb : x₃ + x₄ = x₇ := by decide
          have hc : x₃ + x₁ = x₅ := by decide
          have hd : x₃ + x₂ = x₆ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j)
    · exact Or.inr (c_triv_of_two_pair μ H₂_mem_A1 K₄_mem_A2 hd4 mem_H₂_iff (p := x₁) (q := x₆)
        ((mem_K₄_iff x₀).mpr (Or.inl rfl)) ((mem_K₄_iff x₇).mpr (Or.inr (Or.inr (Or.inr rfl))))
        (by decide) (by decide) (by rw [subgroupCarrier_K₄]; decide) (by linarith)
        (by
          have ha : x₂ + x₀ = x₂ := by decide
          have hb : x₂ + x₇ = x₅ := by decide
          have hc : x₂ + x₁ = x₄ := by decide
          have hd : x₂ + x₆ = x₃ := by decide
          rw [ha, hb, hc, hd]
          linarith) x_j)
    · exact Or.inl ((familyC_no_solution_iff μ K₅_mem_A2 x_j).mpr (hall K₅ K₅_mem_A2 hnot5))
    · exact Or.inl ((familyC_no_solution_iff μ K₆_mem_A2 x_j).mpr (hall K₆ K₆_mem_A2 hnot6))
    · exact Or.inl ((familyC_no_solution_iff μ K₇_mem_A2 x_j).mpr (hall K₇ K₇_mem_A2 hnot7))
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (d_triv_of_inW μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 hW x_j)
    · refine Or.inl ((familyD_no_solution_iff μ K₂_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₅) (by rw [subgroupCarrier_K₂]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₂ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyD_no_solution_iff μ K₃_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₄) (by rw [subgroupCarrier_K₃]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₃ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · refine Or.inl ((familyD_no_solution_iff μ K₄_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₇) (by rw [subgroupCarrier_K₄]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₄ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · exact Or.inr (d_triv_of_half μ H₁_mem_A1 K₅_mem_A2 hd15 hK5_half x_j)
    · exact Or.inr (d_triv_of_half μ H₁_mem_A1 K₆_mem_A2 hd16 hK6_half x_j)
    · exact Or.inr (d_triv_of_half μ H₁_mem_A1 K₇_mem_A2 hd17 hK7_half x_j)

private lemma case_gt_fwd_ii3_norm (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hbal0 : μ.real {x₀} + μ.real {x₂} = μ.real {x₃} + μ.real {x₆})
    (hbal1 : μ.real {x₁} + μ.real {x₄} = μ.real {x₅} + μ.real {x₇})
    (hall : ∀ K ∈ A2, K ≠ K₁ → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) :
    HasTrivialEquivalenceClass μ := by
  have ha0_gt : 1 / 4 < μ.real {x₀} := by rwa [real_x0_eq_mass_zero, ← hmax]
  have ha0 : 0 ≤ μ.real {x₀} := measureReal_nonneg
  have ha1 : 0 ≤ μ.real {x₁} := measureReal_nonneg
  have ha2 : 0 ≤ μ.real {x₂} := measureReal_nonneg
  have ha3 : 0 ≤ μ.real {x₃} := measureReal_nonneg
  have ha4 : 0 ≤ μ.real {x₄} := measureReal_nonneg
  have ha5 : 0 ≤ μ.real {x₅} := measureReal_nonneg
  have ha6 : 0 ≤ μ.real {x₆} := measureReal_nonneg
  have ha7 : 0 ≤ μ.real {x₇} := measureReal_nonneg
  have hx_le := real_singleton_le_x0 hmax
  have htot := real_sum_eight μ
  have hK3_half : μ.real (subgroupCarrier K₃ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₃ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hK6_half : μ.real (subgroupCarrier K₆ : Set Z2Cube) = 1 / 2 := by
    rw [real_subgroupCarrier_four μ subgroupCarrier_K₆ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; linarith
  have hd3 : Disjoint H₃ K₃ := disjoint_of_mem_iff_not_mem mem_H₃_iff (by rw [mem_K₃_iff]; decide)
  have hd46 : Disjoint H₄ K₆ := disjoint_of_mem_iff_not_mem mem_H₄_iff (by rw [mem_K₆_iff]; decide)
  have inV_K2_or_C2 : InU μ (subgroupCarrier K₇) ∨ InU μ (cosetCompl K₇) →
      InV μ (subgroupCarrier K₂) ∨ InV μ (cosetCompl K₂) := by
    intro hU
    have hK2 : μ.real (subgroupCarrier K₂ : Set Z2Cube) =
        μ.real {x₀} + μ.real {x₁} + μ.real {x₃} + μ.real {x₅} :=
      real_subgroupCarrier_four μ subgroupCarrier_K₂ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hC2 : μ.real (cosetCompl K₂ : Set Z2Cube) =
        μ.real {x₂} + μ.real {x₄} + μ.real {x₆} + μ.real {x₇} :=
      real_cosetCompl_four μ cosetCompl_K₂ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rcases hU with hU7 | hUC7
    · rw [subgroupCarrier_K₇, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hU7
      dsimp only at hU7
      rcases hU7 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₅) (by rw [subgroupCarrier_K₂]; decide)
          (by rw [hK2]; linarith))
      · exfalso; linarith [hx_le x₃, hx_le x₄]
      · exfalso; linarith [hx_le x₃, hx_le x₅]
      · exact Or.inr (inV_of_mem (y := x₄) (by rw [cosetCompl_K₂]; decide)
          (by rw [hC2]; linarith))
    · rw [cosetCompl_K₇, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC7
      dsimp only at hUC7
      rcases hUC7 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₃) (by rw [subgroupCarrier_K₂]; decide)
          (by rw [hK2]; linarith))
      · exact Or.inr (inV_of_mem (y := x₇) (by rw [cosetCompl_K₂]; decide)
          (by rw [hC2]; linarith))
      · exact Or.inl (inV_of_mem (y := x₁) (by rw [subgroupCarrier_K₂]; decide)
          (by rw [hK2]; linarith))
      · exact Or.inr (inV_of_mem (y := x₂) (by rw [cosetCompl_K₂]; decide)
          (by rw [hC2]; linarith))
  have inV_K7_or_C7 : InU μ (subgroupCarrier K₂) ∨ InU μ (cosetCompl K₂) →
      InV μ (subgroupCarrier K₇) ∨ InV μ (cosetCompl K₇) := by
    intro hU
    have hK7 : μ.real (subgroupCarrier K₇ : Set Z2Cube) =
        μ.real {x₀} + μ.real {x₄} + μ.real {x₅} + μ.real {x₆} :=
      real_subgroupCarrier_four μ subgroupCarrier_K₇ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hC7 : μ.real (cosetCompl K₇ : Set Z2Cube) =
        μ.real {x₁} + μ.real {x₂} + μ.real {x₃} + μ.real {x₇} :=
      real_cosetCompl_four μ cosetCompl_K₇ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rcases hU with hU2 | hUC2
    · rw [subgroupCarrier_K₂, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hU2
      dsimp only at hU2
      rcases hU2 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₅) (by rw [subgroupCarrier_K₇]; decide)
          (by rw [hK7]; linarith))
      · exfalso; linarith
      · exact Or.inr (inV_of_mem (y := x₁) (by rw [cosetCompl_K₇]; decide)
          (by rw [hC7]; linarith))
      · exact Or.inl (inV_of_mem (y := x₀) (by rw [subgroupCarrier_K₇]; decide)
          (by rw [hK7]; linarith))
    · rw [cosetCompl_K₂, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC2
      dsimp only at hUC2
      rcases hUC2 with h | h | h | h
      · exact Or.inr (inV_of_mem (y := x₇) (by rw [cosetCompl_K₇]; decide)
          (by rw [hC7]; linarith))
      · exact Or.inl (inV_of_mem (y := x₆) (by rw [subgroupCarrier_K₇]; decide)
          (by rw [hK7]; linarith))
      · exact Or.inl (inV_of_mem (y := x₄) (by rw [subgroupCarrier_K₇]; decide)
          (by rw [hK7]; linarith))
      · exact Or.inr (inV_of_mem (y := x₂) (by rw [cosetCompl_K₇]; decide)
          (by rw [hC7]; linarith))
  have inV_K4_or_C4 : InU μ (subgroupCarrier K₅) ∨ InU μ (cosetCompl K₅) →
      InV μ (subgroupCarrier K₄) ∨ InV μ (cosetCompl K₄) := by
    intro hU
    have hK4 : μ.real (subgroupCarrier K₄ : Set Z2Cube) =
        μ.real {x₀} + μ.real {x₁} + μ.real {x₆} + μ.real {x₇} :=
      real_subgroupCarrier_four μ subgroupCarrier_K₄ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hC4 : μ.real (cosetCompl K₄ : Set Z2Cube) =
        μ.real {x₂} + μ.real {x₃} + μ.real {x₄} + μ.real {x₅} :=
      real_cosetCompl_four μ cosetCompl_K₄ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rcases hU with hU5 | hUC5
    · rw [subgroupCarrier_K₅, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hU5
      dsimp only at hU5
      rcases hU5 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₇) (by rw [subgroupCarrier_K₄]; decide)
          (by rw [hK4]; linarith))
      · exact Or.inr (inV_of_mem (y := x₄) (by rw [cosetCompl_K₄]; decide)
          (by rw [hC4]; linarith))
      · exact Or.inr (inV_of_mem (y := x₃) (by rw [cosetCompl_K₄]; decide)
          (by rw [hC4]; linarith))
      · exfalso; linarith
    · rw [cosetCompl_K₅, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC5
      dsimp only at hUC5
      rcases hUC5 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₆) (by rw [subgroupCarrier_K₄]; decide)
          (by rw [hK4]; linarith))
      · exact Or.inr (inV_of_mem (y := x₅) (by rw [cosetCompl_K₄]; decide)
          (by rw [hC4]; linarith))
      · exact Or.inr (inV_of_mem (y := x₂) (by rw [cosetCompl_K₄]; decide)
          (by rw [hC4]; linarith))
      · exact Or.inl (inV_of_mem (y := x₁) (by rw [subgroupCarrier_K₄]; decide)
          (by rw [hK4]; linarith))
  have inV_K5_or_C5 : InU μ (subgroupCarrier K₄) ∨ InU μ (cosetCompl K₄) →
      InV μ (subgroupCarrier K₅) ∨ InV μ (cosetCompl K₅) := by
    intro hU
    have hK5 : μ.real (subgroupCarrier K₅ : Set Z2Cube) =
        μ.real {x₀} + μ.real {x₃} + μ.real {x₄} + μ.real {x₇} :=
      real_subgroupCarrier_four μ subgroupCarrier_K₅ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hC5 : μ.real (cosetCompl K₅ : Set Z2Cube) =
        μ.real {x₁} + μ.real {x₂} + μ.real {x₅} + μ.real {x₆} :=
      real_cosetCompl_four μ cosetCompl_K₅ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rcases hU with hU4 | hUC4
    · rw [subgroupCarrier_K₄, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hU4
      dsimp only at hU4
      rcases hU4 with h | h | h | h
      · exact Or.inl (inV_of_mem (y := x₇) (by rw [subgroupCarrier_K₅]; decide)
          (by rw [hK5]; linarith))
      · exfalso; linarith [hx_le x₃]
      · exact Or.inr (inV_of_mem (y := x₁) (by rw [cosetCompl_K₅]; decide)
          (by rw [hC5]; linarith))
      · exfalso; linarith [hx_le x₃, hx_le x₄]
    · rw [cosetCompl_K₄, inU_four_iff μ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)] at hUC4
      dsimp only at hUC4
      rcases hUC4 with h | h | h | h
      · exact Or.inr (inV_of_mem (y := x₅) (by rw [cosetCompl_K₅]; decide)
          (by rw [hC5]; linarith))
      · exact Or.inl (inV_of_mem (y := x₄) (by rw [subgroupCarrier_K₅]; decide)
          (by rw [hK5]; linarith))
      · exact Or.inl (inV_of_mem (y := x₃) (by rw [subgroupCarrier_K₅]; decide)
          (by rw [hK5]; linarith))
      · exact Or.inr (inV_of_mem (y := x₂) (by rw [cosetCompl_K₅]; decide)
          (by rw [hC5]; linarith))
  have hne21 : K₂ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₁).mp ((mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl)))
    rw [mem_K₁_iff] at h1; revert h1; decide
  have hne31 : K₃ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₁).mp ((mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl)))
    rw [mem_K₁_iff] at h1; revert h1; decide
  have hne41 : K₄ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₁).mp ((mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl)))
    rw [mem_K₁_iff] at h1; revert h1; decide
  have hne51 : K₅ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₄).mp
      ((mem_K₅_iff x₄).mpr (Or.inr (Or.inr (Or.inl rfl))))
    rw [mem_K₁_iff] at h1; revert h1; decide
  have hne61 : K₆ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₅).mp
      ((mem_K₆_iff x₅).mpr (Or.inr (Or.inr (Or.inl rfl))))
    rw [mem_K₁_iff] at h1; revert h1; decide
  have hne71 : K₇ ≠ K₁ := fun h ↦ by
    have h1 := (AddSubgroup.ext_iff.mp h x₄).mp ((mem_K₇_iff x₄).mpr (Or.inr (Or.inl rfl)))
    rw [mem_K₁_iff] at h1; revert h1; decide
  rw [hasTrivialEquivalenceClass_iff_systems]
  refine ⟨fun x_j ↦ Or.inl ((familyB_nonneg_iff μ x_j).not.mpr (not_le.mpr hgt) |> fun h ↦ by
      push Not at h; exact h), fun K hK x_j ↦ ?_, fun K hK x_j ↦ ?_⟩
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (c_triv_of_two_pair μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 mem_H₁_iff
        (p := x₃) (q := x₆)
        ((mem_K₁_iff x₀).mpr (Or.inl rfl)) ((mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl)))
        (by decide) (by decide) (by rw [subgroupCarrier_K₁]; decide) hbal0
        (by
          have ha : x₁ + x₀ = x₁ := by decide
          have hb : x₁ + x₂ = x₄ := by decide
          have hc : x₁ + x₃ = x₅ := by decide
          have hd : x₁ + x₆ = x₇ := by decide
          rw [ha, hb, hc, hd]
          exact hbal1) x_j)
    · exact Or.inl ((familyC_no_solution_iff μ K₂_mem_A2 x_j).mpr (hall K₂ K₂_mem_A2 hne21))
    · exact Or.inl ((familyC_no_solution_iff μ K₃_mem_A2 x_j).mpr (hall K₃ K₃_mem_A2 hne31))
    · exact Or.inl ((familyC_no_solution_iff μ K₄_mem_A2 x_j).mpr (hall K₄ K₄_mem_A2 hne41))
    · exact Or.inl ((familyC_no_solution_iff μ K₅_mem_A2 x_j).mpr (hall K₅ K₅_mem_A2 hne51))
    · exact Or.inl ((familyC_no_solution_iff μ K₆_mem_A2 x_j).mpr (hall K₆ K₆_mem_A2 hne61))
    · exact Or.inl ((familyC_no_solution_iff μ K₇_mem_A2 x_j).mpr (hall K₇ K₇_mem_A2 hne71))
  · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ((familyD_no_solution_iff μ K₁_mem_A2 x_j).mpr (Or.inl ?_))
      exact inV_of_mem (y := x₂) (by rw [subgroupCarrier_K₁]; decide)
        (by rw [real_subgroupCarrier_four μ subgroupCarrier_K₁ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; linarith)
    · exact Or.inl ((familyD_no_solution_iff μ K₂_mem_A2 x_j).mpr
        (inV_K2_or_C2 (hall K₇ K₇_mem_A2 hne71)))
    · exact Or.inr (d_triv_of_half μ H₃_mem_A1 K₃_mem_A2 hd3 hK3_half x_j)
    · exact Or.inl ((familyD_no_solution_iff μ K₄_mem_A2 x_j).mpr
        (inV_K4_or_C4 (hall K₅ K₅_mem_A2 hne51)))
    · exact Or.inl ((familyD_no_solution_iff μ K₅_mem_A2 x_j).mpr
        (inV_K5_or_C5 (hall K₄ K₄_mem_A2 hne41)))
    · exact Or.inr (d_triv_of_half μ H₄_mem_A1 K₆_mem_A2 hd46 hK6_half x_j)
    · exact Or.inl ((familyD_no_solution_iff μ K₇_mem_A2 x_j).mpr
        (inV_K7_or_C7 (hall K₂ K₂_mem_A2 hne21)))

/-- Forward direction of Theorem 4 when $a_{\max} > 1/4$: `SatisfiesMainConditions μ`
implies `HasTrivialEquivalenceClass μ`. -/
theorem case_gt_fwd (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (hmax : maxMass μ = mass μ 0) (hgt : maxMass μ > 1 / 4)
    (hS : SatisfiesMainConditions μ) :
    HasTrivialEquivalenceClass μ := by
  rw [satisfiesMainConditions_iff] at hS
  rcases hS with ⟨X₁, hX₁, X₂, hX₂, hdisj, ⟨hle, _, _⟩ | ⟨_, hII⟩⟩
  · exfalso; linarith
  · rcases hII with hII1 | hII2 | hII3 | hII4
    · rw [condII1_iff] at hII1
      rw [hasTrivialEquivalenceClass_iff_systems]
      refine ⟨fun x_j ↦ Or.inl ((familyB_nonneg_iff μ x_j).not.mpr (not_le.mpr hgt) |> fun h ↦ by
          push Not at h; exact h),
        fun K hK x_j ↦ Or.inl ((familyC_no_solution_iff μ hK x_j).mpr (hII1 K hK).1),
        fun K hK x_j ↦ Or.inl ((familyD_no_solution_iff μ hK x_j).mpr (hII1 K hK).2)⟩
    · rw [condII2_iff] at hII2
      rcases hII2 with ⟨⟨K, hK, hnle, hW⟩, hall⟩
      have hdisjK : Disjoint X₁ K := (not_le_iff_disjoint_A1_A2 K hX₁).mp hnle
      obtain ⟨e, he1, he2⟩ := exists_addEquiv_H1_K1 hX₁ hK hdisjK
      let μ' := μ.map e.symm
      have : IsProbabilityMeasure μ' := isProbabilityMeasure_map_addEquiv e.symm μ
      have hmax' : maxMass μ' = mass μ' 0 := by
        rw [maxMass_map_addEquiv, mass_zero_map_addEquiv, hmax]
      have hgt' : maxMass μ' > 1 / 4 := by rwa [maxMass_map_addEquiv]
      have hW' : InW μ' H₁ K₁ := by
        rw [← symm_map_addEquiv_eq e he1, ← symm_map_addEquiv_eq e he2, inW_map_addEquiv]; exact hW
      have hall' : ∀ L ∈ A2, ¬(H₁ ≤ L) → InU μ' (subgroupCarrier L) ∨ InU μ' (cosetCompl L) := by
        intro L hL hnleL
        let L' := L.map e.toAddMonoidHom
        have hL' : L' ∈ A2 := map_addEquiv_mem_A2 e hL
        have hnleL' : ¬(X₁ ≤ L') := fun hle ↦ hnleL fun z hz ↦ by
          have h1 : e z ∈ X₁ := by rw [← he1]; exact ⟨z, hz, rfl⟩
          have h2 := hle h1; rcases h2 with ⟨w, hw, hwe⟩; exact e.injective hwe ▸ hw
        have hL_eq : L = L'.map e.symm.toAddMonoidHom := by ext w; simp [L']
        rw [hL_eq, inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv]
        exact hall L' hL' hnleL'
      rw [← hasTrivialEquivalenceClass_map_addEquiv e.symm μ]
      exact case_gt_fwd_ii2_norm μ' hmax' hgt' hW' hall'
    · rw [condII3_iff] at hII3
      rcases hII3 with ⟨⟨E, hEX₂, hEcard, hEeq⟩, hall⟩
      obtain ⟨e₁, he1, he2⟩ := exists_addEquiv_H1_K1 hX₁ hX₂ hdisj
      let μ₁ := μ.map e₁.symm
      have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_addEquiv e₁.symm μ
      have hE_sub1 : ∀ x ∈ E.map (emb e₁.symm), x ∈ K₁ := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨w, hw, rfl⟩
        rw [← symm_map_addEquiv_eq e₁ he2]; exact ⟨w, hEX₂ w hw, rfl⟩
      have hE_eq1 : ∀ g ∈ H₁,
          μ₁.real ((E.map (emb e₁.symm)).image (fun x ↦ g + x) : Set Z2Cube) =
          μ₁.real ((subgroupCarrier K₁ \ E.map (emb e₁.symm)).image
            (fun x ↦ g + x) : Set Z2Cube) := fun g hg ↦ by
        rw [← symm_map_addEquiv_eq e₁ he1] at hg
        rcases hg with ⟨w, hw, rfl⟩
        dsimp only [AddEquiv.coe_toAddMonoidHom]
        have heq := hEeq w hw
        have himg_l : (E.map (emb e₁.symm)).image (fun x ↦ e₁.symm w + x) =
            (E.image (fun x ↦ w + x)).map (emb e₁.symm) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_map, emb_apply]
          exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨w + u, ⟨u, hu, rfl⟩,
              by rw [map_add]; exact hu'⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨e₁.symm u, ⟨u, hu, rfl⟩,
              by rw [← map_add]; exact hu'⟩⟩
        have hsdiff : subgroupCarrier K₁ \ E.map (emb e₁.symm) =
            (subgroupCarrier X₂ \ E).map (emb e₁.symm) := by
          rw [← symm_map_addEquiv_eq e₁ he2]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_map, emb_apply,
            mem_subgroupCarrier_iff, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hn⟩
            exact ⟨u, ⟨hu, fun hue ↦ hn ⟨u, hue, rfl⟩⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hnu⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ hnu (e₁.symm.injective hvu ▸ hv)⟩
        have himg_r : (subgroupCarrier K₁ \ E.map (emb e₁.symm)).image
            (fun x ↦ e₁.symm w + x) =
            ((subgroupCarrier X₂ \ E).image (fun x ↦ w + x)).map (emb e₁.symm) := by
          rw [hsdiff]
          ext z
          simp only [Finset.mem_image, Finset.mem_map, emb_apply]
          exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨w + u, ⟨u, hu, rfl⟩,
              by rw [map_add]; exact hu'⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨e₁.symm u, ⟨u, hu, rfl⟩,
              by rw [← map_add]; exact hu'⟩⟩
        have hmeas : ∀ S : Finset Z2Cube,
            μ₁.real (S.map (emb e₁.symm) : Set Z2Cube) = μ.real (S : Set Z2Cube) :=
          fun S ↦ by
            rw [Finset.coe_map, coe_emb, Measure.real_def,
              Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
              Set.preimage_image_eq _ e₁.symm.injective, Measure.real_def]
        rw [himg_l, himg_r, hmeas, hmeas]
        exact heq
      obtain ⟨v, hv_mem, hv0, hv_eq⟩ := exists_two_subset_x0 μ₁
        ((mem_A2_iff_card K₁).mp K₁_mem_A2) (E.map (emb e₁.symm)) hE_sub1
        (by rw [Finset.card_map, hEcard]) hE_eq1
      have hv_cases : v = x₂ ∨ v = x₃ ∨ v = x₆ := by
        rw [subgroupCarrier_K₁] at hv_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        exact hv_mem.resolve_left hv0
      obtain ⟨e₂, he2H, he2K, hex2⟩ := exists_addEquiv_fix_H1_K1_pair hv_cases
      let μ' := μ₁.map e₂.symm
      have : IsProbabilityMeasure μ' := isProbabilityMeasure_map_addEquiv e₂.symm μ₁
      have hmax' : maxMass μ' = mass μ' 0 := by
        rw [maxMass_map_addEquiv, maxMass_map_addEquiv, mass_zero_map_addEquiv,
          mass_zero_map_addEquiv, hmax]
      have hgt' : maxMass μ' > 1 / 4 := by rwa [maxMass_map_addEquiv, maxMass_map_addEquiv]
      have he0 : e₂ x₀ = x₀ := by rw [x₀_eq_zero, map_zero]
      have hdiff_sub : subgroupCarrier K₁ \ {x₀, v} =
          ((subgroupCarrier K₁ \ {x₀, x₂} : Finset Z2Cube).map (emb e₂)) := by
        have himgK : (subgroupCarrier K₁).map (emb e₂) = subgroupCarrier K₁ := by
          rw [← subgroupCarrier_map_addEquiv e₂ K₁, he2K]
        have hpair : ({x₀, v} : Finset Z2Cube) =
            ({x₀, x₂} : Finset Z2Cube).map (emb e₂) := by
          ext z; simp [emb_apply, he0, hex2]
        conv_lhs => rw [← himgK, hpair, ← Finset.map_sdiff]
      have hdiff_eq : subgroupCarrier K₁ \ {x₀, x₂} = {x₃, x₆} := by
        rw [subgroupCarrier_K₁]; decide
      rw [hdiff_eq] at hdiff_sub
      have hbal_step : ∀ g ∈ H₁,
          μ'.real (({x₀, x₂} : Finset Z2Cube).image (fun x ↦ g + x) : Set Z2Cube) =
          μ'.real (({x₃, x₆} : Finset Z2Cube).image (fun x ↦ g + x) : Set Z2Cube) := fun g hg ↦ by
        have hg' : e₂ g ∈ H₁ := by rw [← he2H]; exact ⟨g, hg, rfl⟩
        have hb := hv_eq (e₂ g) hg'
        have heq_l : ({x₀, v} : Finset Z2Cube).image (fun x ↦ e₂ g + x) =
            (({x₀, x₂} : Finset Z2Cube).image (fun x ↦ g + x)).map (emb e₂) := by
          ext z; simp only [Finset.mem_image, Finset.mem_map, emb_apply,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact ⟨g + x₀, ⟨x₀, Or.inl rfl, rfl⟩, by rw [map_add, he0]⟩
            · exact ⟨g + x₂, ⟨x₂, Or.inr rfl, rfl⟩, by rw [map_add, hex2]⟩
          · rintro ⟨_, ⟨u, rfl | rfl, rfl⟩, rfl⟩
            · exact ⟨x₀, Or.inl rfl, by rw [map_add, he0]⟩
            · exact ⟨v, Or.inr rfl, by rw [map_add, hex2]⟩
        have heq_r : (subgroupCarrier K₁ \ {x₀, v}).image (fun x ↦ e₂ g + x) =
            (({x₃, x₆} : Finset Z2Cube).image (fun x ↦ g + x)).map (emb e₂) := by
          rw [hdiff_sub]
          ext z; simp only [Finset.mem_image, Finset.mem_map, emb_apply]
          exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨g + u, ⟨u, hu, rfl⟩, by rw [map_add]; exact hu'⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ↦ ⟨e₂ u, ⟨u, hu, rfl⟩, by rw [← map_add]; exact hu'⟩⟩
        have hmeas_e2 : ∀ S : Finset Z2Cube,
            μ₁.real ((S.map (emb e₂) : Finset Z2Cube) : Set Z2Cube) =
              μ'.real (S : Set Z2Cube) := fun S ↦ by
          have hset : (⇑e₂ '' (S : Set Z2Cube)) = (⇑e₂.symm ⁻¹' (S : Set Z2Cube)) := by
            ext w; simp only [Set.mem_image, Set.mem_preimage, Finset.mem_coe]
            exact ⟨fun ⟨a, ha, hae⟩ ↦ by rw [← hae, e₂.symm_apply_apply]; exact ha,
              fun hw ↦ ⟨e₂.symm w, hw, e₂.apply_symm_apply w⟩⟩
          rw [Finset.coe_map, coe_emb, hset]
          conv_rhs =>
            dsimp only [μ']
            rw [Measure.real_def,
              Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
              ← Measure.real_def]
        rw [heq_l, heq_r, hmeas_e2, hmeas_e2] at hb; exact hb
      have hbal0 : μ'.real {x₀} + μ'.real {x₂} = μ'.real {x₃} + μ'.real {x₆} := by
        have hb := hbal_step x₀ ((mem_H₁_iff x₀).mpr (Or.inl rfl))
        have h1 : ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₂} := by decide
        have h2 : ({x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₃, x₆} := by decide
        rw [h1, h2, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
          sum_finset_two _ (by decide), sum_finset_two _ (by decide)] at hb
        exact hb
      have hbal1 : μ'.real {x₁} + μ'.real {x₄} = μ'.real {x₅} + μ'.real {x₇} := by
        have hb := hbal_step x₁ ((mem_H₁_iff x₁).mpr (Or.inr rfl))
        have h1 : ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₁ + x) = {x₁, x₄} := by decide
        have h2 : ({x₃, x₆} : Finset Z2Cube).image (fun x ↦ x₁ + x) = {x₅, x₇} := by decide
        rw [h1, h2, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
          sum_finset_two _ (by decide), sum_finset_two _ (by decide)] at hb
        exact hb
      have hall' : ∀ K ∈ A2, K ≠ K₁ → InU μ' (subgroupCarrier K) ∨ InU μ' (cosetCompl K) := by
        intro K hK hne
        let K' := (K.map e₂.toAddMonoidHom).map e₁.toAddMonoidHom
        have hK'_mem : K' ∈ A2 := map_addEquiv_mem_A2 e₁ (map_addEquiv_mem_A2 e₂ hK)
        have hne' : K' ≠ X₂ := fun heq ↦ hne (by
          ext z
          have h1 : z ∈ K ↔ e₁ (e₂ z) ∈ K' := by
            simp only [K', AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
            exact ⟨fun h ↦ ⟨e₂ z, ⟨z, h, rfl⟩, rfl⟩,
              fun ⟨w, ⟨u, hu, huw⟩, hw⟩ ↦ e₂.injective (huw.trans (e₁.injective hw)) ▸ hu⟩
          have h2 : e₁ (e₂ z) ∈ X₂ ↔ e₂ z ∈ K₁ := by
            rw [← he2]
            simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
            exact ⟨fun ⟨w, hw, hwz⟩ ↦ e₁.injective hwz ▸ hw, fun h ↦ ⟨e₂ z, h, rfl⟩⟩
          have h3 : e₂ z ∈ K₁ ↔ z ∈ K₁ := by
            conv_lhs => rw [← he2K]
            simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
            exact ⟨fun ⟨w, hw, hwz⟩ ↦ e₂.injective hwz ▸ hw, fun h ↦ ⟨z, h, rfl⟩⟩
          rw [h1, heq, h2, h3])
        have hK_eq : K = (K'.map e₁.symm.toAddMonoidHom).map e₂.symm.toAddMonoidHom := by
          ext z; simp [K']
        rw [hK_eq, inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv,
          inU_subgroup_map_addEquiv, inU_cosetCompl_map_addEquiv]
        exact hall K' hK'_mem hne'
      rw [← hasTrivialEquivalenceClass_map_addEquiv e₁.symm μ,
        ← hasTrivialEquivalenceClass_map_addEquiv e₂.symm μ₁]
      exact case_gt_fwd_ii3_norm μ' hmax' hgt' hbal0 hbal1 hall'
    · rw [condII4_iff] at hII4
      rcases hII4 with ⟨hProj, hV_ne, hU_all⟩
      rw [hasTrivialEquivalenceClass_iff_systems]
      refine ⟨fun x_j ↦ Or.inl ((familyB_nonneg_iff μ x_j).not.mpr (not_le.mpr hgt) |> fun h ↦ by
          push Not at h; exact h),
        fun K hK x_j ↦ Or.inl ((familyC_no_solution_iff μ hK x_j).mpr (hU_all K hK)),
        fun K hK x_j ↦ ?_⟩
      by_cases hKX : K = X₂
      · subst hKX
        exact Or.inr ((familyD_trivial_iff μ hX₁ hK hdisj x_j).mpr (Or.inl hProj))
      · exact Or.inl ((familyD_no_solution_iff μ hK x_j).mpr (hV_ne K hK hKX))

end CaseGtQuarterFwd

end Papers.arxiv_2212_05325
