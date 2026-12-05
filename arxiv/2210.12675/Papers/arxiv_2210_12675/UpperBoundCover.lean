module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.UpperBoundDefs

/-!
# Geodesic Validity and Boundary Coverage of the Three-Stage Cover (`4 ≤ r`)

This module verifies that every walk in `butterflyUpperCover r hr` (for `4 ≤ r`) is a geodesic
of `butterflyGraph r` and that `butterflyUpperCover r hr` covers every boundary vertex at level
`0` (`normalU r k`) and level `r` (`normalW r k`), corresponding to
 of Paul Manuel, Sandi Klavžar, R. Prabha, and Andrew
Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0).

## Main declarations

* `isGeodesic_of_mem_butterflyUpperCover`, `covers_boundary_u`, `covers_boundary_w`.

## Source correspondence

Corresponds to geodesic validity and boundary coverage in
 of
`geodesic_cover_problem.tex`.

## Formalization notes

The Stage 1–3 construction already holds for `4 ≤ r`, with `ℓ = ⌊2^(4-3)/3⌋ = 0` at `r = 4`.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Geodesic Validity of Stages 1–3 -/

section GeodesicValidity

private lemma isGeodesic_stage1 (r : ℕ) (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage1Finset r hr) : p.2.2.IsGeodesic := by
  have h4 := two_pow_sub_one_eq_four_mul hr
  rcases mem_stage1Finset_iff.mp hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [stage1LeftWalk_def]
    refine isGeodesic_walkThroughU (by omega) ?_
    have hred : wColor r ⟨j.1, by have := two_pow_eq_eight_mul hr; omega⟩ = .red := by
      rw [wColor_eq_red_iff, h4]; dsimp; omega
    have hblue : wColor r ⟨j.1 + 4 * 2 ^ (r - 3),
        by have := two_pow_eq_eight_mul hr; omega⟩ = .blue := by
      rw [wColor_eq_blue_iff, h4]; dsimp; omega
    simp [hred, hblue]
  · rw [stage1RightWalk_def]
    refine isGeodesic_walkThroughU (by omega) ?_
    have hblue : wColor r ⟨7 * 2 ^ (r - 3) + j.1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .blue := by
      rw [wColor_eq_blue_iff, h4]; dsimp; omega
    have hred : wColor r ⟨3 * 2 ^ (r - 3) + j.1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .red := by
      rw [wColor_eq_red_iff, h4]; dsimp; omega
    simp [hblue, hred]

private lemma isGeodesic_stage2 (r : ℕ) (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage2Finset r hr) : p.2.2.IsGeodesic := by
  have hev := even_two_pow_sub_three hr
  rcases mem_stage2Finset_iff.mp hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [stage2LeftWalk_def]
    refine isGeodesic_walkThroughW (by omega) ?_
    have hblue : uColor r ⟨2 ^ (r - 3) + 2 * j.1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .blue :=
      (uColor_eq_blue_iff _ _).mpr (even_two_mul_of_even hev j.1)
    have hred : uColor r ⟨2 ^ (r - 3) + 2 * j.1 + 1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .red :=
      (uColor_eq_red_iff _ _).mpr (odd_two_mul_add_one_of_even hev j.1)
    simp [hblue, hred]
  · rw [stage2RightWalk_def]
    refine isGeodesic_walkThroughW (by omega) ?_
    have hev5 : Even (5 * 2 ^ (r - 3)) := Even.mul_left hev 5
    have hred : uColor r ⟨5 * 2 ^ (r - 3) + 2 * j.1 + 1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .red :=
      (uColor_eq_red_iff _ _).mpr (odd_two_mul_add_one_of_even hev5 j.1)
    have hblue : uColor r ⟨5 * 2 ^ (r - 3) + 2 * j.1,
        by have := two_pow_eq_eight_mul hr; omega⟩ = .blue :=
      (uColor_eq_blue_iff _ _).mpr (even_two_mul_of_even hev5 j.1)
    simp [hred, hblue]

private lemma isGeodesic_stage3 (r : ℕ) (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage3Finset r hr) : p.2.2.IsGeodesic := by
  rcases mem_stage3Finset_iff.mp hp with hpCore | hpRem
  · rcases mem_stage3CoreFinset_iff.mp hpCore with
        (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [stage3Block1_def]; exact isGeodesic_walkThroughU (by omega) (by simp)
    · rw [stage3Block2_def]; exact isGeodesic_walkThroughW (by omega) (by simp)
    · rw [stage3Block3_def]; exact isGeodesic_walkThroughW (by omega) (by simp)
    · rw [stage3Block4_def]; exact isGeodesic_walkThroughU (by omega) (by simp)
  · by_cases hmod : 2 ^ (r - 3) % 3 = 2
    · rcases (mem_stage3RemFinset_iff_of_mod_eq_two hmod).mp hpRem with rfl | rfl | rfl
      · rw [stage3RemA_def]; exact isGeodesic_walkThroughU (by omega) (by simp)
      · rw [stage3RemB_def]; exact isGeodesic_walkThroughW (by omega) (by simp)
      · rw [stage3RemC_def]; exact isGeodesic_walkThroughU (by omega) (by simp)
    · rcases (mem_stage3RemFinset_iff_of_mod_ne_two hmod).mp hpRem with rfl | rfl
      · rw [stage3RemA_def]; exact isGeodesic_walkThroughU (by omega) (by simp)
      · rw [stage3RemNil_def]; exact Walk.isGeodesic_nil

/-- Every walk in `butterflyUpperCover r hr` is a geodesic of `butterflyGraph r`. -/
theorem isGeodesic_of_mem_butterflyUpperCover (r : ℕ) (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ butterflyUpperCover r hr) : p.2.2.IsGeodesic := by
  rcases mem_butterflyUpperCover_iff.mp hp with (hp1 | hp2) | hp3
  · exact isGeodesic_stage1 r hr hp1
  · exact isGeodesic_stage2 r hr hp2
  · exact isGeodesic_stage3 r hr hp3

end GeodesicValidity

/-! ### 2. Boundary Coverage of Level `0` and Level `r` -/

section BoundaryCoverage

private lemma mem_stage3_b1 {r : ℕ} (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block1 r hr i ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr (Or.inl (mem_stage3CoreFinset_iff.mpr
    (Or.inl (Or.inl ⟨i, rfl⟩))))

private lemma mem_stage3_b2 {r : ℕ} (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block2 r hr i ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr (Or.inl (mem_stage3CoreFinset_iff.mpr
    (Or.inl (Or.inr ⟨i, rfl⟩))))

private lemma mem_stage3_b3 {r : ℕ} (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block3 r hr i ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr (Or.inl (mem_stage3CoreFinset_iff.mpr
    (Or.inr (Or.inl ⟨i, rfl⟩))))

private lemma mem_stage3_b4 {r : ℕ} (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block4 r hr i ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr (Or.inl (mem_stage3CoreFinset_iff.mpr
    (Or.inr (Or.inr ⟨i, rfl⟩))))

private lemma mem_stage3_remA {r : ℕ} (hr : 4 ≤ r) : stage3RemA r hr ∈ stage3Finset r hr := by
  by_cases hmod : 2 ^ (r - 3) % 3 = 2
  · exact mem_stage3Finset_iff.mpr
      (Or.inr ((mem_stage3RemFinset_iff_of_mod_eq_two hmod).mpr (Or.inl rfl)))
  · exact mem_stage3Finset_iff.mpr
      (Or.inr ((mem_stage3RemFinset_iff_of_mod_ne_two hmod).mpr (Or.inl rfl)))

private lemma mem_stage3_remNil {r : ℕ} (hr : 4 ≤ r) (hmod : ¬ 2 ^ (r - 3) % 3 = 2) :
    stage3RemNil r hr ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr
    (Or.inr ((mem_stage3RemFinset_iff_of_mod_ne_two hmod).mpr (Or.inr rfl)))

private lemma mem_stage3_remB {r : ℕ} (hr : 4 ≤ r) (hmod : 2 ^ (r - 3) % 3 = 2) :
    stage3RemB r hr hmod ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr
    (Or.inr ((mem_stage3RemFinset_iff_of_mod_eq_two hmod).mpr (Or.inr (Or.inl rfl))))

private lemma mem_stage3_remC {r : ℕ} (hr : 4 ≤ r) (hmod : 2 ^ (r - 3) % 3 = 2) :
    stage3RemC r hr hmod ∈ stage3Finset r hr :=
  mem_stage3Finset_iff.mpr
    (Or.inr ((mem_stage3RemFinset_iff_of_mod_eq_two hmod).mpr (Or.inr (Or.inr rfl))))

private lemma covers_u_stage3 {r : ℕ} (hr : 4 ≤ r) (k : Fin (2 ^ r))
    (hlo : 3 * 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 5 * 2 ^ (r - 3)) :
    ∃ p ∈ stage3Finset r hr, normalU r k ∈ p.2.2.support := by
  let ℓ := 2 ^ (r - 3) / 3
  rcases Nat.even_or_odd k.1 with hev | hodd
  · obtain ⟨j, hj⟩ := exists_uBlueIdx_eq hr hlo hhi hev; rw [← hj]
    by_cases hj1 : j.1 < ℓ
    · refine ⟨stage3Block2 r hr ⟨j.1, hj1⟩, mem_stage3_b2 hr _, ?_⟩
      rw [stage3Block2_def]; exact mem_walkThroughW_right _ _ _ rfl
    · by_cases hj2 : j.1 < 2 * ℓ
      · refine ⟨stage3Block4 r hr ⟨j.1 - ℓ, by omega⟩, mem_stage3_b4 hr _, ?_⟩
        rw [stage3Block4_def]
        exact mem_walkThroughU_mid _ _ _ (by simp [ℓ]; omega)
      · by_cases hj3 : j.1 < 3 * ℓ
        · refine ⟨stage3Block3 r hr ⟨j.1 - 2 * ℓ, by omega⟩, mem_stage3_b3 hr _, ?_⟩
          rw [stage3Block3_def]
          exact mem_walkThroughW_left _ _ _ (by simp [ℓ]; omega)
        · by_cases hmod : 2 ^ (r - 3) % 3 = 2
          · by_cases hj4 : j.1 = 3 * ℓ
            · refine ⟨stage3RemB r hr hmod, mem_stage3_remB hr hmod, ?_⟩
              rw [stage3RemB_def]
              exact mem_walkThroughW_right _ _ _ (by simp; omega)
            · refine ⟨stage3RemC r hr hmod, mem_stage3_remC hr hmod, ?_⟩
              rw [stage3RemC_def]
              exact mem_walkThroughU_mid _ _ _ (by simp; omega)
          · have hj4 : j.1 = 3 * ℓ := by rcases mod_three_two_pow_sub_three r with h1 | h2 <;> omega
            refine ⟨stage3RemNil r hr, mem_stage3_remNil hr hmod, ?_⟩
            have hj_eq : (⟨3 * ℓ, three_mul_div_three_lt⟩ : Fin (2 ^ (r - 3))) = j :=
              Fin.ext hj4.symm
            rw [stage3RemNil_def, hj_eq]; exact Walk.start_mem_support _
  · obtain ⟨j, hj⟩ := exists_uRedIdx_eq hr hlo hhi hodd; rw [← hj]
    by_cases hj1 : j.1 < ℓ
    · refine ⟨stage3Block1 r hr ⟨j.1, hj1⟩, mem_stage3_b1 hr _, ?_⟩
      rw [stage3Block1_def]; exact mem_walkThroughU_mid _ _ _ rfl
    · by_cases hj2 : j.1 < 2 * ℓ
      · refine ⟨stage3Block2 r hr ⟨j.1 - ℓ, by omega⟩, mem_stage3_b2 hr _, ?_⟩
        rw [stage3Block2_def]
        exact mem_walkThroughW_left _ _ _ (by simp [ℓ]; omega)
      · by_cases hj3 : j.1 < 3 * ℓ
        · refine ⟨stage3Block3 r hr ⟨j.1 - 2 * ℓ, by omega⟩, mem_stage3_b3 hr _, ?_⟩
          rw [stage3Block3_def]
          exact mem_walkThroughW_right _ _ _ (by simp [ℓ]; omega)
        · by_cases hj4 : j.1 = 3 * ℓ
          · refine ⟨stage3RemA r hr, mem_stage3_remA hr, ?_⟩
            rw [stage3RemA_def]
            exact mem_walkThroughU_mid _ _ _ (by simp; omega)
          · have hmod : 2 ^ (r - 3) % 3 = 2 := by
              rcases mod_three_two_pow_sub_three r with h1 | h2 <;> omega
            refine ⟨stage3RemB r hr hmod, mem_stage3_remB hr hmod, ?_⟩
            rw [stage3RemB_def]
            exact mem_walkThroughW_left _ _ _ (by simp; omega)

private lemma covers_w_stage3_red {r : ℕ} (hr : 4 ≤ r) (k : Fin (2 ^ r))
    (hlo : 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 3 * 2 ^ (r - 3)) (hodd : Odd k.1) :
    ∃ p ∈ stage3Finset r hr, normalW r k ∈ p.2.2.support := by
  let ℓ := 2 ^ (r - 3) / 3
  obtain ⟨j, hj⟩ := exists_wRedIdx_eq hr hlo hhi hodd; rw [← hj]
  by_cases hj1 : j.1 < ℓ
  · refine ⟨stage3Block1 r hr ⟨j.1, hj1⟩, mem_stage3_b1 hr _, ?_⟩
    rw [stage3Block1_def]; exact mem_walkThroughU_left _ _ _ rfl
  · by_cases hj2 : j.1 < 2 * ℓ
    · refine ⟨stage3Block2 r hr ⟨j.1 - ℓ, by omega⟩, mem_stage3_b2 hr _, ?_⟩
      rw [stage3Block2_def]
      exact mem_walkThroughW_mid _ _ _ (by simp [ℓ]; omega)
    · by_cases hj3 : j.1 < 3 * ℓ
      · refine ⟨stage3Block4 r hr ⟨j.1 - 2 * ℓ, by omega⟩, mem_stage3_b4 hr _, ?_⟩
        rw [stage3Block4_def]
        exact mem_walkThroughU_right _ _ _ (by simp [ℓ]; omega)
      · by_cases hj4 : j.1 = 3 * ℓ
        · refine ⟨stage3RemA r hr, mem_stage3_remA hr, ?_⟩
          rw [stage3RemA_def]
          exact mem_walkThroughU_left _ _ _ (by simp; omega)
        · have hmod : 2 ^ (r - 3) % 3 = 2 := by
            rcases mod_three_two_pow_sub_three r with h1 | h2 <;> omega
          refine ⟨stage3RemB r hr hmod, mem_stage3_remB hr hmod, ?_⟩
          rw [stage3RemB_def]
          exact mem_walkThroughW_mid _ _ _ (by simp; omega)

private lemma covers_w_stage3_blue {r : ℕ} (hr : 4 ≤ r) (k : Fin (2 ^ r))
    (hlo : 5 * 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 7 * 2 ^ (r - 3)) (hev : Even k.1) :
    ∃ p ∈ stage3Finset r hr, normalW r k ∈ p.2.2.support := by
  let ℓ := 2 ^ (r - 3) / 3
  obtain ⟨j, hj⟩ := exists_wBlueIdx_eq hr hlo hhi hev; rw [← hj]
  by_cases hj1 : j.1 < ℓ
  · refine ⟨stage3Block1 r hr ⟨j.1, hj1⟩, mem_stage3_b1 hr _, ?_⟩
    rw [stage3Block1_def]; exact mem_walkThroughU_right _ _ _ rfl
  · by_cases hj2 : j.1 < 2 * ℓ
    · refine ⟨stage3Block4 r hr ⟨j.1 - ℓ, by omega⟩, mem_stage3_b4 hr _, ?_⟩
      rw [stage3Block4_def]
      exact mem_walkThroughU_left _ _ _ (by simp [ℓ]; omega)
    · by_cases hj3 : j.1 < 3 * ℓ
      · refine ⟨stage3Block3 r hr ⟨j.1 - 2 * ℓ, by omega⟩, mem_stage3_b3 hr _, ?_⟩
        rw [stage3Block3_def]
        exact mem_walkThroughW_mid _ _ _ (by simp [ℓ]; omega)
      · by_cases hj4 : j.1 = 3 * ℓ
        · refine ⟨stage3RemA r hr, mem_stage3_remA hr, ?_⟩
          rw [stage3RemA_def]
          exact mem_walkThroughU_right _ _ _ (by simp; omega)
        · have hmod : 2 ^ (r - 3) % 3 = 2 := by
            rcases mod_three_two_pow_sub_three r with h1 | h2 <;> omega
          refine ⟨stage3RemC r hr hmod, mem_stage3_remC hr hmod, ?_⟩
          rw [stage3RemC_def]
          exact mem_walkThroughU_left _ _ _ (by simp; omega)

/-- Every level-`0` vertex `normalU r k` is covered by `butterflyUpperCover r hr`. -/
theorem covers_boundary_u {r : ℕ} (hr : 4 ≤ r) (k : Fin (2 ^ r)) :
    ∃ p ∈ butterflyUpperCover r hr, normalU r k ∈ p.2.2.support := by
  have h8 := two_pow_eq_eight_mul hr
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr
  by_cases h1 : k.1 < 2 ^ (r - 3)
  · refine ⟨stage1LeftWalk r hr ⟨k.1, h1⟩,
      mem_butterflyUpperCover_of_stage1 hr (stage1LeftWalk_mem_stage1Finset hr _), ?_⟩
    rw [stage1LeftWalk_def]; exact mem_walkThroughU_mid _ _ _ rfl
  · by_cases h2 : k.1 < 3 * 2 ^ (r - 3)
    · rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | ⟨p, hp⟩
      · refine ⟨stage2LeftWalk r hr ⟨(k.1 - 2 ^ (r - 3)) / 2, by omega⟩,
          mem_butterflyUpperCover_of_stage2 hr (stage2LeftWalk_mem_stage2Finset hr _), ?_⟩
        rw [stage2LeftWalk_def]; exact mem_walkThroughW_left _ _ _ (by dsimp; omega)
      · refine ⟨stage2LeftWalk r hr ⟨(k.1 - 2 ^ (r - 3) - 1) / 2, by omega⟩,
          mem_butterflyUpperCover_of_stage2 hr (stage2LeftWalk_mem_stage2Finset hr _), ?_⟩
        rw [stage2LeftWalk_def]; exact mem_walkThroughW_right _ _ _ (by dsimp; omega)
    · by_cases h3 : k.1 < 5 * 2 ^ (r - 3)
      · obtain ⟨p, hp, hmem⟩ := covers_u_stage3 hr k (by omega) h3
        exact ⟨p, mem_butterflyUpperCover_of_stage3 hr hp, hmem⟩
      · by_cases h4 : k.1 < 7 * 2 ^ (r - 3)
        · rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | ⟨p, hp⟩
          · refine ⟨stage2RightWalk r hr ⟨(k.1 - 5 * 2 ^ (r - 3)) / 2, by omega⟩,
              mem_butterflyUpperCover_of_stage2 hr (stage2RightWalk_mem_stage2Finset hr _), ?_⟩
            rw [stage2RightWalk_def]; exact mem_walkThroughW_right _ _ _ (by dsimp; omega)
          · refine ⟨stage2RightWalk r hr ⟨(k.1 - 5 * 2 ^ (r - 3) - 1) / 2, by omega⟩,
              mem_butterflyUpperCover_of_stage2 hr (stage2RightWalk_mem_stage2Finset hr _), ?_⟩
            rw [stage2RightWalk_def]; exact mem_walkThroughW_left _ _ _ (by dsimp; omega)
        · refine ⟨stage1RightWalk r hr ⟨k.1 - 7 * 2 ^ (r - 3), by omega⟩,
            mem_butterflyUpperCover_of_stage1 hr (stage1RightWalk_mem_stage1Finset hr _), ?_⟩
          rw [stage1RightWalk_def]; exact mem_walkThroughU_mid _ _ _ (by dsimp; omega)

/-- Every level-`r` vertex `normalW r k` is covered by `butterflyUpperCover r hr`. -/
theorem covers_boundary_w {r : ℕ} (hr : 4 ≤ r) (k : Fin (2 ^ r)) :
    ∃ p ∈ butterflyUpperCover r hr, normalW r k ∈ p.2.2.support := by
  have h8 := two_pow_eq_eight_mul hr
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr
  by_cases h1 : k.1 < 2 ^ (r - 3)
  · refine ⟨stage1LeftWalk r hr ⟨k.1, h1⟩,
      mem_butterflyUpperCover_of_stage1 hr (stage1LeftWalk_mem_stage1Finset hr _), ?_⟩
    rw [stage1LeftWalk_def]; exact mem_walkThroughU_left _ _ _ rfl
  · by_cases h2 : k.1 < 3 * 2 ^ (r - 3)
    · rcases Nat.even_or_odd k.1 with hev | hodd
      · obtain ⟨p, hp⟩ := hev
        refine ⟨stage2LeftWalk r hr ⟨(k.1 - 2 ^ (r - 3)) / 2, by omega⟩,
          mem_butterflyUpperCover_of_stage2 hr (stage2LeftWalk_mem_stage2Finset hr _), ?_⟩
        rw [stage2LeftWalk_def]; exact mem_walkThroughW_mid _ _ _ (by dsimp; omega)
      · obtain ⟨p, hp, hmem⟩ := covers_w_stage3_red hr k (by omega) h2 hodd
        exact ⟨p, mem_butterflyUpperCover_of_stage3 hr hp, hmem⟩
    · by_cases h3 : k.1 < 4 * 2 ^ (r - 3)
      · refine ⟨stage1RightWalk r hr ⟨k.1 - 3 * 2 ^ (r - 3), by omega⟩,
          mem_butterflyUpperCover_of_stage1 hr (stage1RightWalk_mem_stage1Finset hr _), ?_⟩
        rw [stage1RightWalk_def]; exact mem_walkThroughU_right _ _ _ (by dsimp; omega)
      · by_cases h4 : k.1 < 5 * 2 ^ (r - 3)
        · refine ⟨stage1LeftWalk r hr ⟨k.1 - 4 * 2 ^ (r - 3), by omega⟩,
            mem_butterflyUpperCover_of_stage1 hr (stage1LeftWalk_mem_stage1Finset hr _), ?_⟩
          rw [stage1LeftWalk_def]; exact mem_walkThroughU_right _ _ _ (by dsimp; omega)
        · by_cases h5 : k.1 < 7 * 2 ^ (r - 3)
          · rcases Nat.even_or_odd k.1 with hev | hodd
            · obtain ⟨p, hp, hmem⟩ := covers_w_stage3_blue hr k (by omega) h5 hev
              exact ⟨p, mem_butterflyUpperCover_of_stage3 hr hp, hmem⟩
            · obtain ⟨p, hp⟩ := hodd
              refine ⟨stage2RightWalk r hr ⟨(k.1 - 5 * 2 ^ (r - 3) - 1) / 2, by omega⟩,
                mem_butterflyUpperCover_of_stage2 hr (stage2RightWalk_mem_stage2Finset hr _), ?_⟩
              rw [stage2RightWalk_def]; exact mem_walkThroughW_mid _ _ _ (by dsimp; omega)
          · refine ⟨stage1RightWalk r hr ⟨k.1 - 7 * 2 ^ (r - 3), by omega⟩,
              mem_butterflyUpperCover_of_stage1 hr (stage1RightWalk_mem_stage1Finset hr _), ?_⟩
            rw [stage1RightWalk_def]; exact mem_walkThroughU_left _ _ _ (by dsimp; omega)

end BoundaryCoverage

end Papers.arxiv_2210_12675
