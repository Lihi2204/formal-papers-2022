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

public import Papers.arxiv_2210_12675.UpperBoundCover

/-!
# Upper Bound on the Geodesic Cover Number of Butterfly Networks (`4 ≤ r`)

This module completes the upper bound on $\mathrm{gcover}(\mathrm{BF}(r))$ for `4 ≤ r` from
 of Paul Manuel, Sandi Klavžar, R. Prabha, and
Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Internal vertex coverage**: every internal vertex `(j, butterflyFinEquiv r k)` with
   `1 ≤ j.1 < r` lies in the support of a Stage 1 or Stage 2 walk of `butterflyUpperCover r hr`.
2. **Global geodesic cover and cardinality bound**: `isGeodesicCover_butterflyUpperCover` and
   `card_butterflyUpperCover_le`, yielding `(butterflyGraph r).geodesicCoverNum ≤
   ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊` for `4 ≤ r` (`geodesicCoverNum_butterflyGraph_le_of_four_le`) and for
   `5 ≤ r` (`geodesicCoverNum_butterflyGraph_le`).
3. **Non-vacuity witnesses**: concrete verifications on `butterflyGraph 4`
   (`butterflyGraph_four_upper_witness`) and `butterflyGraph 5`
   (`butterflyGraph_five_upper_witness`).

## Main declarations

* `isGeodesicCover_butterflyUpperCover`, `card_butterflyUpperCover_le`,
  `geodesicCoverNum_butterflyGraph_le_of_four_le`, `geodesicCoverNum_butterflyGraph_le`,
  `butterflyGraph_four_upper_witness`, `butterflyGraph_five_upper_witness`.

## Source correspondence

Corresponds to the covering proof, cardinality calculation, and upper bound of
in  of
`geodesic_cover_problem.tex`.

## Formalization notes

The Stage 1–3 construction and upper bound `(butterflyGraph r).geodesicCoverNum ≤
⌈(2 : ℚ) / 3 * 2 ^ r⌉₊` hold already for `4 ≤ r` (with `ℓ = ⌊2^(4-3)/3⌋ = 0` at `r = 4`,
giving at most `4 + 4 + 3 = 11` geodesics), whereas `geodesic_cover_problem.tex:747`
(`arXiv:2210.12675v3`) states that `ℓ` is only well-defined for `r ≥ 5` and claims
`gcover(BF(4)) = 12`.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Internal Vertex Coverage by Stage 1 and Stage 2 -/

section InternalCoverage

private lemma covers_internal_u_const {r : ℕ} {k v k₁ k₂ : Fin (2 ^ r)} {j : Fin (r + 1)}
    (hj : j.1 ≤ r) (hv : v.1 = k.1) (hk₁ : k₁.1 = v.1) :
    (j, butterflyFinEquiv r k) ∈ (walkThroughU r v k₁ k₂).2.2.support := by
  have hv_eq : v = k := Fin.ext hv
  have hk₁_eq : k₁ = k := Fin.ext (hk₁.trans hv)
  rw [hv_eq, hk₁_eq]
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hbit : (fun i : Fin r ↦ if i.1 < j.1 then (normalW r k).2 i else (normalU r k).2 i) =
      butterflyFinEquiv r k := by funext i; simp
  have hmem := getVert_left_mem_support_walkThroughU k k k₂ hj
  rwa [hj_eq, hbit] at hmem

private lemma covers_internal_w_const {r : ℕ} {k v k₁ k₂ : Fin (2 ^ r)} {j : Fin (r + 1)}
    (hj : j.1 ≤ r) (hv : v.1 = k.1) (hk₁ : k₁.1 = v.1) :
    (j, butterflyFinEquiv r k) ∈ (walkThroughW r v k₁ k₂).2.2.support := by
  have hv_eq : v = k := Fin.ext hv
  have hk₁_eq : k₁ = k := Fin.ext (hk₁.trans hv)
  rw [hv_eq, hk₁_eq]
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hbit : (fun i : Fin r ↦ if i.1 < j.1 then (normalW r k).2 i else (normalU r k).2 i) =
      butterflyFinEquiv r k := by funext i; simp
  have hmem := getVert_left_mem_support_walkThroughW k k k₂ hj
  rwa [hj_eq, hbit] at hmem

private lemma covers_internal_u_high_bit {r : ℕ} (hr : 1 ≤ r) {k v k₁ k₂ : Fin (2 ^ r)}
    {j : Fin (r + 1)} (hj0 : 1 ≤ j.1) (hjr : j.1 ≤ r) (hk₂ : k₂.1 = k.1)
    (hmatch : (v.1 < 2 ^ (r - 1) ∧ k.1 = v.1 + 2 ^ (r - 1)) ∨
      (k.1 < 2 ^ (r - 1) ∧ v.1 = k.1 + 2 ^ (r - 1))) :
    (j, butterflyFinEquiv r k) ∈ (walkThroughU r v k₁ k₂).2.2.support := by
  have hk₂_eq : k₂ = k := Fin.ext hk₂
  rw [hk₂_eq]
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hjr⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hbit : (fun i : Fin r ↦ if i.1 < j.1 then (normalW r k).2 i else (normalU r v).2 i) =
      butterflyFinEquiv r k := by
    funext i
    by_cases hij : i.1 < j.1
    · simp [hij]
    · simp only [hij, ↓reduceIte, normalU_snd]
      have hi : 1 ≤ i.1 := by omega
      rcases hmatch with ⟨hv, hk⟩ | ⟨hk, hv⟩
      · exact (butterflyFinEquiv_add_two_pow_sub_one_eq hr hv hk hi).symm
      · exact butterflyFinEquiv_add_two_pow_sub_one_eq hr hk hv hi
  have hmem := getVert_right_mem_support_walkThroughU v k₁ k hjr
  rwa [hj_eq, hbit] at hmem

private lemma covers_internal_w_low_bit {r : ℕ} {k v k₁ k₂ : Fin (2 ^ r)} {j : Fin (r + 1)}
    (hjr : j.1 < r) (hk₂ : k₂.1 = k.1)
    (hmatch : (Even k.1 ∧ v.1 = k.1 + 1) ∨ (Even v.1 ∧ k.1 = v.1 + 1)) :
    (j, butterflyFinEquiv r k) ∈ (walkThroughW r v k₁ k₂).2.2.support := by
  have hk₂_eq : k₂ = k := Fin.ext hk₂
  rw [hk₂_eq]
  have hj_le : j.1 ≤ r := Nat.le_of_lt hjr
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin (r + 1)) = j := Fin.ext rfl
  have hbit : (fun i : Fin r ↦ if i.1 < j.1 then (normalW r v).2 i else (normalU r k).2 i) =
      butterflyFinEquiv r k := by
    funext i
    by_cases hij : i.1 < j.1
    · simp only [hij, ↓reduceIte, normalW_snd]
      have hi : i.1 < r - 1 := by omega
      rcases hmatch with ⟨hk, hv⟩ | ⟨hv, hk⟩
      · exact butterflyFinEquiv_succ_of_even_eq hk hv hi
      · exact (butterflyFinEquiv_succ_of_even_eq hv hk hi).symm
    · simp [hij]
  have hmem := getVert_right_mem_support_walkThroughW v k₁ k hj_le
  rwa [hj_eq, hbit] at hmem

private lemma covers_internal_stage12 {r : ℕ} (hr : 4 ≤ r) {j : Fin (r + 1)}
    (hj0 : 1 ≤ j.1) (hjr : j.1 < r) (k : Fin (2 ^ r)) :
    ∃ p ∈ stage1Finset r hr ∪ stage2Finset r hr,
      (j, butterflyFinEquiv r k) ∈ p.2.2.support := by
  classical
  have h4 := two_pow_sub_one_eq_four_mul hr
  have h8 := two_pow_eq_eight_mul hr
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr
  have hj_le : j.1 ≤ r := Nat.le_of_lt hjr
  by_cases h1 : k.1 < 2 ^ (r - 3)
  · refine ⟨stage1LeftWalk r hr ⟨k.1, h1⟩,
      Finset.mem_union_left _ (stage1LeftWalk_mem_stage1Finset hr _), ?_⟩
    rw [stage1LeftWalk_def]
    exact covers_internal_u_const hj_le rfl rfl
  · by_cases h2 : k.1 < 3 * 2 ^ (r - 3)
    · rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | ⟨p, hp⟩
      · refine ⟨stage2LeftWalk r hr ⟨(k.1 - 2 ^ (r - 3)) / 2, by omega⟩,
          Finset.mem_union_right _ (stage2LeftWalk_mem_stage2Finset hr _), ?_⟩
        rw [stage2LeftWalk_def]
        exact covers_internal_w_const hj_le (by dsimp; omega) rfl
      · refine ⟨stage2LeftWalk r hr ⟨(k.1 - 2 ^ (r - 3) - 1) / 2, by omega⟩,
          Finset.mem_union_right _ (stage2LeftWalk_mem_stage2Finset hr _), ?_⟩
        rw [stage2LeftWalk_def]
        exact covers_internal_w_low_bit hjr (by dsimp; omega)
          (Or.inr ⟨⟨q + (k.1 - 2 ^ (r - 3) - 1) / 2, by dsimp; omega⟩, by dsimp; omega⟩)
    · by_cases h3 : k.1 < 4 * 2 ^ (r - 3)
      · refine ⟨stage1RightWalk r hr ⟨k.1 - 3 * 2 ^ (r - 3), by omega⟩,
          Finset.mem_union_left _ (stage1RightWalk_mem_stage1Finset hr _), ?_⟩
        rw [stage1RightWalk_def]
        exact covers_internal_u_high_bit (by omega) hj0 hj_le (by dsimp; omega)
          (Or.inr ⟨by rw [h4]; omega, by rw [h4]; dsimp; omega⟩)
      · by_cases h4' : k.1 < 5 * 2 ^ (r - 3)
        · refine ⟨stage1LeftWalk r hr ⟨k.1 - 4 * 2 ^ (r - 3), by omega⟩,
            Finset.mem_union_left _ (stage1LeftWalk_mem_stage1Finset hr _), ?_⟩
          rw [stage1LeftWalk_def]
          exact covers_internal_u_high_bit (by omega) hj0 hj_le (by dsimp; omega)
            (Or.inl ⟨by rw [h4]; dsimp; omega, by rw [h4]; dsimp; omega⟩)
        · by_cases h5 : k.1 < 7 * 2 ^ (r - 3)
          · rcases Nat.even_or_odd k.1 with ⟨p, hp⟩ | ⟨p, hp⟩
            · refine ⟨stage2RightWalk r hr ⟨(k.1 - 5 * 2 ^ (r - 3)) / 2, by omega⟩,
                Finset.mem_union_right _ (stage2RightWalk_mem_stage2Finset hr _), ?_⟩
              rw [stage2RightWalk_def]
              exact covers_internal_w_low_bit hjr (by dsimp; omega)
                (Or.inl ⟨⟨p, hp⟩, by dsimp; omega⟩)
            · refine ⟨stage2RightWalk r hr ⟨(k.1 - 5 * 2 ^ (r - 3) - 1) / 2, by omega⟩,
                Finset.mem_union_right _ (stage2RightWalk_mem_stage2Finset hr _), ?_⟩
              rw [stage2RightWalk_def]
              exact covers_internal_w_const hj_le (by dsimp; omega) rfl
          · refine ⟨stage1RightWalk r hr ⟨k.1 - 7 * 2 ^ (r - 3), by omega⟩,
              Finset.mem_union_left _ (stage1RightWalk_mem_stage1Finset hr _), ?_⟩
            rw [stage1RightWalk_def]
            exact covers_internal_u_const hj_le (by dsimp; omega) rfl

end InternalCoverage

/-! ### 2. Geodesic Cover Proof, Upper Bound, and Witnesses -/

section UpperBoundMain

/-- For `4 ≤ r`, `butterflyUpperCover r hr` is a vertex geodesic cover of `butterflyGraph r`. -/
theorem isGeodesicCover_butterflyUpperCover (r : ℕ) (hr : 4 ≤ r) :
    (butterflyGraph r).IsGeodesicCover (butterflyUpperCover r hr : Set _) := by
  classical
  refine (isGeodesicCover_iff (butterflyGraph r) _).mpr ⟨?_, ?_⟩
  · intro p hp
    exact isGeodesic_of_mem_butterflyUpperCover r hr (Finset.mem_coe.mp hp)
  · rintro ⟨j, s⟩
    let k := (butterflyFinEquiv r).symm s
    have hs : s = butterflyFinEquiv r k := ((butterflyFinEquiv r).apply_symm_apply s).symm
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      have hv : ((0 : Fin (r + 1)), s) = normalU r k :=
        Prod.ext (normalU_fst r k).symm (hs.trans (normalU_snd r k).symm)
      obtain ⟨p, hp, hmem⟩ := covers_boundary_u hr k
      exact ⟨p, Finset.mem_coe.mpr hp, hv ▸ hmem⟩
    · by_cases hjr : j.1 = r
      · obtain rfl : j = Fin.last r := Fin.ext hjr
        have hv : (Fin.last r, s) = normalW r k :=
          Prod.ext (normalW_fst r k).symm (hs.trans (normalW_snd r k).symm)
        obtain ⟨p, hp, hmem⟩ := covers_boundary_w hr k
        exact ⟨p, Finset.mem_coe.mpr hp, hv ▸ hmem⟩
      · have hj_lt : j.1 < r := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjr
        obtain ⟨p, hp, hmem⟩ := covers_internal_stage12 hr (Nat.pos_of_ne_zero hj0) hj_lt k
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · refine ⟨p, Finset.mem_coe.mpr (mem_butterflyUpperCover_of_stage1 hr hp1), ?_⟩
          rwa [hs]
        · refine ⟨p, Finset.mem_coe.mpr (mem_butterflyUpperCover_of_stage2 hr hp2), ?_⟩
          rwa [hs]

/-- Cardinality upper bound for `butterflyUpperCover r hr` (`4 ≤ r`):
`(butterflyUpperCover r hr).card ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem card_butterflyUpperCover_le (r : ℕ) (hr : 4 ≤ r) :
    (butterflyUpperCover r hr).card ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ := by
  have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ r = (2 : ℚ) / 3 * ((2 ^ r : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast, ceil_two_thirds_mul_eq, two_pow_eq_eight_mul hr]
  have hcard := card_butterflyUpperCover_le_sum r hr
  have hs1 := card_stage1Finset_le r hr
  have hs2 := card_stage2Finset_le r hr
  have hs3 := card_stage3Finset_le r hr
  rcases mod_three_two_pow_sub_three r with h1 | h2
  · have hif : (if 2 ^ (r - 3) % 3 = 2 then 3 else 2) = 2 := by simp [h1]
    rw [hif] at hs3; omega
  · have hif : (if 2 ^ (r - 3) % 3 = 2 then 3 else 2) = 3 := by simp [h2]
    rw [hif] at hs3; omega

/-- **Sharp upper bound on the geodesic cover number of butterfly networks**: for every
`4 ≤ r`, `(butterflyGraph r).geodesicCoverNum ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem geodesicCoverNum_butterflyGraph_le_of_four_le (r : ℕ) (hr : 4 ≤ r) :
    (butterflyGraph r).geodesicCoverNum ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ :=
  (geodesicCoverNum_le_of_isGeodesicCover (isGeodesicCover_butterflyUpperCover r hr)).trans
    (card_butterflyUpperCover_le r hr)

/-- **Upper bound on the geodesic cover number of butterfly networks**:
for every `5 ≤ r`, `(butterflyGraph r).geodesicCoverNum ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊`. -/
theorem geodesicCoverNum_butterflyGraph_le (r : ℕ) (hr : 5 ≤ r) :
    (butterflyGraph r).geodesicCoverNum ≤ ⌈(2 : ℚ) / 3 * 2 ^ r⌉₊ :=
  geodesicCoverNum_butterflyGraph_le_of_four_le r (by omega)

/-- Concrete witness on `butterflyGraph 4`: `butterflyUpperCover 4` is a geodesic cover of
cardinality at most `11`, witnessing `(butterflyGraph 4).geodesicCoverNum ≤ 11`. -/
theorem butterflyGraph_four_upper_witness :
    (butterflyGraph 4).IsGeodesicCover (butterflyUpperCover 4 (by decide) : Set _) ∧
      (butterflyUpperCover 4 (by decide)).card ≤ 11 ∧
      (butterflyGraph 4).geodesicCoverNum ≤ 11 := by
  have hcov := isGeodesicCover_butterflyUpperCover 4 (by decide)
  have hcard : (butterflyUpperCover 4 (by decide)).card ≤ 11 := by
    have h := card_butterflyUpperCover_le 4 (by decide)
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 4 = (2 : ℚ) / 3 * ((2 ^ 4 : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq] at h
    norm_num at h
    exact h
  exact ⟨hcov, hcard, (geodesicCoverNum_le_of_isGeodesicCover hcov).trans hcard⟩

/-- Concrete witness on `butterflyGraph 5`: `butterflyUpperCover 5` is a geodesic cover of
cardinality at most `22`, witnessing `(butterflyGraph 5).geodesicCoverNum ≤ 22`. -/
theorem butterflyGraph_five_upper_witness :
    (butterflyGraph 5).IsGeodesicCover (butterflyUpperCover 5 (by decide) : Set _) ∧
      (butterflyUpperCover 5 (by decide)).card ≤ 22 ∧
      (butterflyGraph 5).geodesicCoverNum ≤ 22 := by
  have hcov := isGeodesicCover_butterflyUpperCover 5 (by decide)
  have hcard : (butterflyUpperCover 5 (by decide)).card ≤ 22 := by
    have h := card_butterflyUpperCover_le 5 (by decide)
    have hcast : (2 : ℚ) / 3 * (2 : ℚ) ^ 5 = (2 : ℚ) / 3 * ((2 ^ 5 : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast, ceil_two_thirds_mul_eq] at h
    norm_num at h
    exact h
  exact ⟨hcov, hcard, (geodesicCoverNum_le_of_isGeodesicCover hcov).trans hcard⟩

end UpperBoundMain

end Papers.arxiv_2210_12675
