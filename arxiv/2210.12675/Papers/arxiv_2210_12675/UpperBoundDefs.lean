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

public import Papers.arxiv_2210_12675.Defs

/-!
# Three-Stage Geodesic Cover Constructions and Cardinality Bounds (`4 ≤ r`)

This module constructs the Stage 1–3 walks and finsets forming `butterflyUpperCover r hr` for
`4 ≤ r` from  of Paul Manuel, Sandi Klavžar, R. Prabha,
and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0),
together with their bit-invariance helpers, membership characterizations, and cardinality bounds:

1. **Arithmetic and bit-invariance helpers**: `even_two_pow_sub_three`,
   `two_pow_sub_one_eq_four_mul`, `two_pow_eq_eight_mul`, `mod_three_two_pow_sub_three`,
   `three_mul_div_three_lt`, `butterflyFinEquiv_add_two_pow_sub_one_eq`,
   `butterflyFinEquiv_succ_of_even_eq`.
2. **Packaged diametral walks and Stage 1–3 families**: `walkThroughU`, `walkThroughW`,
   `stage1LeftWalk`, `stage1RightWalk`, `stage2LeftWalk`, `stage2RightWalk`, `uRedIdx`,
   `uBlueIdx`, `wRedIdx`, `wBlueIdx`, Stage 3 blocks and remainder walks, `stage1Finset`,
   `stage2Finset`, `stage3CoreFinset`, `stage3RemFinset`, `stage3Finset`, and
   `butterflyUpperCover`, plus cardinality upper bounds.

## Main declarations

* `walkThroughU`, `walkThroughW`, `isGeodesic_walkThroughU`, `isGeodesic_walkThroughW`,
  `mem_walkThroughU_mid`, `mem_walkThroughU_left`, `mem_walkThroughU_right`,
  `mem_walkThroughW_mid`, `mem_walkThroughW_left`, `mem_walkThroughW_right`.
* `stage1LeftWalk`, `stage1RightWalk`, `stage2LeftWalk`, `stage2RightWalk`, `uRedIdx`,
  `uBlueIdx`, `wRedIdx`, `wBlueIdx`, `stage3Block1`, `stage3Block2`, `stage3Block3`,
  `stage3Block4`, `stage3RemA`, `stage3RemNil`, `stage3RemB`, `stage3RemC`.
* `stage1Finset`, `stage2Finset`, `stage3CoreFinset`, `stage3RemFinset`, `stage3Finset`,
  `butterflyUpperCover`, `card_stage1Finset_le`, `card_stage2Finset_le`, `card_stage3Finset_le`,
  `card_butterflyUpperCover_le_sum`.

## Source correspondence

Corresponds to the Stage 1–3 family constructions and walk-count bounds in
 of
`geodesic_cover_problem.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Arithmetic and Bit-Invariance Helpers -/

section ArithmeticAndBitHelpers

/-- For `4 ≤ r`, `2 ^ (r - 3)` is even. -/
theorem even_two_pow_sub_three {r : ℕ} (hr : 4 ≤ r) : Even (2 ^ (r - 3)) := by
  have hr3 : r - 3 = (r - 4) + 1 := by omega
  rw [hr3, Nat.pow_succ]; exact even_two.mul_left _

/-- For `4 ≤ r`, `2 ^ (r - 1) = 4 * 2 ^ (r - 3)`. -/
theorem two_pow_sub_one_eq_four_mul {r : ℕ} (hr : 4 ≤ r) :
    2 ^ (r - 1) = 4 * 2 ^ (r - 3) := by
  have hr1 : r - 1 = (r - 3) + 2 := by omega
  conv_lhs => rw [hr1]
  rw [Nat.pow_add]; ring

/-- For `4 ≤ r`, `2 ^ r = 8 * 2 ^ (r - 3)`. -/
theorem two_pow_eq_eight_mul {r : ℕ} (hr : 4 ≤ r) : 2 ^ r = 8 * 2 ^ (r - 3) := by
  have hr0 : r = (r - 3) + 3 := by omega
  conv_lhs => rw [hr0]
  rw [Nat.pow_add]; ring

private lemma not_three_dvd_two_pow (k : ℕ) : ¬ 3 ∣ 2 ^ k := fun h ↦ by
  have hcop : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right k (by decide)
  have hdvd : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) h
  omega

/-- For every `r`, `2 ^ (r - 3) % 3` is `1` or `2`. -/
theorem mod_three_two_pow_sub_three (r : ℕ) :
    2 ^ (r - 3) % 3 = 1 ∨ 2 ^ (r - 3) % 3 = 2 := by
  have hndvd := not_three_dvd_two_pow (r - 3)
  have hmod0 : 2 ^ (r - 3) % 3 ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  omega

/-- `3 * (2 ^ (r - 3) / 3) < 2 ^ (r - 3)` for every `r`. -/
theorem three_mul_div_three_lt {r : ℕ} : 3 * (2 ^ (r - 3) / 3) < 2 ^ (r - 3) := by
  rcases mod_three_two_pow_sub_three r with h | h <;> omega

/-- Adding `2 ^ (r - 1)` preserves all bits `1 ≤ i.1` of `butterflyFinEquiv r`. -/
theorem butterflyFinEquiv_add_two_pow_sub_one_eq {r : ℕ} (hr : 1 ≤ r)
    {k₁ k₂ : Fin (2 ^ r)} (hk₁ : k₁.1 < 2 ^ (r - 1)) (hk₂ : k₂.1 = k₁.1 + 2 ^ (r - 1))
    {i : Fin r} (hi : 1 ≤ i.1) :
    butterflyFinEquiv r k₂ i = butterflyFinEquiv r k₁ i := by
  have h2 : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ n => simp [Nat.pow_succ, Nat.mul_two]
  let k₀ : Fin (2 ^ (r - 1)) := ⟨k₁.1, hk₁⟩
  have hk₂_lt : k₀.1 + 2 ^ (r - 1) < 2 ^ r := (Nat.add_lt_add_right k₀.isLt _).trans_eq h2.symm
  have hk₁_lt : k₀.1 < 2 ^ r :=
    lt_of_lt_of_le k₀.isLt (Nat.pow_le_pow_right two_pos (by omega))
  let i' : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
  have hii : i = ⟨i'.1 + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
  have hk₂_eq : k₂ = ⟨k₀.1 + 2 ^ (r - 1), hk₂_lt⟩ := Fin.ext hk₂
  have hk₁_eq : k₁ = ⟨k₀.1, hk₁_lt⟩ := Fin.ext rfl
  have hadd := butterflyFinEquiv_add_two_pow hr k₀ i'
  have hcast := butterflyFinEquiv_cast_lt hr k₀ i'
  rw [hk₂_eq, hk₁_eq, congrArg (butterflyFinEquiv r ⟨k₀.1 + 2 ^ (r - 1), hk₂_lt⟩) hii,
    congrArg (butterflyFinEquiv r ⟨k₀.1, hk₁_lt⟩) hii]
  exact hadd.trans hcast.symm

/-- Adding `1` to an even index preserves all bits `i.1 < r - 1` of `butterflyFinEquiv r`. -/
theorem butterflyFinEquiv_succ_of_even_eq {r : ℕ} {k₁ k₂ : Fin (2 ^ r)}
    (hk₁ : Even k₁.1) (hk₂ : k₂.1 = k₁.1 + 1) {i : Fin r} (hi : i.1 < r - 1) :
    butterflyFinEquiv r k₂ i = butterflyFinEquiv r k₁ i := by
  rw [butterflyFinEquiv_apply, butterflyFinEquiv_apply, hk₂]
  have hd : 1 ≤ r - 1 - i.1 := by omega
  have hdiv : (k₁.1 + 1) / 2 = k₁.1 / 2 := by obtain ⟨q, hq⟩ := hk₁; omega
  rw [← Nat.sub_add_cancel hd, Nat.testBit_add_one, Nat.testBit_add_one, hdiv]

/-- `a + 2 * j + 1` is odd whenever `a` is even. -/
theorem odd_two_mul_add_one_of_even {a : ℕ} (ha : Even a) (j : ℕ) :
    Odd (a + 2 * j + 1) := by
  obtain ⟨q, hq⟩ := ha; exact ⟨q + j, by omega⟩

/-- `a + 2 * j` is even whenever `a` is even. -/
theorem even_two_mul_of_even {a : ℕ} (ha : Even a) (j : ℕ) : Even (a + 2 * j) := by
  obtain ⟨q, hq⟩ := ha; exact ⟨q + j, by omega⟩

end ArithmeticAndBitHelpers

/-! ### 2. Packaged Diametral Walks and Stage 1–3 Families -/

section StageConstructions

/-- Packaged walk through level-`0` midpoint `normalU r v` between level-`r` endpoints
`normalW r k₁` and `normalW r k₂`. -/
def walkThroughU (r : ℕ) (v k₁ k₂ : Fin (2 ^ r)) :
    Σ x y : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk x y :=
  ⟨normalW r k₁, normalW r k₂,
    diametralWalkThroughU r (normalU r v) (normalW r k₁) (normalW r k₂)
      (normalU_fst r v) (normalW_fst r k₁) (normalW_fst r k₂)⟩

/-- Packaged walk through level-`r` midpoint `normalW r v` between level-`0` endpoints
`normalU r k₁` and `normalU r k₂`. -/
def walkThroughW (r : ℕ) (v k₁ k₂ : Fin (2 ^ r)) :
    Σ x y : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk x y :=
  ⟨normalU r k₁, normalU r k₂,
    diametralWalkThroughW r (normalW r v) (normalU r k₁) (normalU r k₂)
      (normalW_fst r v) (normalU_fst r k₁) (normalU_fst r k₂)⟩

/-- Definitional expansion of `walkThroughU`. -/
theorem walkThroughU_def (r : ℕ) (v k₁ k₂ : Fin (2 ^ r)) :
    walkThroughU r v k₁ k₂ = ⟨normalW r k₁, normalW r k₂,
      diametralWalkThroughU r (normalU r v) (normalW r k₁) (normalW r k₂)
        (normalU_fst r v) (normalW_fst r k₁) (normalW_fst r k₂)⟩ := by rfl

/-- Definitional expansion of `walkThroughW`. -/
theorem walkThroughW_def (r : ℕ) (v k₁ k₂ : Fin (2 ^ r)) :
    walkThroughW r v k₁ k₂ = ⟨normalU r k₁, normalU r k₂,
      diametralWalkThroughW r (normalW r v) (normalU r k₁) (normalU r k₂)
        (normalW_fst r v) (normalU_fst r k₁) (normalU_fst r k₂)⟩ := by rfl

/-- Any level-`k` vertex along the left leg of `walkThroughU` lies in its support. -/
theorem getVert_left_mem_support_walkThroughU {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {j : ℕ}
    (hj : j ≤ r) :
    ((⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)),
      fun i : Fin r ↦ if i.1 < j then (normalW r k₁).2 i else (normalU r v).2 i) ∈
      (walkThroughU r v k₁ k₂).2.2.support :=
  getVert_left_mem_support_diametralWalkThroughU (normalU r v) (normalW r k₁) (normalW r k₂)
    (normalU_fst r v) (normalW_fst r k₁) (normalW_fst r k₂) hj

/-- Any level-`k` vertex along the right leg of `walkThroughU` lies in its support. -/
theorem getVert_right_mem_support_walkThroughU {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {j : ℕ}
    (hj : j ≤ r) :
    ((⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)),
      fun i : Fin r ↦ if i.1 < j then (normalW r k₂).2 i else (normalU r v).2 i) ∈
      (walkThroughU r v k₁ k₂).2.2.support :=
  getVert_right_mem_support_diametralWalkThroughU (normalU r v) (normalW r k₁) (normalW r k₂)
    (normalU_fst r v) (normalW_fst r k₁) (normalW_fst r k₂) hj

/-- Any level-`k` vertex along the left leg of `walkThroughW` lies in its support. -/
theorem getVert_left_mem_support_walkThroughW {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {j : ℕ}
    (hj : j ≤ r) :
    ((⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)),
      fun i : Fin r ↦ if i.1 < j then (normalW r v).2 i else (normalU r k₁).2 i) ∈
      (walkThroughW r v k₁ k₂).2.2.support :=
  getVert_left_mem_support_diametralWalkThroughW (normalW r v) (normalU r k₁) (normalU r k₂)
    (normalW_fst r v) (normalU_fst r k₁) (normalU_fst r k₂) hj

/-- Any level-`k` vertex along the right leg of `walkThroughW` lies in its support. -/
theorem getVert_right_mem_support_walkThroughW {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {j : ℕ}
    (hj : j ≤ r) :
    ((⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1)),
      fun i : Fin r ↦ if i.1 < j then (normalW r v).2 i else (normalU r k₂).2 i) ∈
      (walkThroughW r v k₁ k₂).2.2.support :=
  getVert_right_mem_support_diametralWalkThroughW (normalW r v) (normalU r k₁) (normalU r k₂)
    (normalW_fst r v) (normalU_fst r k₁) (normalU_fst r k₂) hj

/-- `walkThroughU` is a geodesic whenever its endpoints have opposite colors. -/
theorem isGeodesic_walkThroughU {r : ℕ} (hr : 1 ≤ r) {v k₁ k₂ : Fin (2 ^ r)}
    (hcol : wColor r k₁ ≠ wColor r k₂) : (walkThroughU r v k₁ k₂).2.2.IsGeodesic := by
  dsimp only [walkThroughU]
  refine isGeodesic_diametralWalkThroughU hr (normalU_fst r v) (normalW_fst r k₁)
    (normalW_fst r k₂) ?_
  rw [normalW_snd, normalW_snd, levelLastColor_butterflyFinEquiv hr,
    levelLastColor_butterflyFinEquiv hr]
  exact hcol

/-- `walkThroughW` is a geodesic whenever its endpoints have opposite colors. -/
theorem isGeodesic_walkThroughW {r : ℕ} (hr : 1 ≤ r) {v k₁ k₂ : Fin (2 ^ r)}
    (hcol : uColor r k₁ ≠ uColor r k₂) : (walkThroughW r v k₁ k₂).2.2.IsGeodesic := by
  dsimp only [walkThroughW]
  refine isGeodesic_diametralWalkThroughW hr (normalW_fst r v) (normalU_fst r k₁)
    (normalU_fst r k₂) ?_
  rw [normalU_snd, normalU_snd, levelZeroColor_butterflyFinEquiv hr,
    levelZeroColor_butterflyFinEquiv hr]
  exact hcol

/-- The midpoint `normalU r k` lies in the support of `walkThroughU r v k₁ k₂` when `v.1 = k.1`. -/
theorem mem_walkThroughU_mid {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : v.1 = k.1) : normalU r k ∈ (walkThroughU r v k₁ k₂).2.2.support := by
  obtain rfl : v = k := Fin.ext h
  exact mem_support_diametralWalkThroughU_mid r _ _ _
    (normalU_fst r _) (normalW_fst r _) (normalW_fst r _)

/-- The left endpoint `normalW r k` lies in the support of `walkThroughU` when `k₁.1 = k.1`. -/
theorem mem_walkThroughU_left {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : k₁.1 = k.1) : normalW r k ∈ (walkThroughU r v k₁ k₂).2.2.support := by
  obtain rfl : k₁ = k := Fin.ext h
  dsimp only [walkThroughU]
  exact Walk.start_mem_support _

/-- The right endpoint `normalW r k` lies in the support of `walkThroughU` when `k₂.1 = k.1`. -/
theorem mem_walkThroughU_right {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : k₂.1 = k.1) : normalW r k ∈ (walkThroughU r v k₁ k₂).2.2.support := by
  obtain rfl : k₂ = k := Fin.ext h
  dsimp only [walkThroughU]
  exact Walk.end_mem_support _

/-- The midpoint `normalW r k` lies in the support of `walkThroughW r v k₁ k₂` when `v.1 = k.1`. -/
theorem mem_walkThroughW_mid {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : v.1 = k.1) : normalW r k ∈ (walkThroughW r v k₁ k₂).2.2.support := by
  obtain rfl : v = k := Fin.ext h
  exact mem_support_diametralWalkThroughW_mid r _ _ _
    (normalW_fst r _) (normalU_fst r _) (normalU_fst r _)

/-- The left endpoint `normalU r k` lies in the support of `walkThroughW` when `k₁.1 = k.1`. -/
theorem mem_walkThroughW_left {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : k₁.1 = k.1) : normalU r k ∈ (walkThroughW r v k₁ k₂).2.2.support := by
  obtain rfl : k₁ = k := Fin.ext h
  dsimp only [walkThroughW]
  exact Walk.start_mem_support _

/-- The right endpoint `normalU r k` lies in the support of `walkThroughW` when `k₂.1 = k.1`. -/
theorem mem_walkThroughW_right {r : ℕ} (v k₁ k₂ : Fin (2 ^ r)) {k : Fin (2 ^ r)}
    (h : k₂.1 = k.1) : normalU r k ∈ (walkThroughW r v k₁ k₂).2.2.support := by
  obtain rfl : k₂ = k := Fin.ext h
  dsimp only [walkThroughW]
  exact Walk.end_mem_support _

/-- Stage 1 family (part 1): `j`-th diametral walk through `normalU r j` with endpoints
`normalW r j` (red) and `normalW r (j + 4 * 2 ^ (r - 3))` (blue). -/
def stage1LeftWalk (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  walkThroughU r
    ⟨j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨j.1 + 4 * 2 ^ (r - 3), by have := two_pow_eq_eight_mul hr; omega⟩

/-- Stage 1 family (part 2): `j`-th diametral walk through `normalU r (7 * 2 ^ (r - 3) + j)` with
endpoints `normalW r (7 * 2 ^ (r - 3) + j)` (blue) and `normalW r (3 * 2 ^ (r - 3) + j)` (red). -/
def stage1RightWalk (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  walkThroughU r
    ⟨7 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨7 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨3 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Stage 2 family (part 1): diametral walk through `normalW r (2 ^ (r - 3) + 2 * j)` with
endpoints `normalU r (2 ^ (r - 3) + 2 * j)` (blue) and `normalU r (2 ^ (r - 3) + 2 * j + 1)`
(red). -/
def stage2LeftWalk (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  walkThroughW r
    ⟨2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Stage 2 family (part 2): diametral walk through `normalW r (5 * 2 ^ (r - 3) + 2 * j + 1)` with
endpoints `normalU r (5 * 2 ^ (r - 3) + 2 * j + 1)` (red) and
`normalU r (5 * 2 ^ (r - 3) + 2 * j)` (blue). -/
def stage2RightWalk (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  walkThroughW r
    ⟨5 * 2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨5 * 2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩
    ⟨5 * 2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Definitional expansion of `stage1LeftWalk`. -/
theorem stage1LeftWalk_def (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage1LeftWalk r hr j = walkThroughU r
      ⟨j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨j.1 + 4 * 2 ^ (r - 3), by have := two_pow_eq_eight_mul hr; omega⟩ := by rfl

/-- Definitional expansion of `stage1RightWalk`. -/
theorem stage1RightWalk_def (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage1RightWalk r hr j = walkThroughU r
      ⟨7 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨7 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨3 * 2 ^ (r - 3) + j.1, by have := two_pow_eq_eight_mul hr; omega⟩ := by rfl

/-- Definitional expansion of `stage2LeftWalk`. -/
theorem stage2LeftWalk_def (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage2LeftWalk r hr j = walkThroughW r
      ⟨2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩ := by rfl

/-- Definitional expansion of `stage2RightWalk`. -/
theorem stage2RightWalk_def (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage2RightWalk r hr j = walkThroughW r
      ⟨5 * 2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨5 * 2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩
      ⟨5 * 2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩ := by rfl

/-- Enumeration of red vertices in `A' ∪ B'` at level `0` (`U^r`). -/
def uRedIdx (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) : Fin (2 ^ r) :=
  ⟨3 * 2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Enumeration of blue vertices in `A' ∪ B'` at level `0` (`U^b`). -/
def uBlueIdx (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) : Fin (2 ^ r) :=
  ⟨3 * 2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Enumeration of red vertices in `C'` at level `r` (`W^r`). -/
def wRedIdx (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) : Fin (2 ^ r) :=
  ⟨2 ^ (r - 3) + 2 * j.1 + 1, by have := two_pow_eq_eight_mul hr; omega⟩

/-- Enumeration of blue vertices in `D'` at level `r` (`W^b`). -/
def wBlueIdx (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) : Fin (2 ^ r) :=
  ⟨5 * 2 ^ (r - 3) + 2 * j.1, by have := two_pow_eq_eight_mul hr; omega⟩

@[simp] theorem uRedIdx_val (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    (uRedIdx r hr j).1 = 3 * 2 ^ (r - 3) + 2 * j.1 + 1 := by rfl

@[simp] theorem uBlueIdx_val (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    (uBlueIdx r hr j).1 = 3 * 2 ^ (r - 3) + 2 * j.1 := by rfl

@[simp] theorem wRedIdx_val (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    (wRedIdx r hr j).1 = 2 ^ (r - 3) + 2 * j.1 + 1 := by rfl

@[simp] theorem wBlueIdx_val (r : ℕ) (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    (wBlueIdx r hr j).1 = 5 * 2 ^ (r - 3) + 2 * j.1 := by rfl

@[simp] theorem uColor_uRedIdx {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    uColor r (uRedIdx r hr j) = .red :=
  (uColor_eq_red_iff _ _).mpr
    (odd_two_mul_add_one_of_even (Even.mul_left (even_two_pow_sub_three hr) 3) j.1)

@[simp] theorem uColor_uBlueIdx {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    uColor r (uBlueIdx r hr j) = .blue :=
  (uColor_eq_blue_iff _ _).mpr
    (even_two_mul_of_even (Even.mul_left (even_two_pow_sub_three hr) 3) j.1)

@[simp] theorem wColor_wRedIdx {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    wColor r (wRedIdx r hr j) = .red := by
  rw [wColor_eq_red_iff, two_pow_sub_one_eq_four_mul hr, wRedIdx_val]; omega

@[simp] theorem wColor_wBlueIdx {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    wColor r (wBlueIdx r hr j) = .blue := by
  rw [wColor_eq_blue_iff, two_pow_sub_one_eq_four_mul hr, wBlueIdx_val]; omega

/-- Index witness for `uRedIdx`. -/
theorem exists_uRedIdx_eq {r : ℕ} (hr : 4 ≤ r) {k : Fin (2 ^ r)}
    (hlo : 3 * 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 5 * 2 ^ (r - 3)) (hodd : Odd k.1) :
    ∃ j : Fin (2 ^ (r - 3)), uRedIdx r hr j = k := by
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr; obtain ⟨p, hp⟩ := hodd
  refine ⟨⟨(k.1 - 3 * 2 ^ (r - 3) - 1) / 2, by omega⟩, Fin.ext ?_⟩
  rw [uRedIdx_val]; dsimp only; omega

/-- Index witness for `uBlueIdx`. -/
theorem exists_uBlueIdx_eq {r : ℕ} (hr : 4 ≤ r) {k : Fin (2 ^ r)}
    (hlo : 3 * 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 5 * 2 ^ (r - 3)) (hev : Even k.1) :
    ∃ j : Fin (2 ^ (r - 3)), uBlueIdx r hr j = k := by
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr; obtain ⟨p, hp⟩ := hev
  refine ⟨⟨(k.1 - 3 * 2 ^ (r - 3)) / 2, by omega⟩, Fin.ext ?_⟩
  rw [uBlueIdx_val]; dsimp only; omega

/-- Index witness for `wRedIdx`. -/
theorem exists_wRedIdx_eq {r : ℕ} (hr : 4 ≤ r) {k : Fin (2 ^ r)}
    (hlo : 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 3 * 2 ^ (r - 3)) (hodd : Odd k.1) :
    ∃ j : Fin (2 ^ (r - 3)), wRedIdx r hr j = k := by
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr; obtain ⟨p, hp⟩ := hodd
  refine ⟨⟨(k.1 - 2 ^ (r - 3) - 1) / 2, by omega⟩, Fin.ext ?_⟩
  rw [wRedIdx_val]; dsimp only; omega

/-- Index witness for `wBlueIdx`. -/
theorem exists_wBlueIdx_eq {r : ℕ} (hr : 4 ≤ r) {k : Fin (2 ^ r)}
    (hlo : 5 * 2 ^ (r - 3) ≤ k.1) (hhi : k.1 < 7 * 2 ^ (r - 3)) (hev : Even k.1) :
    ∃ j : Fin (2 ^ (r - 3)), wBlueIdx r hr j = k := by
  obtain ⟨q, hq⟩ := even_two_pow_sub_three hr; obtain ⟨p, hp⟩ := hev
  refine ⟨⟨(k.1 - 5 * 2 ^ (r - 3)) / 2, by omega⟩, Fin.ext ?_⟩
  rw [wBlueIdx_val]; dsimp only; omega

/-- First Stage 3 block walk `P_{u^r(i)}(w^r(i), w^b(i))`. -/
def stage3Block1 (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j : Fin (2 ^ (r - 3)) := ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  walkThroughU r (uRedIdx r hr j) (wRedIdx r hr j) (wBlueIdx r hr j)

/-- Second Stage 3 block walk `P_{w^r(ℓ+i)}(u^r(ℓ+i), u^b(i))`. -/
def stage3Block2 (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₀ : Fin (2 ^ (r - 3)) := ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  let j₁ : Fin (2 ^ (r - 3)) :=
    ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  walkThroughW r (wRedIdx r hr j₁) (uRedIdx r hr j₁) (uBlueIdx r hr j₀)

/-- Third Stage 3 block walk `P_{w^b(2ℓ+i)}(u^b(2ℓ+i), u^r(2ℓ+i))`. -/
def stage3Block3 (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₂ : Fin (2 ^ (r - 3)) :=
    ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  walkThroughW r (wBlueIdx r hr j₂) (uBlueIdx r hr j₂) (uRedIdx r hr j₂)

/-- Fourth Stage 3 block walk `P_{u^b(ℓ+i)}(w^b(ℓ+i), w^r(2ℓ+i))`. -/
def stage3Block4 (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₁ : Fin (2 ^ (r - 3)) :=
    ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  let j₂ : Fin (2 ^ (r - 3)) :=
    ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩
  walkThroughU r (uBlueIdx r hr j₁) (wBlueIdx r hr j₁) (wRedIdx r hr j₂)

/-- First Stage 3 remainder walk `P_{u^r(3ℓ)}(w^r(3ℓ), w^b(3ℓ))`. -/
def stage3RemA (r : ℕ) (hr : 4 ≤ r) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₀ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3), by exact three_mul_div_three_lt⟩
  walkThroughU r (uRedIdx r hr j₀) (wRedIdx r hr j₀) (wBlueIdx r hr j₀)

/-- Trivial Stage 3 remainder walk `Walk.nil` at `u^b(3ℓ)` when `2 ^ (r - 3) % 3 = 1`. -/
def stage3RemNil (r : ℕ) (hr : 4 ≤ r) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₀ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3), by exact three_mul_div_three_lt⟩
  ⟨normalU r (uBlueIdx r hr j₀), normalU r (uBlueIdx r hr j₀), Walk.nil⟩

/-- Second Stage 3 remainder walk `P_{w^r(3ℓ+1)}(u^r(3ℓ+1), u^b(3ℓ))` when `2 ^ (r - 3) % 3 = 2`. -/
def stage3RemB (r : ℕ) (hr : 4 ≤ r) (_hmod : 2 ^ (r - 3) % 3 = 2) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₀ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3), by exact three_mul_div_three_lt⟩
  let j₁ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩
  walkThroughW r (wRedIdx r hr j₁) (uRedIdx r hr j₁) (uBlueIdx r hr j₀)

/-- Third Stage 3 remainder walk `P_{u^b(3ℓ+1)}(w^b(3ℓ+1), w^r(3ℓ))` when `2 ^ (r - 3) % 3 = 2`. -/
def stage3RemC (r : ℕ) (hr : 4 ≤ r) (_hmod : 2 ^ (r - 3) % 3 = 2) :
    Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v :=
  let j₀ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3), by exact three_mul_div_three_lt⟩
  let j₁ : Fin (2 ^ (r - 3)) := ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩
  walkThroughU r (uBlueIdx r hr j₁) (wBlueIdx r hr j₁) (wRedIdx r hr j₀)

/-- Definitional expansion of `stage3Block1`. -/
theorem stage3Block1_def (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block1 r hr i = walkThroughU r
      (uRedIdx r hr ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (wRedIdx r hr ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (wBlueIdx r hr ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩) := by rfl

/-- Definitional expansion of `stage3Block2`. -/
theorem stage3Block2_def (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block2 r hr i = walkThroughW r
      (wRedIdx r hr ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (uRedIdx r hr ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (uBlueIdx r hr ⟨i.1, by have := three_mul_div_three_lt (r := r); omega⟩) := by rfl

/-- Definitional expansion of `stage3Block3`. -/
theorem stage3Block3_def (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block3 r hr i = walkThroughW r
      (wBlueIdx r hr
        ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (uBlueIdx r hr
        ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (uRedIdx r hr
        ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩) := by rfl

/-- Definitional expansion of `stage3Block4`. -/
theorem stage3Block4_def (r : ℕ) (hr : 4 ≤ r) (i : Fin (2 ^ (r - 3) / 3)) :
    stage3Block4 r hr i = walkThroughU r
      (uBlueIdx r hr ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (wBlueIdx r hr ⟨2 ^ (r - 3) / 3 + i.1, by have := three_mul_div_three_lt (r := r); omega⟩)
      (wRedIdx r hr
        ⟨2 * (2 ^ (r - 3) / 3) + i.1, by have := three_mul_div_three_lt (r := r); omega⟩) := by rfl

/-- Definitional expansion of `stage3RemA`. -/
theorem stage3RemA_def (r : ℕ) (hr : 4 ≤ r) :
    stage3RemA r hr = walkThroughU r
      (uRedIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩)
      (wRedIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩)
      (wBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩) := by rfl

/-- Definitional expansion of `stage3RemNil`. -/
theorem stage3RemNil_def (r : ℕ) (hr : 4 ≤ r) :
    stage3RemNil r hr =
      ⟨normalU r (uBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩),
       normalU r (uBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩), Walk.nil⟩ := by
  rfl

/-- Definitional expansion of `stage3RemB`. -/
theorem stage3RemB_def (r : ℕ) (hr : 4 ≤ r) (hmod : 2 ^ (r - 3) % 3 = 2) :
    stage3RemB r hr hmod = walkThroughW r
      (wRedIdx r hr ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩)
      (uRedIdx r hr ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩)
      (uBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩) := by rfl

/-- Definitional expansion of `stage3RemC`. -/
theorem stage3RemC_def (r : ℕ) (hr : 4 ≤ r) (hmod : 2 ^ (r - 3) % 3 = 2) :
    stage3RemC r hr hmod = walkThroughU r
      (uBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩)
      (wBlueIdx r hr ⟨3 * (2 ^ (r - 3) / 3) + 1, by omega⟩)
      (wRedIdx r hr ⟨3 * (2 ^ (r - 3) / 3), three_mul_div_three_lt⟩) := by rfl

/-- Finite Stage 1 geodesic family of cardinality at most `2 * 2 ^ (r - 3)`. -/
noncomputable def stage1Finset (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) := by
  classical
  exact (Finset.univ.image (stage1LeftWalk r hr)) ∪ (Finset.univ.image (stage1RightWalk r hr))

/-- Finite Stage 2 geodesic family of cardinality at most `2 * 2 ^ (r - 3)`. -/
noncomputable def stage2Finset (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) := by
  classical
  exact (Finset.univ.image (stage2LeftWalk r hr)) ∪ (Finset.univ.image (stage2RightWalk r hr))

/-- Core `4 * ℓ` Stage 3 geodesic block finset. -/
noncomputable def stage3CoreFinset (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) := by
  classical
  exact ((Finset.univ.image (stage3Block1 r hr)) ∪ (Finset.univ.image (stage3Block2 r hr))) ∪
    ((Finset.univ.image (stage3Block3 r hr)) ∪ (Finset.univ.image (stage3Block4 r hr)))

/-- Remainder Stage 3 geodesic finset (size `2` if `2 ^ (r - 3) % 3 = 1`, else `3`). -/
noncomputable def stage3RemFinset (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  if hmod : 2 ^ (r - 3) % 3 = 2 then
    {stage3RemA r hr, stage3RemB r hr hmod, stage3RemC r hr hmod}
  else
    {stage3RemA r hr, stage3RemNil r hr}

/-- Finite Stage 3 geodesic family of cardinality `4 * ℓ + 2` (when `2 ^ (r - 3) % 3 = 1`) or
`4 * ℓ + 3` (when `2 ^ (r - 3) % 3 = 2`), where `ℓ = 2 ^ (r - 3) / 3`. -/
noncomputable def stage3Finset (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) := by
  classical
  exact stage3CoreFinset r hr ∪ stage3RemFinset r hr

/-- Complete three-stage geodesic cover finset of `butterflyGraph r` for `4 ≤ r`. -/
noncomputable def butterflyUpperCover (r : ℕ) (hr : 4 ≤ r) :
    Finset (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) := by
  classical
  exact (stage1Finset r hr ∪ stage2Finset r hr) ∪ stage3Finset r hr

/-- Membership characterization for `stage1Finset r hr`. -/
theorem mem_stage1Finset_iff {r : ℕ} {hr : 4 ≤ r}
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage1Finset r hr ↔
      (∃ j : Fin (2 ^ (r - 3)), stage1LeftWalk r hr j = p) ∨
        (∃ j : Fin (2 ^ (r - 3)), stage1RightWalk r hr j = p) := by
  classical
  dsimp only [stage1Finset]
  simp [Finset.mem_union, Finset.mem_image]

/-- Membership characterization for `stage2Finset r hr`. -/
theorem mem_stage2Finset_iff {r : ℕ} {hr : 4 ≤ r}
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage2Finset r hr ↔
      (∃ j : Fin (2 ^ (r - 3)), stage2LeftWalk r hr j = p) ∨
        (∃ j : Fin (2 ^ (r - 3)), stage2RightWalk r hr j = p) := by
  classical
  dsimp only [stage2Finset]
  simp [Finset.mem_union, Finset.mem_image]

/-- Membership characterization for `stage3CoreFinset r hr`. -/
theorem mem_stage3CoreFinset_iff {r : ℕ} {hr : 4 ≤ r}
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage3CoreFinset r hr ↔
      ((∃ i : Fin (2 ^ (r - 3) / 3), stage3Block1 r hr i = p) ∨
          (∃ i : Fin (2 ^ (r - 3) / 3), stage3Block2 r hr i = p)) ∨
        ((∃ i : Fin (2 ^ (r - 3) / 3), stage3Block3 r hr i = p) ∨
          (∃ i : Fin (2 ^ (r - 3) / 3), stage3Block4 r hr i = p)) := by
  classical
  dsimp only [stage3CoreFinset]
  simp [Finset.mem_union, Finset.mem_image, or_assoc]

/-- Membership characterization for `stage3RemFinset r hr` when `2 ^ (r - 3) % 3 = 2`. -/
theorem mem_stage3RemFinset_iff_of_mod_eq_two {r : ℕ} {hr : 4 ≤ r}
    (hmod : 2 ^ (r - 3) % 3 = 2)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage3RemFinset r hr ↔
      p = stage3RemA r hr ∨ p = stage3RemB r hr hmod ∨ p = stage3RemC r hr hmod := by
  dsimp only [stage3RemFinset]
  simp [hmod]

/-- Membership characterization for `stage3RemFinset r hr` when `2 ^ (r - 3) % 3 ≠ 2`. -/
theorem mem_stage3RemFinset_iff_of_mod_ne_two {r : ℕ} {hr : 4 ≤ r}
    (hmod : 2 ^ (r - 3) % 3 ≠ 2)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage3RemFinset r hr ↔ p = stage3RemA r hr ∨ p = stage3RemNil r hr := by
  dsimp only [stage3RemFinset]
  simp [hmod]

/-- Membership characterization for `stage3Finset r hr`. -/
theorem mem_stage3Finset_iff {r : ℕ} {hr : 4 ≤ r}
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ stage3Finset r hr ↔ p ∈ stage3CoreFinset r hr ∨ p ∈ stage3RemFinset r hr := by
  classical
  dsimp only [stage3Finset]
  exact Finset.mem_union

/-- Membership characterization for `butterflyUpperCover r hr`. -/
theorem mem_butterflyUpperCover_iff {r : ℕ} {hr : 4 ≤ r}
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v} :
    p ∈ butterflyUpperCover r hr ↔
      (p ∈ stage1Finset r hr ∨ p ∈ stage2Finset r hr) ∨ p ∈ stage3Finset r hr := by
  classical
  dsimp only [butterflyUpperCover]
  simp [Finset.mem_union, or_assoc]

/-- Membership of `stage1LeftWalk r hr j` in `stage1Finset r hr`. -/
theorem stage1LeftWalk_mem_stage1Finset {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage1LeftWalk r hr j ∈ stage1Finset r hr :=
  mem_stage1Finset_iff.mpr (Or.inl ⟨j, rfl⟩)

/-- Membership of `stage1RightWalk r hr j` in `stage1Finset r hr`. -/
theorem stage1RightWalk_mem_stage1Finset {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage1RightWalk r hr j ∈ stage1Finset r hr :=
  mem_stage1Finset_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Membership of `stage2LeftWalk r hr j` in `stage2Finset r hr`. -/
theorem stage2LeftWalk_mem_stage2Finset {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage2LeftWalk r hr j ∈ stage2Finset r hr :=
  mem_stage2Finset_iff.mpr (Or.inl ⟨j, rfl⟩)

/-- Membership of `stage2RightWalk r hr j` in `stage2Finset r hr`. -/
theorem stage2RightWalk_mem_stage2Finset {r : ℕ} (hr : 4 ≤ r) (j : Fin (2 ^ (r - 3))) :
    stage2RightWalk r hr j ∈ stage2Finset r hr :=
  mem_stage2Finset_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Membership of `stage1Finset r hr` elements in `butterflyUpperCover r hr`. -/
theorem mem_butterflyUpperCover_of_stage1 {r : ℕ} (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage1Finset r hr) : p ∈ butterflyUpperCover r hr :=
  mem_butterflyUpperCover_iff.mpr (Or.inl (Or.inl hp))

/-- Membership of `stage2Finset r hr` elements in `butterflyUpperCover r hr`. -/
theorem mem_butterflyUpperCover_of_stage2 {r : ℕ} (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage2Finset r hr) : p ∈ butterflyUpperCover r hr :=
  mem_butterflyUpperCover_iff.mpr (Or.inl (Or.inr hp))

/-- Membership of `stage3Finset r hr` elements in `butterflyUpperCover r hr`. -/
theorem mem_butterflyUpperCover_of_stage3 {r : ℕ} (hr : 4 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ stage3Finset r hr) : p ∈ butterflyUpperCover r hr :=
  mem_butterflyUpperCover_iff.mpr (Or.inr hp)

/-- Cardinality bound on `stage1Finset r hr`. -/
theorem card_stage1Finset_le (r : ℕ) (hr : 4 ≤ r) :
    (stage1Finset r hr).card ≤ 2 * 2 ^ (r - 3) := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  calc (Finset.univ.image (stage1LeftWalk r hr)).card +
        (Finset.univ.image (stage1RightWalk r hr)).card
      ≤ (Finset.univ : Finset (Fin (2 ^ (r - 3)))).card +
          (Finset.univ : Finset (Fin (2 ^ (r - 3)))).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * 2 ^ (r - 3) := by simp [two_mul]

/-- Cardinality bound on `stage2Finset r hr`. -/
theorem card_stage2Finset_le (r : ℕ) (hr : 4 ≤ r) :
    (stage2Finset r hr).card ≤ 2 * 2 ^ (r - 3) := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  calc (Finset.univ.image (stage2LeftWalk r hr)).card +
        (Finset.univ.image (stage2RightWalk r hr)).card
      ≤ (Finset.univ : Finset (Fin (2 ^ (r - 3)))).card +
          (Finset.univ : Finset (Fin (2 ^ (r - 3)))).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * 2 ^ (r - 3) := by simp [two_mul]

/-- Cardinality bound on `stage3Finset r hr`. -/
theorem card_stage3Finset_le (r : ℕ) (hr : 4 ≤ r) :
    (stage3Finset r hr).card ≤ 4 * (2 ^ (r - 3) / 3) +
      if 2 ^ (r - 3) % 3 = 2 then 3 else 2 := by
  classical
  have hcore : (stage3CoreFinset r hr).card ≤ 4 * (2 ^ (r - 3) / 3) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h12 : ((Finset.univ.image (stage3Block1 r hr)) ∪
        (Finset.univ.image (stage3Block2 r hr))).card ≤ 2 * (2 ^ (r - 3) / 3) :=
      (Finset.card_union_le _ _).trans
        ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul]))
    have h34 : ((Finset.univ.image (stage3Block3 r hr)) ∪
        (Finset.univ.image (stage3Block4 r hr))).card ≤ 2 * (2 ^ (r - 3) / 3) :=
      (Finset.card_union_le _ _).trans
        ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul]))
    omega
  have hrem : (stage3RemFinset r hr).card ≤ if 2 ^ (r - 3) % 3 = 2 then 3 else 2 := by
    dsimp only [stage3RemFinset]; split_ifs
    · exact (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    · exact (Finset.card_insert_le _ _).trans (by simp)
  exact (Finset.card_union_le _ _).trans (add_le_add hcore hrem)

/-- Cardinality of `butterflyUpperCover r hr` is bounded by the sum of Stages 1–3. -/
theorem card_butterflyUpperCover_le_sum (r : ℕ) (hr : 4 ≤ r) :
    (butterflyUpperCover r hr).card ≤
      (stage1Finset r hr).card + (stage2Finset r hr).card + (stage3Finset r hr).card := by
  classical
  exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)

end StageConstructions

end Papers.arxiv_2210_12675
