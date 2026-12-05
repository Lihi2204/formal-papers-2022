module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "Sets Avoiding Full-Rank
   Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small", arXiv:2208.14266,
   https://arxiv.org/abs/2208.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14266.ConstantBounds
public import Papers.arxiv_2208_14266.PatternGeometry
public import Papers.arxiv_2208_14266.SliceRank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially Small Bounds for Sets Avoiding Full-Rank Three-Point Patterns

This module assembles the main theorem and geometric corollaries of Mohamed Omar, *Sets Avoiding
Full-Rank Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small*
(`arXiv:2208.14266v1`), proved under standard Lean axioms:

1. **General Full-Rank `(m + 1)`-Point Slice-Rank and Chernoff Bounds**:
   `avoiding_fullRankRPoint_card_le_monomialCount` and `avoiding_fullRankRPoint_card_le_chernoff`
   formalize the full-rank `(m + 1)`-point slice-rank reduction (`2 ≤ m`, i.e. `r ≥ 3`) up to the
   generating-function upper bound in terms of `m = r / (r - 2)`.
2. **Main Exponential Upper Bound for Full-Rank Three-Point Patterns**:
   * `avoiding_fullRankThreePoint_card_le`: unconditional bound
     `(A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (k * n)` and
     `sliceRankConst (Fintype.card F) < Fintype.card F` over every finite field `F`.
   * `main_theorem_of_three_le_card`: generalized bound with
     `0.8414 * q ≤ sliceRankConst q ≤ 0.9184 * q` for every finite field of size `3 ≤ q`.
   * `main_theorem`: the odd-prime-power main theorem matching the standing hypothesis of
     `arXiv:2208.14266v1`.
3. **Geometric Corollaries in `(Fin n → F)^2`**:
   * `corollary_right_isosceles` and `avoiding_rightIsosceles_card_le`: Kovač's exponential bound
     for sets in `(Fin n → F)^2` avoiding right-angled isosceles triples.
   * `avoiding_fortyFiveDeg_card_le`: $45^\circ$ isosceles pattern bound when `2 * c ^ 2 = 1`
     (including `F = ZMod 7`, `c = 5`).
   * `corollary_equilateral`: exponential bound for subsets of `(Fin n → F)^2` containing no
     equilateral triangle when `|F|` is odd and `3` is a square in `F`.
4. **Intended-Domain Joint Non-Vacuity Witnesses**:
   `main_and_isosceles_nonvacuity_f5` (a `25`-element subspace in `(Fin 2 → ZMod 5)^2`) and
   `equilateral_corollary_nonvacuity_f11` (an `11`-element subspace in `(Fin 1 → ZMod 11)^2`).

## Main declarations

* `Papers.arxiv_2208_14266.avoiding_fullRankRPoint_card_le_monomialCount`
* `Papers.arxiv_2208_14266.avoiding_fullRankRPoint_card_le_chernoff`
* `Papers.arxiv_2208_14266.avoiding_fullRankThreePoint_card_le`
* `Papers.arxiv_2208_14266.main_theorem_of_three_le_card`
* `Papers.arxiv_2208_14266.main_theorem`
* `Papers.arxiv_2208_14266.corollary_right_isosceles`
* `Papers.arxiv_2208_14266.avoiding_rightIsosceles_card_le`
* `Papers.arxiv_2208_14266.avoiding_fortyFiveDeg_card_le`
* `Papers.arxiv_2208_14266.corollary_equilateral`
* `Papers.arxiv_2208_14266.main_and_isosceles_nonvacuity_f5`
* `Papers.arxiv_2208_14266.equilateral_corollary_nonvacuity_f11`

## Source correspondence

* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 127–129 and
  148–168: `avoiding_fullRankRPoint_card_le_monomialCount`,
  `avoiding_fullRankRPoint_card_le_chernoff`, `avoiding_fullRankThreePoint_card_le`,
  `main_theorem_of_three_le_card`, `main_theorem`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 170–179:
  `corollary_right_isosceles`, `avoiding_rightIsosceles_card_le`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 181–189:
  `avoiding_fortyFiveDeg_card_le`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 192–201:
  `corollary_equilateral`.

## Formalization Notes

See `README.md#formalization-notes` regarding the illustrative spread denominator note on
lines 185–188; all numbered theorems and corollaries hold as stated.
-/

public section

namespace Papers.arxiv_2208_14266

/-! ### 1. General Full-Rank `(m + 1)`-Point Slice-Rank and Chernoff Reduction -/

section GeneralRPoint

/-- If `A ⊆ (Fin n → F)^k` avoids a full-rank `(m + 1)`-point pattern (`2 ≤ m`), then `A.card` is
bounded above by `(m + 1)` times the reduced low-degree monomial count of threshold
`k * n * (m - 1) * (|F| - 1) / (m + 1)`. -/
theorem avoiding_fullRankRPoint_card_le_monomialCount {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} (hm : 2 ≤ m) {M : Fin m → Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankPattern M) {A : Finset (Fin k → Fin n → F)}
    (hA : AvoidsRPointPattern M A) :
    A.card ≤
      (m + 1) * lowDegreeMonomialCount (Fintype.card F) (k * n)
        (k * n * (m - 1) * (Fintype.card F - 1) / (m + 1)) := by
  let P := patternIndicatorPoly (n := n) (by omega : 1 ≤ m) M
  let T : (Fin (m + 1) → {x : Fin k → Fin n → F // x ∈ A}) → F :=
    fun v ↦ MvPolynomial.eval (fun p ↦ (v p.1).1 p.2.1 p.2.2) P
  have hdiag : ∀ v : Fin (m + 1) → {x : Fin k → Fin n → F // x ∈ A},
      T v ≠ 0 ↔ ∀ a b : Fin (m + 1), v a = v b :=
    eval_patternIndicatorPoly_diagonal hm hfr hA
  have hcard : A.card = sliceRank T := by
    rw [← Fintype.card_coe A]
    exact tao_slice_rank (by omega : 2 ≤ m + 1) hdiag
  rw [hcard]
  exact sliceRank_eval_mvPolynomial_le (by omega : 1 ≤ m + 1) A P
    (patternIndicatorPoly_totalDegree_le (by omega : 1 ≤ m) M)

/-- Probabilistic / Chernoff upper bound for a subset `A ⊆ (Fin n → F)^k` avoiding a full-rank
`(m + 1)`-point pattern (`2 ≤ m`), valid for every `x ∈ (0, 1)`. -/
theorem avoiding_fullRankRPoint_card_le_chernoff {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} (hm : 2 ≤ m) {M : Fin m → Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankPattern M) {A : Finset (Fin k → Fin n → F)}
    (hA : AvoidsRPointPattern M A) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (A.card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((1 - x ^ Fintype.card F) /
          (x ^ (((Fintype.card F : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 2))) *
            (1 - x))) ^ (k * n) := by
  have hq : 1 ≤ Fintype.card F := le_of_lt Fintype.one_lt_card
  have hmon := avoiding_fullRankRPoint_card_le_monomialCount hm hfr hA
  set q := Fintype.card F
  set B := k * n * (m - 1) * (q - 1) / (m + 1)
  set ratio : ℝ := ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 2)
  set b : ℝ := ((q : ℝ) - 1) / ratio
  have hB_le : (B : ℝ) ≤ ((k * n : ℕ) : ℝ) * b := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm_sub : (((m + 1 : ℕ) : ℝ) - 2) = ((m - 1 : ℕ) : ℝ) := by
      have hsub : (m + 1) - 2 = m - 1 := by omega
      have hcast : (((m + 1) - 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ m + 1)]; norm_num
      rw [← hcast, hsub]
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq, Nat.cast_one]
    have hdiv_le : (B : ℝ) ≤ ((k * n * (m - 1) * (q - 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      Nat.cast_div_le
    refine hdiv_le.trans_eq ?_
    simp only [b, ratio, hm_sub, ← hq_sub, Nat.cast_mul]
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ m - 1 := by omega
      positivity
    field_simp [hm_pos.ne', hm1_ne]
  have hchern := lowDegreeMonomialCount_le_rpow hq hB_le hx
  calc (A.card : ℝ)
      ≤ ((m + 1 : ℕ) : ℝ) * (lowDegreeMonomialCount q (k * n) B : ℝ) := by exact_mod_cast hmon
    _ ≤ ((m + 1 : ℕ) : ℝ) * ((1 - x ^ q) / (x ^ b * (1 - x))) ^ (k * n) :=
        mul_le_mul_of_nonneg_left hchern (by positivity)

end GeneralRPoint

/-! ### 2. Main Exponential Bound for Full-Rank Three-Point Patterns -/

section MainTheorem

private theorem three_le_card_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases hq with ⟨t, ht⟩
  omega

/-- Over every finite field `F` (without parity or size restrictions), any subset
`A ⊆ (Fin n → F)^k` avoiding a full-rank three-point pattern satisfies
`(A.card : ℝ) ≤ 3 * (sliceRankConst |F|) ^ (k * n)` with `sliceRankConst |F| < |F|`. -/
theorem avoiding_fullRankThreePoint_card_le {F : Type*} [Field F] [Fintype F]
    {k n : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankThreePointPattern M₁ M₂)
    {A : Finset (Fin k → Fin n → F)} (hA : AvoidsThreePointPattern M₁ M₂ A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (k * n) ∧
      sliceRankConst (Fintype.card F) < (Fintype.card F : ℝ) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hmon : A.card ≤
      3 * lowDegreeMonomialCount (Fintype.card F) (k * n)
        (k * n * (Fintype.card F - 1) / 3) := by
    simpa using avoiding_fullRankRPoint_card_le_monomialCount (by decide : 2 ≤ 2)
      ((isFullRankPattern_pair_iff M₁ M₂).mpr hfr)
      ((avoidsRPointPattern_pair_iff M₁ M₂ A).mpr hA)
  have hconst := lowDegreeMonomialCount_le_sliceRankConst_pow (by omega : 1 ≤ Fintype.card F) k n
  refine ⟨?_, sliceRankConst_lt_self hq2⟩
  calc (A.card : ℝ)
      ≤ 3 * (lowDegreeMonomialCount (Fintype.card F) (k * n)
          (k * n * (Fintype.card F - 1) / 3) : ℝ) := by exact_mod_cast hmon
    _ ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (k * n) :=
        mul_le_mul_of_nonneg_left hconst (by positivity)

/-- Over every finite field `F` with `3 ≤ Fintype.card F` (both odd and even prime powers at
least `3`), if `A ⊆ (Fin n → F)^k` avoids a full-rank three-point pattern, then
`(A.card : ℝ) ≤ 3 * c_q ^ (k * n)` where `c_q = sliceRankConst (Fintype.card F)` satisfies
`0.8414 * q ≤ c_q ≤ 0.9184 * q`. -/
theorem main_theorem_of_three_le_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {k n : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankThreePointPattern M₁ M₂)
    {A : Finset (Fin k → Fin n → F)} (hA : AvoidsThreePointPattern M₁ M₂ A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (k * n) ∧
      0.8414 * (Fintype.card F : ℝ) ≤ sliceRankConst (Fintype.card F) ∧
      sliceRankConst (Fintype.card F) ≤ 0.9184 * (Fintype.card F : ℝ) :=
  ⟨(avoiding_fullRankThreePoint_card_le hfr hA).1, sliceRankConst_bounds hq⟩

/-- **Main Theorem**: over any finite field `F` of odd prime-power cardinality, if
`A ⊆ (Fin n → F)^k` avoids a full-rank three-point pattern generated by `M₁, M₂`, then
`(A.card : ℝ) ≤ 3 * c_q ^ (k * n)` where `c_q = sliceRankConst (Fintype.card F)` satisfies
`0.8414 * q ≤ c_q ≤ 0.9184 * q`. -/
theorem main_theorem {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {k n : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankThreePointPattern M₁ M₂)
    {A : Finset (Fin k → Fin n → F)} (hA : AvoidsThreePointPattern M₁ M₂ A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (k * n) ∧
      0.8414 * (Fintype.card F : ℝ) ≤ sliceRankConst (Fintype.card F) ∧
      sliceRankConst (Fintype.card F) ≤ 0.9184 * (Fintype.card F : ℝ) :=
  main_theorem_of_three_le_card (three_le_card_of_odd_card hq) hfr hA

end MainTheorem

/-! ### 3. Geometric Corollaries in `(Fin n → F)^2` -/

section Corollaries

/-- Explicit quantitative right-angled isosceles bound: over any finite field `F` of odd
cardinality, any `A ⊆ (Fin n → F)^2` avoiding right-angled isosceles triples satisfies
`(A.card : ℝ) ≤ 3 * (sliceRankConst |F|) ^ (2 * n)` with
`0.8414 * |F| ≤ sliceRankConst |F| ≤ 0.9184 * |F|`. -/
theorem avoiding_rightIsosceles_card_le {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} {A : Finset (Fin 2 → Fin n → F)}
    (hA : AvoidsRightIsosceles A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (2 * n) ∧
      0.8414 * (Fintype.card F : ℝ) ≤ sliceRankConst (Fintype.card F) ∧
      sliceRankConst (Fintype.card F) ≤ 0.9184 * (Fintype.card F : ℝ) :=
  main_theorem hq (isFullRankThreePointPattern_rightIsosceles_of_odd_card hq)
    ((avoidsRightIsosceles_iff_avoidsThreePointPattern A).mp hA)

/-- For every finite field `F` of odd cardinality `q`, there exists a constant `c_q ∈ (0, q)`
such that for every positive integer `n` and every subset `A ⊆ (Fin n → F)^2` avoiding
right-angled isosceles triples `![a, b], ![a + u, b + v], ![a - v, b + u]`, one has
`(A.card : ℝ) ≤ 3 * c_q ^ (2 * n)`. -/
theorem corollary_right_isosceles {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    ∃ c_q ∈ Set.Ioo (0 : ℝ) (Fintype.card F : ℝ),
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Finset (Fin 2 → Fin n → F),
        AvoidsRightIsosceles A → (A.card : ℝ) ≤ 3 * c_q ^ (2 * n) := by
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_odd_card hq
  refine ⟨sliceRankConst (Fintype.card F),
    ⟨sliceRankConst_pos (by omega), sliceRankConst_lt_self (by omega)⟩,
    fun _ _ A hA ↦ (avoiding_rightIsosceles_card_le hq hA).1⟩

/-- Over any finite field `F` of odd cardinality with `2 * c ^ 2 = 1`, subsets `A ⊆ (Fin n → F)^2`
avoiding the $45^\circ$ isosceles pattern generated by `1` and `fortyFiveDegM₂ c` satisfy
`(A.card : ℝ) ≤ 3 * (sliceRankConst |F|) ^ (2 * n)`. -/
theorem avoiding_fortyFiveDeg_card_le {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {c : F} (hc : 2 * c ^ 2 = 1)
    {n : ℕ} {A : Finset (Fin 2 → Fin n → F)}
    (hA : AvoidsThreePointPattern 1 (fortyFiveDegM₂ c) A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (2 * n) ∧
      0.8414 * (Fintype.card F : ℝ) ≤ sliceRankConst (Fintype.card F) ∧
      sliceRankConst (Fintype.card F) ≤ 0.9184 * (Fintype.card F : ℝ) :=
  main_theorem hq (isFullRankThreePointPattern_fortyFiveDeg hc) hA

/-- Over any finite field `F` of odd cardinality in which `3` is a square, if
`A ⊆ (Fin n → F)^2` contains no equilateral triangle, then
`(A.card : ℝ) ≤ 3 * c_q ^ (2 * n)` where `c_q = sliceRankConst (Fintype.card F)` satisfies
`0.8414 * q ≤ c_q ≤ 0.9184 * q`. -/
theorem corollary_equilateral {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (h3 : IsSquare (3 : F))
    {n : ℕ} {A : Finset (Fin 2 → Fin n → F)} (hA : AvoidsEquilateralTriangles A) :
    (A.card : ℝ) ≤ 3 * (sliceRankConst (Fintype.card F)) ^ (2 * n) ∧
      0.8414 * (Fintype.card F : ℝ) ≤ sliceRankConst (Fintype.card F) ∧
      sliceRankConst (Fintype.card F) ≤ 0.9184 * (Fintype.card F : ℝ) := by
  rcases exists_fullRank_avoidsThreePointPattern_of_avoidsEquilateral
      (two_ne_zero_of_odd_card hq) h3 hA with ⟨M₂, hfr, hAv⟩
  exact main_theorem hq hfr hAv

end Corollaries

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

local instance instFactPrimeFiveMain : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeElevenMain : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Intended-domain joint non-vacuity witness over `ZMod 5` at `n = 2`: the `25`-element subspace
`xAxisFinset 2 (ZMod 5) ⊆ (Fin 2 → ZMod 5)^2` simultaneously satisfies all hypotheses of
`main_theorem` and `corollary_right_isosceles` and satisfies the exponential upper bound
`25 ≤ 3 * (sliceRankConst 5) ^ 4`. -/
theorem main_and_isosceles_nonvacuity_f5 :
    (xAxisFinset 2 (ZMod 5)).card = 25 ∧
      Odd (Fintype.card (ZMod 5)) ∧
      IsFullRankThreePointPattern
        (rightIsoscelesM₁ (R := ZMod 5)) (rightIsoscelesM₂ (R := ZMod 5)) ∧
      AvoidsRightIsosceles (xAxisFinset 2 (ZMod 5)) ∧
      AvoidsThreePointPattern rightIsoscelesM₁ rightIsoscelesM₂ (xAxisFinset 2 (ZMod 5)) ∧
      (25 : ℝ) ≤ 3 * (sliceRankConst 5) ^ 4 := by
  have hodd : Odd (Fintype.card (ZMod 5)) := ⟨2, by simp⟩
  have hav_iso : AvoidsRightIsosceles (xAxisFinset 2 (ZMod 5)) :=
    avoidsRightIsosceles_xAxisFinset 2 (ZMod 5)
  have hav_pat : AvoidsThreePointPattern rightIsoscelesM₁ rightIsoscelesM₂
      (xAxisFinset 2 (ZMod 5)) :=
    (avoidsRightIsosceles_iff_avoidsThreePointPattern _).mp hav_iso
  have hfr : IsFullRankThreePointPattern
      (rightIsoscelesM₁ (R := ZMod 5)) (rightIsoscelesM₂ (R := ZMod 5)) :=
    isFullRankThreePointPattern_rightIsosceles_of_odd_card hodd
  have hmain := (main_theorem hodd hfr hav_pat).1
  have hcard : (xAxisFinset 2 (ZMod 5)).card = 25 := by simp
  have hcardF : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  refine ⟨hcard, hodd, hfr, hav_iso, hav_pat, ?_⟩
  simpa [hcard, hcardF] using hmain

/-- Intended-domain joint non-vacuity witness over `ZMod 11` at `n = 1`: the `11`-element subspace
`xAxisFinset 1 (ZMod 11) ⊆ (Fin 1 → ZMod 11)^2` simultaneously satisfies odd field cardinality,
`(3 : ZMod 11) ≠ 0`, `IsSquare (3 : ZMod 11)`, and `AvoidsEquilateralTriangles`, and satisfies the
bound `11 ≤ 3 * (sliceRankConst 11) ^ 2` of `corollary_equilateral`. -/
theorem equilateral_corollary_nonvacuity_f11 :
    (xAxisFinset 1 (ZMod 11)).card = 11 ∧
      Odd (Fintype.card (ZMod 11)) ∧
      (3 : ZMod 11) ≠ 0 ∧
      IsSquare (3 : ZMod 11) ∧
      AvoidsEquilateralTriangles (xAxisFinset 1 (ZMod 11)) ∧
      (11 : ℝ) ≤ 3 * (sliceRankConst 11) ^ 2 := by
  rcases joint_equilateral_nonvacuity_f11 with ⟨hcard, hodd, h3ne, h3sq, hav⟩
  have hcor := (corollary_equilateral hodd h3sq hav).1
  have hcardF : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  refine ⟨hcard, hodd, h3ne, h3sq, hav, ?_⟩
  simpa [hcard, hcardF] using hcor

end NonVacuity

end Papers.arxiv_2208_14266
