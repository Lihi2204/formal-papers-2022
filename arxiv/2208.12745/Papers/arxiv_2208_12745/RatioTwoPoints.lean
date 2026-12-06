module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Advances in
   the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field",
   arXiv:2208.12745 (v1), https://arxiv.org/abs/2208.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2208_12745.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Ratio of Two Points in a Skew Field (`arXiv:2208.12745v1`, Section 3.1)

Formalizes every theorem, property, remark, bijection, and sub-skew-field construction of
Section 3.1 of Zaka and Peters (`arXiv:2208.12745v1`, `Paper.1.Ratio.22.August.2022.tex`,
L260–566) for `ratio2 A B = B⁻¹ * A` over an arbitrary skew field (`[DivisionRing K]`),
together with standard Lean axioms counterexamples and sharp repairs for the local source
discrepancies in Properties 1 (L297–298), Theorem 3(2) (L345), Theorem 4 (L373, characteristic
`2` vs characteristic `≠ 2`), evaluation L439, and Theorem 7 (L508).

## Main declarations

- Uniqueness and noncommutativity: `Papers.arxiv_2208_12745.ratio2_eq_iff`,
  `Papers.arxiv_2208_12745.ratio2_unique`,
  `Papers.arxiv_2208_12745.quaternion_ratio2_ne_right`.
- Basic properties and repairs: `Papers.arxiv_2208_12745.ratio2_self`,
  `Papers.arxiv_2208_12745.ratio2_zero_left`,
  `Papers.arxiv_2208_12745.ratio2_one_left`,
  `Papers.arxiv_2208_12745.ratio2_one_left_counterexample`,
  `Papers.arxiv_2208_12745.ratio2_one_left_ne_one`,
  `Papers.arxiv_2208_12745.ratio2_zero_right_impossible`.
- Arithmetic laws and characteristic dichotomy: `Papers.arxiv_2208_12745.ratio2_inv`,
  `Papers.arxiv_2208_12745.ratio2_add_left`,
  `Papers.arxiv_2208_12745.ratio2_mul_left`,
  `Papers.arxiv_2208_12745.ratio2_mul_right`,
  `Papers.arxiv_2208_12745.ratio2_mul_right_counterexample`,
  `Papers.arxiv_2208_12745.ratio2_eq_swap_counterexample`,
  `Papers.arxiv_2208_12745.ratio2_eq_swap_iff`,
  `Papers.arxiv_2208_12745.ratio2_eq_swap_iff_of_charP_two`.
- Ratio map and sub-skew-field `R₂`: `Papers.arxiv_2208_12745.ratio2Map_bijective`,
  `Papers.arxiv_2208_12745.ratio2AddSubgroup`,
  `Papers.arxiv_2208_12745.ratio2Set_not_mulGroup`,
  `Papers.arxiv_2208_12745.ratio2Map_mul_swap_inv`,
  `Papers.arxiv_2208_12745.ratio2Subfield`,
  `Papers.arxiv_2208_12745.ratio2Subfield_eq_top`.

## Source correspondence

- `Paper.1.Ratio.22.August.2022.tex` Section 3.1 (L260–566).

## Formalization Notes

Local discrepancies disproved and repaired under standard Lean axioms:
1. Properties 1 (L297) prints `r(I : B) = r(O : I) = B⁻¹ · I = I`; the actual value for `B ≠ 0` is
   `B⁻¹`, which differs from `I` whenever `B ≠ I` (`ratio2_one_left_counterexample`).
2. Properties 1 (L298) assumes `B ≠ I` and still concludes `r(I : B) = I` by evaluating
   `r(I : I)`; when `B ≠ 0` and `B ≠ I`, `ratio2 1 B = B⁻¹ ≠ 1` (`ratio2_one_left_ne_one`).
3. Theorem 3(2) (L345) prints `r(A : B · C) = C⁻¹ · r(A : C)`; the true identity is
   `C⁻¹ · r(A : B)` (`ratio2_mul_right_counterexample`, `ratio2_mul_right`).
4. Theorem 4 (L373) claims `r(A : B) = r(B : A) ↔ A = B` without excluding `Char(K) ≠ 2`, whereas
   `r(-1 : 1) = -1 = r(1 : -1)` over `ℝ`; the sharp characterization is `A = B ∨ A = -B`, which
   collapses to `A = B` iff `Char(K) = 2` (`ratio2_eq_swap_iff`,
   `ratio2_eq_swap_iff_of_charP_two`).
5. Line L439 misprints `r_B(O) = I` (correct value is `O`: `ratio2Map_zero`).
6. Theorem 7 (L508) asserts `R₂ = {r_B(X) | X ∈ K}` is a multiplicative group, which fails at
   `0 = r_B(0) ∈ R₂`; removing `0` yields a multiplicative group `R₂ \ {0}` with unit `r_B(B) = 1`
   and inverse `(r_B(X))⁻¹ = r_X(B)` (`ratio2Set_not_mulGroup`, `ratio2Map_mul_swap_inv`).
-/

public section

namespace Papers.arxiv_2208_12745

section UniquenessAndBasicProperties

/-- Equation form of `ratio2` (L274): for `B ≠ 0`, `ratio2 A B = R ↔ A = B * R`. -/
theorem ratio2_eq_iff {K : Type*} [DivisionRing K] {A B R : K} (hB : B ≠ 0) :
    ratio2 A B = R ↔ A = B * R := by
  rw [ratio2_def]
  constructor
  · intro h
    calc A = B * (B⁻¹ * A) := by rw [← mul_assoc, mul_inv_cancel₀ hB, one_mul]
      _ = B * R := by rw [h]
  · rintro rfl
    rw [← mul_assoc, inv_mul_cancel₀ hB, one_mul]

/-- Uniqueness (L274): given `R` and `B ≠ 0`, there is a unique `A` with `ratio2 A B = R`,
namely `A = B * R`. -/
theorem ratio2_unique {K : Type*} [DivisionRing K] {B R : K} (hB : B ≠ 0) :
    ∃! A : K, ratio2 A B = R :=
  ⟨B * R, (ratio2_eq_iff hB).mpr rfl, fun _ hA ↦ (ratio2_eq_iff hB).mp hA⟩

/-- Remark (L283): in a noncommutative skew field (`Quaternion ℝ`), `ratio2 A B = B⁻¹ * A` does
not agree in general with `A * B⁻¹`. -/
theorem quaternion_ratio2_ne_right :
    ∃ A B : Quaternion ℝ, B ≠ 0 ∧ ratio2 A B ≠ A * B⁻¹ := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  refine ⟨qi, qj, ?_, ?_⟩
  · intro h
    have him := congrArg QuaternionAlgebra.imJ h
    norm_num [qj] at him
  · have hqj_inv : qj⁻¹ = -qj :=
      inv_eq_of_mul_eq_one_right (by ext <;> norm_num [qj])
    rw [ratio2_def, hqj_inv]
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    norm_num [qi, qj] at hk

/-- Properties 1 (L295): if `A = B ≠ 0`, then `ratio2 A B = 1`. -/
theorem ratio2_self {K : Type*} [DivisionRing K] {A : K} (hA : A ≠ 0) :
    ratio2 A A = 1 := by
  rw [ratio2_def, inv_mul_cancel₀ hA]

/-- Properties 1 (L296): `ratio2 0 B = 0` for `B ≠ 0`. -/
theorem ratio2_zero_left {K : Type*} [DivisionRing K] {B : K} (_hB : B ≠ 0) :
    ratio2 (0 : K) B = 0 := by
  rw [ratio2_def, mul_zero]

/-- Sharp identity for Properties 1 (L297): if `A = 1` and `B ≠ 0`, then
`ratio2 1 B = B⁻¹` (not `1` in general). -/
theorem ratio2_one_left {K : Type*} [DivisionRing K] {B : K} (_hB : B ≠ 0) :
    ratio2 (1 : K) B = B⁻¹ := by
  rw [ratio2_def, mul_one]

/-- Counterexample to Properties 1 (L297): the printed equality
`r(I : B) = r(O : I) = I` fails at `B = 2` in `ℝ`. -/
theorem ratio2_one_left_counterexample :
    (2 : ℝ) ≠ 0 ∧ ratio2 (1 : ℝ) 2 ≠ 1 ∧ ratio2 (1 : ℝ) 2 ≠ ratio2 (0 : ℝ) 1 := by
  norm_num [ratio2_def]

/-- Disproof and sharp refinement of Properties 1 (L298): when
`B ≠ 0` and `B ≠ 1`, `ratio2 1 B = B⁻¹ ≠ 1` (whereas `ratio2 1 1 = 1`). -/
theorem ratio2_one_left_ne_one {K : Type*} [DivisionRing K] {B : K} (hB0 : B ≠ 0) (hB1 : B ≠ 1) :
    ratio2 (1 : K) B ≠ 1 := by
  rw [ratio2_one_left hB0]
  intro h
  exact hB1 (inv_injective (h.trans inv_one.symm))

/-- Properties 1 (L298, valid case `A = B = 1`): `ratio2 1 1 = 1`. -/
theorem ratio2_one_one (K : Type*) [DivisionRing K] : ratio2 (1 : K) 1 = 1 :=
  ratio2_self one_ne_zero

/-- Properties 1 (L299): when `A ≠ 0` and `B = 0`, the ratio equation
`0 * R = A` has no solution (the formal "infinite point"). -/
theorem ratio2_zero_right_impossible {K : Type*} [DivisionRing K] {A : K} (hA : A ≠ 0) :
    ¬ ∃ R : K, (0 : K) * R = A := by
  rintro ⟨R, hR⟩
  rw [zero_mul] at hR
  exact hA hR.symm

end UniquenessAndBasicProperties

section RatioTwoLaws

/-- Theorem 1 (L303): if `A ≠ 0` and `B ≠ 0`, then `(ratio2 A B)⁻¹ = ratio2 B A`. -/
theorem ratio2_inv {K : Type*} [DivisionRing K] {A B : K} (_hA : A ≠ 0) (_hB : B ≠ 0) :
    (ratio2 A B)⁻¹ = ratio2 B A := by
  rw [ratio2_def, ratio2_def, mul_inv_rev, inv_inv]

/-- Theorem 2 (L322): for `C ≠ 0`, `ratio2 (A + B) C = ratio2 A C + ratio2 B C`. -/
theorem ratio2_add_left {K : Type*} [DivisionRing K] (A B C : K) (_hC : C ≠ 0) :
    ratio2 (A + B) C = ratio2 A C + ratio2 B C := by
  rw [ratio2_def, ratio2_def, ratio2_def, mul_add]

/-- Theorem 3 (L341, part 1): for `C ≠ 0`, `ratio2 (A * B) C = ratio2 A C * B`. -/
theorem ratio2_mul_left {K : Type*} [DivisionRing K] (A B C : K) (_hC : C ≠ 0) :
    ratio2 (A * B) C = ratio2 A C * B := by
  rw [ratio2_def, ratio2_def, mul_assoc]

/-- Counterexample to Theorem 3(2) (L345): the printed formula `r(A : B · C) = C⁻¹ · r(A : C)`
fails at `A = 1, B = 2, C = 1` over `ℝ`. -/
theorem ratio2_mul_right_counterexample :
    ∃ A B C : ℝ, B ≠ 0 ∧ C ≠ 0 ∧ ratio2 A (B * C) ≠ C⁻¹ * ratio2 A C :=
  ⟨1, 2, 1, by norm_num, by norm_num, by norm_num [ratio2_def]⟩

/-- Sharp repair of Theorem 3(2) (L345): for `B ≠ 0` and `C ≠ 0`,
`ratio2 A (B * C) = C⁻¹ * ratio2 A B`. -/
theorem ratio2_mul_right {K : Type*} [DivisionRing K] (A B C : K) (_hB : B ≠ 0) (_hC : C ≠ 0) :
    ratio2 A (B * C) = C⁻¹ * ratio2 A B := by
  rw [ratio2_def, ratio2_def, mul_inv_rev, mul_assoc]

/-- Left-scaling invariance (Section 3 introduction): for `k ≠ 0` and `B ≠ 0`, left
multiplication by `k` preserves `ratio2` even in a noncommutative skew field. -/
theorem ratio2_left_mul {K : Type*} [DivisionRing K] {k : K} (hk : k ≠ 0) (A B : K)
    (_hB : B ≠ 0) : ratio2 (k * A) (k * B) = ratio2 A B := by
  rw [ratio2_def, ratio2_def, mul_inv_rev, mul_assoc, ← mul_assoc k⁻¹ k A, inv_mul_cancel₀ hk,
    one_mul]

/-- Counterexample to Theorem 4 (L373): over `ℝ` (characteristic `≠ 2`),
`ratio2 (-1) 1 = ratio2 1 (-1)` holds even though `-1 ≠ 1`. -/
theorem ratio2_eq_swap_counterexample :
    (-1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ ratio2 (-1 : ℝ) 1 = ratio2 1 (-1) ∧ (-1 : ℝ) ≠ 1 := by
  norm_num [ratio2_def]

/-- Sharp repair of Theorem 4 (L373) for general characteristic: for nonzero `A, B : K`,
`ratio2 A B = ratio2 B A ↔ A = B ∨ A = -B`. -/
theorem ratio2_eq_swap_iff {K : Type*} [DivisionRing K] {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    ratio2 A B = ratio2 B A ↔ A = B ∨ A = -B := by
  have hsq : ∀ x : K, x * x = 1 ↔ x = 1 ∨ x = -1 := fun x ↦ by
    have hfac : (x - 1) * (x + 1) = x * x - 1 := by noncomm_ring
    constructor
    · intro hx
      have h0 : (x - 1) * (x + 1) = 0 := by rw [hfac, hx, sub_self]
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rintro (rfl | rfl) <;> norm_num
  have hinv_eq : ratio2 A B = ratio2 B A ↔ (ratio2 B A) * (ratio2 B A) = 1 := by
    rw [← ratio2_inv hB hA]
    constructor
    · intro h
      have hne : ratio2 B A ≠ 0 := by
        rw [ratio2_def]
        exact mul_ne_zero (inv_ne_zero hA) hB
      rw [← mul_inv_cancel₀ hne]
      exact congrArg (ratio2 B A * ·) h.symm
    · intro h
      exact inv_eq_of_mul_eq_one_left h
  rw [hinv_eq, hsq (ratio2 B A), ratio2_def]
  constructor
  · rintro (h | h)
    · have hBA : B = A := by
        calc B = A * (A⁻¹ * B) := by rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul]
          _ = A * 1 := by rw [h]
          _ = A := mul_one A
      exact Or.inl hBA.symm
    · have hBA : B = -A := by
        calc B = A * (A⁻¹ * B) := by rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul]
          _ = A * (-1) := by rw [h]
          _ = -A := mul_neg_one A
      exact Or.inr (calc A = -(-A) := (neg_neg A).symm
        _ = -B := by rw [← hBA])
  · rintro (rfl | rfl)
    · exact Or.inl (inv_mul_cancel₀ hA)
    · rw [inv_neg, neg_mul, inv_mul_cancel₀ hB]
      exact Or.inr rfl

/-- Sharp characteristic-`2` form of Theorem 4 (L373): when `CharP K 2` and
`A ≠ 0`, `B ≠ 0`, `ratio2 A B = ratio2 B A ↔ A = B`. -/
theorem ratio2_eq_swap_iff_of_charP_two {K : Type*} [DivisionRing K] [CharP K 2]
    {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    ratio2 A B = ratio2 B A ↔ A = B := by
  rw [ratio2_eq_swap_iff hA hB]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
      have hadd : B + B = 0 := by
        calc B + B = 2 * B := (two_mul B).symm
          _ = 0 := by rw [h2, zero_mul]
      exact neg_eq_iff_add_eq_zero.mpr hadd
  · intro h; exact Or.inl h

end RatioTwoLaws

section RatioTwoMapAndSubfield

/-- Theorem 5 (L411): for `B ≠ 0`, the ratio map `r_B : K → K`, `X ↦ ratio2 X B`, is bijective. -/
theorem ratio2Map_bijective {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    Function.Bijective (ratio2Map B) := by
  constructor
  · intro X Y hXY
    rw [ratio2Map_apply, ratio2Map_apply, ratio2_def, ratio2_def] at hXY
    exact mul_left_cancel₀ (inv_ne_zero hB) hXY
  · intro R
    refine ⟨B * R, ?_⟩
    rw [ratio2Map_apply, (ratio2_eq_iff hB).mpr rfl]

/-- Evaluations (L439): `r_B(B) = 1` (`B ≠ 0`), `r_B(0) = 0`, `r_B(1) = B⁻¹`. -/
theorem ratio2Map_self {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    ratio2Map B B = 1 := by
  rw [ratio2Map_apply]
  exact ratio2_self hB

/-- Evaluation `r_B(0) = 0` for `B ≠ 0` (correcting the printing slip `r_B(O) = I` at L439). -/
theorem ratio2Map_zero {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    ratio2Map B 0 = 0 := by
  rw [ratio2Map_apply]
  exact ratio2_zero_left hB

/-- Counterexample noting the L439 printing slip `r_B(O) = I` (for `B ≠ 0`). -/
theorem ratio2Map_zero_ne_one {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    ratio2Map B (0 : K) ≠ 1 := by
  rw [ratio2Map_zero hB]
  exact zero_ne_one

/-- Evaluation `r_B(1) = B⁻¹` for `B ≠ 0` (L439). -/
theorem ratio2Map_one {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    ratio2Map B 1 = B⁻¹ := by
  rw [ratio2Map_apply]
  exact ratio2_one_left hB

/-- Closure of `ratio2Set B` under `0` with witness `r_B(0) = 0` for `B ≠ 0`
(Theorem 6, step 3). -/
theorem ratio2Set_zero_mem {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    (0 : K) ∈ ratio2Set B :=
  mem_ratio2Set_iff.mpr ⟨0, ratio2_zero_left hB⟩

/-- Explicit addition law inside `ratio2Set B` for `B ≠ 0` (Theorem 6):
`r_B(X) + r_B(Y) = r_B(X + Y)`. -/
theorem ratio2Map_add {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) (X Y : K) :
    ratio2Map B X + ratio2Map B Y = ratio2Map B (X + Y) := by
  simp only [ratio2Map_apply]
  exact (ratio2_add_left X Y B hB).symm

/-- Explicit negation law inside `ratio2Set B` for `B ≠ 0` (Theorem 6, step 4):
`-(r_B(X)) = r_B(-X)`. -/
theorem ratio2Map_neg {K : Type*} [DivisionRing K] {B : K} (_hB : B ≠ 0) (X : K) :
    -(ratio2Map B X) = ratio2Map B (-X) := by
  rw [ratio2Map_apply, ratio2Map_apply, ratio2_def, ratio2_def, mul_neg]

/-- Theorem 6 (L448): for `B ≠ 0`, `R₂ = {r_B(X) | X ∈ K}` is an abelian additive subgroup of `K`
(`AddSubgroup K`, equipping `ratio2AddSubgroup hB` with an `AddCommGroup` instance). -/
def ratio2AddSubgroup {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) : AddSubgroup K where
  carrier := ratio2Set B
  zero_mem' := ratio2Set_zero_mem hB
  add_mem' := by
    intro a b ha hb
    change a ∈ ratio2Set B at ha
    change b ∈ ratio2Set B at hb
    rw [mem_ratio2Set_iff] at ha hb ⊢
    rcases ha with ⟨X, rfl⟩
    rcases hb with ⟨Y, rfl⟩
    exact ⟨X + Y, ratio2_add_left X Y B hB⟩
  neg_mem' := by
    intro a ha
    change a ∈ ratio2Set B at ha
    rw [mem_ratio2Set_iff] at ha ⊢
    rcases ha with ⟨X, rfl⟩
    exact ⟨-X, by simp [ratio2_def]⟩

/-- Membership in `ratio2AddSubgroup hB` agrees with `ratio2Set B`. -/
lemma mem_ratio2AddSubgroup_iff {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) {r : K} :
    r ∈ ratio2AddSubgroup hB ↔ r ∈ ratio2Set B :=
  Iff.rfl

/-- Disproof of Theorem 7 (L508): for `B ≠ 0`, because `0 = r_B(0) ∈ R₂` lacks a
multiplicative inverse, the whole set `R₂` cannot form a multiplicative group. -/
theorem ratio2Set_not_mulGroup {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    (0 : K) ∈ ratio2Set B ∧ ¬ ∃ Y : K, (0 : K) * Y = 1 :=
  ⟨ratio2Set_zero_mem hB, fun ⟨Y, hY⟩ ↦ by rw [zero_mul] at hY; exact zero_ne_one hY⟩

/-- Multiplicative identity `1 = r_B(B)` in `R₂ \ {0}` for `B ≠ 0`
(Theorem 7, step 2). -/
theorem ratio2Set_one_mem {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    (1 : K) ∈ ratio2Set B :=
  mem_ratio2Set_iff.mpr ⟨B, ratio2_self hB⟩

/-- Multiplicative closure inside `R₂` for `B ≠ 0`:
`r_B(X) * r_B(Y) = r_B(X * B⁻¹ * Y)`. -/
theorem ratio2Map_mul {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) (X Y : K) :
    ratio2Map B X * ratio2Map B Y = ratio2Map B (X * B⁻¹ * Y) := by
  simp only [ratio2Map_apply, ratio2_def]
  calc B⁻¹ * X * (B⁻¹ * Y)
      = (B⁻¹ * B) * (B⁻¹ * (X * B⁻¹ * Y)) := by simp [mul_assoc, inv_mul_cancel₀ hB]
    _ = B⁻¹ * (X * B⁻¹ * Y) := by rw [inv_mul_cancel₀ hB, one_mul]

/-- Sharp repair of Theorem 7 (L508, step 3) on `R₂ \ {0}`: for `B ≠ 0` and
`X ≠ 0`, `r_B(X)` belongs to `R₂ \ {0}` and its two-sided multiplicative inverse is
`r_X(B) = r_B(B * X⁻¹ * B) ∈ R₂ \ {0}`. -/
theorem ratio2Map_mul_swap_inv {K : Type*} [DivisionRing K] {B X : K} (hB : B ≠ 0) (hX : X ≠ 0) :
    ratio2Map B X ∈ ratio2Set B \ {0} ∧
      ratio2Map X B ∈ ratio2Set B \ {0} ∧
      ratio2Map B X * ratio2Map X B = 1 ∧
      ratio2Map X B * ratio2Map B X = 1 := by
  have h1 : ratio2Map B X ≠ 0 := by
    rw [ratio2Map_apply, ratio2_def]
    exact mul_ne_zero (inv_ne_zero hB) hX
  have h2 : ratio2Map X B ≠ 0 := by
    rw [ratio2Map_apply, ratio2_def]
    exact mul_ne_zero (inv_ne_zero hX) hB
  have hmem1 : ratio2Map B X ∈ ratio2Set B :=
    mem_ratio2Set_iff.mpr ⟨X, (ratio2Map_apply B X).symm⟩
  have hmem2 : ratio2Map X B ∈ ratio2Set B := by
    refine mem_ratio2Set_iff.mpr ⟨B * X⁻¹ * B, ?_⟩
    rw [ratio2_def, ratio2Map_apply, ratio2_def, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hB,
      one_mul]
  have hL : ratio2Map B X * ratio2Map X B = 1 := by
    rw [ratio2Map_apply, ratio2Map_apply, ratio2_def, ratio2_def, mul_assoc, ← mul_assoc X,
      mul_inv_cancel₀ hX, one_mul, inv_mul_cancel₀ hB]
  have hR : ratio2Map X B * ratio2Map B X = 1 := by
    rw [ratio2Map_apply, ratio2Map_apply, ratio2_def, ratio2_def, mul_assoc, ← mul_assoc B,
      mul_inv_cancel₀ hB, one_mul, inv_mul_cancel₀ hX]
  exact ⟨⟨hmem1, h1⟩, ⟨hmem2, h2⟩, hL, hR⟩

/-- Theorem 8 (L544, part 1): left distributivity on `R₂` (for `B ≠ 0`). -/
theorem ratio2Map_left_distrib {K : Type*} [DivisionRing K] {B : K} (_hB : B ≠ 0) (X Y Z : K) :
    ratio2Map B X * (ratio2Map B Y + ratio2Map B Z) =
      ratio2Map B X * ratio2Map B Y + ratio2Map B X * ratio2Map B Z :=
  mul_add _ _ _

/-- Theorem 8 (L544, part 2): right distributivity on `R₂` (for `B ≠ 0`). -/
theorem ratio2Map_right_distrib {K : Type*} [DivisionRing K] {B : K} (_hB : B ≠ 0) (X Y Z : K) :
    (ratio2Map B X + ratio2Map B Y) * ratio2Map B Z =
      ratio2Map B X * ratio2Map B Z + ratio2Map B Y * ratio2Map B Z :=
  add_mul _ _ _

/-- Theorem 9 (L561): for `B ≠ 0`, the ratio-image set `R₂ = {r_B(X) | X ∈ K}` is a
sub-skew-field (`Subfield K`) of `K`. -/
def ratio2Subfield {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) : Subfield K where
  toSubring :=
    { (ratio2AddSubgroup hB).toAddSubmonoid with
      neg_mem' := (ratio2AddSubgroup hB).neg_mem'
      one_mem' := ratio2Set_one_mem hB
      mul_mem' := by
        intro a b ha hb
        change a ∈ ratio2Set B at ha
        change b ∈ ratio2Set B at hb
        change a * b ∈ ratio2Set B
        rw [mem_ratio2Set_iff] at ha hb ⊢
        rcases ha with ⟨X, rfl⟩
        rcases hb with ⟨Y, rfl⟩
        refine ⟨X * B⁻¹ * Y, ?_⟩
        simpa [ratio2Map_apply] using (ratio2Map_mul hB X Y).symm }
  inv_mem' := by
    intro x hx
    change x ∈ ratio2Set B at hx
    change x⁻¹ ∈ ratio2Set B
    rw [mem_ratio2Set_iff] at hx
    rcases hx with ⟨X, rfl⟩
    by_cases hX : X = 0
    · subst hX; rw [ratio2_zero_left hB, inv_zero]; exact ratio2Set_zero_mem hB
    · rw [ratio2_inv hX hB, ← ratio2Map_apply X B]
      exact (ratio2Map_mul_swap_inv hB hX).2.1.1

/-- Membership in `ratio2Subfield hB` agrees with `ratio2Set B`. -/
@[simp] lemma mem_ratio2Subfield_iff {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) {r : K} :
    r ∈ ratio2Subfield hB ↔ r ∈ ratio2Set B :=
  Iff.rfl

/-- Because `r_B : K → K` is surjective for `B ≠ 0`, `ratio2Subfield hB` equals the full skew
field `⊤ : Subfield K`, and its nonzero elements form a multiplicative group `Units _`. -/
theorem ratio2Subfield_eq_top {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    ratio2Subfield hB = ⊤ := by
  ext r
  simp only [mem_ratio2Subfield_iff, mem_ratio2Set_iff, Subfield.mem_top, iff_true]
  simpa only [ratio2Map_apply] using (ratio2Map_bijective hB).2 r

/-- Division-ring structure on `ratio2Subfield hB` (Theorem L561). -/
@[expose, instance_reducible]
def ratio2SubfieldDivisionRing {K : Type*} [DivisionRing K] {B : K} (hB : B ≠ 0) :
    DivisionRing (ratio2Subfield hB) :=
  inferInstance

/-- In the commutative (Pappian) case `[Field K]`, `ratio2Subfield hB` inherits a commutative
`Field` structure. -/
@[expose, instance_reducible]
def ratio2SubfieldField {K : Type*} [Field K] {B : K} (hB : B ≠ 0) :
    Field (ratio2Subfield hB) :=
  inferInstance

end RatioTwoMapAndSubfield

end Papers.arxiv_2208_12745

end
