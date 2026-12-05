module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Cross Ratio
   Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field",
   arXiv:2209.14241 (v1), https://arxiv.org/abs/2209.14241, DOI:
   https://doi.org/10.5269/bspm.75627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.Centralizer
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Algebraic Properties of Skew Fields and Two- and Three-Point Ratios

This module formalizes the skew-field algebraic foundations and the theory of two-point and
three-point ratios over an arbitrary division ring `K` (and commutative field `K` where
applicable), all proved under standard Lean axioms.

## Main declarations

### Center, centralizers, and conjugacy classes
- `Papers.«arxiv-2209.14241».center_comm_of_mem`, `Papers.«arxiv-2209.14241».center_mul_comm`:
  commutativity of the center `Subfield.center K` (equipped with `Subfield.instFieldCenter K`).
- `Papers.«arxiv-2209.14241».mem_center_iff`, `Papers.«arxiv-2209.14241».inv_mem_center`:
  membership and subfield closure properties of `Subfield.center K`.
- `Papers.«arxiv-2209.14241».mem_centralizer_singleton_iff`: membership characterization for the
  centralizer subfield `Subfield.centralizer ({p} : Set K)`.
- `Papers.«arxiv-2209.14241».conjugacySet`: the conjugacy class `{q⁻¹ * p * q | q ≠ 0}` of `p`
  in `K`, together with `Papers.«arxiv-2209.14241».conjugacySet_eq_singleton_of_mem_center`.

### Two-point ratios
- `Papers.«arxiv-2209.14241».twoPointRatio`: the ratio `r(A : B) = B⁻¹ * A` of two elements in `K`.
- `Papers.«arxiv-2209.14241».existsUnique_twoPointRatio_eq`: for `B ≠ 0`, every `R : K` is uniquely
  realized as `twoPointRatio A B`.
- `Papers.«arxiv-2209.14241».inv_twoPointRatio`, `Papers.«arxiv-2209.14241».twoPointRatio_add`,
  `Papers.«arxiv-2209.14241».twoPointRatio_mul_left`,
  `Papers.«arxiv-2209.14241».twoPointRatio_mul_right`: algebraic identities for two-point ratios.
- `Papers.«arxiv-2209.14241».twoPointRatio_eq_swap_iff`: characterization
  `twoPointRatio A B = twoPointRatio B A ↔ A = B ∨ A = -B` for nonzero `A, B`.
- `Papers.«arxiv-2209.14241».twoPointRatioEquiv`, `Papers.«arxiv-2209.14241».twoPointRatioRange`,
  `Papers.«arxiv-2209.14241».twoPointRatioSubfield`: bijectivity of `X ↦ twoPointRatio X B` and
  identification of its image with the full subfield `⊤`.

### Three-point ratios
- `Papers.«arxiv-2209.14241».threePointRatio`: the ratio `r(A, B; C) = (B - C)⁻¹ * (A - C)`.
- `Papers.«arxiv-2209.14241».threePointRatio_neg`, `Papers.«arxiv-2209.14241».inv_threePointRatio`,
  `Papers.«arxiv-2209.14241».threePointRatio_inv`,
  `Papers.«arxiv-2209.14241».threePointRatio_inv_field`: negation, inversion, and reciprocal-point
  identities over division rings and commutative fields.
- `Papers.«arxiv-2209.14241».threePointRatioEquiv`,
  `Papers.«arxiv-2209.14241».existsUnique_threePointRatio_eq`,
  `Papers.«arxiv-2209.14241».threePointRatioRange`,
  `Papers.«arxiv-2209.14241».threePointRatioSubfield`: bijectivity of `X ↦ threePointRatio X B C`
  for `B ≠ C`, unique realization, and identification of its image with `⊤`.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Sections 1.3–1.4:
- Section 1.3 (`lines 222–261`): Proposition on `z[K]`, centralizer `z_K(p)`, conjugacy classes
  `[p_K]`.
- Section 1.4 (`lines 263–458`): Definition `ratio2points` (`r(A : B)`) and two-point ratio
  properties (`lines 286–334`), Definition `ratiodef` (`r(A, B; C)`) and three-point ratio
  properties (`reverse.ratio`, `inversratio`, `lines 426–458`).
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

/-! ### Center, centralizers, and conjugacy classes in a division ring -/

section SkewFieldAlgebra

variable {K : Type*} [DivisionRing K]

/-- Any two elements of the center `Subfield.center K` commute. -/
theorem center_comm_of_mem {a b : K} (ha : a ∈ Subfield.center K) (hb : b ∈ Subfield.center K) :
    a * b = b * a :=
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : Subfield.center K) ⟨b, hb⟩)

/-- Multiplication in the center `Subfield.center K` is commutative. -/
theorem center_mul_comm (a b : Subfield.center K) : a * b = b * a :=
  mul_comm a b

/-- An element `z : K` belongs to `Subfield.center K` if and only if it commutes with every element
of `K`. -/
theorem mem_center_iff {z : K} : z ∈ Subfield.center K ↔ ∀ a : K, a * z = z * a :=
  Subfield.mem_center_iff

/-- Zero belongs to `Subfield.center K`. -/
theorem zero_mem_center : (0 : K) ∈ Subfield.center K :=
  (Subfield.center K).zero_mem

/-- One belongs to `Subfield.center K`. -/
theorem one_mem_center : (1 : K) ∈ Subfield.center K :=
  (Subfield.center K).one_mem

/-- The center `Subfield.center K` is closed under subtraction. -/
theorem sub_mem_center {a b : K} (ha : a ∈ Subfield.center K) (hb : b ∈ Subfield.center K) :
    a - b ∈ Subfield.center K :=
  (Subfield.center K).sub_mem ha hb

/-- The center `Subfield.center K` is closed under multiplication. -/
theorem mul_mem_center {a b : K} (ha : a ∈ Subfield.center K) (hb : b ∈ Subfield.center K) :
    a * b ∈ Subfield.center K :=
  (Subfield.center K).mul_mem ha hb

/-- The center `Subfield.center K` is closed under multiplicative inversion. -/
theorem inv_mem_center {a : K} (ha : a ∈ Subfield.center K) : a⁻¹ ∈ Subfield.center K :=
  (Subfield.center K).inv_mem ha

/-- An element `k : K` belongs to the centralizer subfield `Subfield.centralizer ({p} : Set K)` if
and only if `p * k = k * p`. -/
theorem mem_centralizer_singleton_iff {p k : K} :
    k ∈ Subfield.centralizer ({p} : Set K) ↔ p * k = k * p := by
  rw [Subfield.mem_centralizer_iff]
  simp

/-- The center `Subfield.center K` is contained in the centralizer `Subfield.centralizer {p}` of
every element `p : K`. -/
private lemma center_le_centralizer_singleton (p : K) :
    Subfield.center K ≤ Subfield.centralizer ({p} : Set K) :=
  Subfield.center_le_centralizer {p}

/-- The conjugacy class of an element `p` in a division ring `K`, consisting of all conjugates
`q⁻¹ * p * q` for nonzero `q ∈ K`. -/
def conjugacySet (p : K) : Set K :=
  {x : K | ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q}

/-- Definitional unfolding of `conjugacySet`. -/
theorem conjugacySet_def (p : K) :
    conjugacySet p = {x : K | ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q} :=
  rfl

/-- Membership characterization for `conjugacySet`. -/
@[simp]
theorem mem_conjugacySet_iff {p x : K} :
    x ∈ conjugacySet p ↔ ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q :=
  Iff.rfl

/-- Every element `p : K` belongs to its own conjugacy class `conjugacySet p`. -/
theorem mem_conjugacySet_self (p : K) : p ∈ conjugacySet p :=
  ⟨1, one_ne_zero, by simp⟩

/-- Any conjugate `q⁻¹ * p * q` with `q ≠ 0` belongs to `conjugacySet p`. -/
theorem conj_mem_conjugacySet (p : K) {q : K} (hq : q ≠ 0) :
    q⁻¹ * p * q ∈ conjugacySet p :=
  ⟨q, hq, rfl⟩

/-- Conjugating a central element `p ∈ Subfield.center K` by any nonzero `q : K` leaves `p`
fixed. -/
theorem conj_eq_self_of_mem_center {p q : K} (hp : p ∈ Subfield.center K) (hq : q ≠ 0) :
    q⁻¹ * p * q = p := by
  have hcomm : q⁻¹ * p = p * q⁻¹ := (mem_center_iff.mp hp) q⁻¹
  rw [hcomm, mul_assoc, inv_mul_cancel₀ hq, mul_one]

/-- The conjugacy class of a central element `p ∈ Subfield.center K` is the singleton `{p}`. -/
theorem conjugacySet_eq_singleton_of_mem_center {p : K} (hp : p ∈ Subfield.center K) :
    conjugacySet p = {p} := by
  ext x
  simp only [mem_conjugacySet_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact conj_eq_self_of_mem_center hp hq
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp⟩

end SkewFieldAlgebra

/-! ### Ratio of two elements in a division ring -/

section TwoPointRatio

variable {K : Type*} [DivisionRing K]

/-- The ratio `r(A : B) = B⁻¹ * A` of two elements `A, B` in a division ring `K`. -/
def twoPointRatio (A B : K) : K :=
  B⁻¹ * A

/-- Definitional unfolding of `twoPointRatio`. -/
theorem twoPointRatio_def (A B : K) : twoPointRatio A B = B⁻¹ * A :=
  rfl

/-- The two-point ratio with zero numerator is zero. -/
@[simp]
theorem twoPointRatio_zero_left (B : K) : twoPointRatio 0 B = 0 := by
  simp [twoPointRatio]

/-- The two-point ratio with unit denominator is the numerator itself. -/
@[simp]
theorem twoPointRatio_one_right (A : K) : twoPointRatio A 1 = A := by
  simp [twoPointRatio]

/-- The two-point ratio of a nonzero element with itself equals `1`. -/
@[simp]
theorem twoPointRatio_self {B : K} (hB : B ≠ 0) : twoPointRatio B B = 1 :=
  inv_mul_cancel₀ hB

/-- For `B ≠ 0`, `twoPointRatio A B = 0` if and only if `A = 0`. -/
@[simp]
theorem twoPointRatio_eq_zero_iff {A B : K} (hB : B ≠ 0) :
    twoPointRatio A B = 0 ↔ A = 0 := by
  simp [twoPointRatio, inv_ne_zero hB]

/-- For `B ≠ 0`, `twoPointRatio A B = 1` if and only if `A = B`. -/
@[simp]
theorem twoPointRatio_eq_one_iff {A B : K} (hB : B ≠ 0) :
    twoPointRatio A B = 1 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact twoPointRatio_self hB⟩
  calc
    A = B * (B⁻¹ * A) := (mul_inv_cancel_left₀ hB A).symm
    _ = B * 1 := by rw [twoPointRatio_def] at h; rw [h]
    _ = B := mul_one B

/-- For any `R : K` and nonzero `B : K`, there exists a unique `A : K` such that
`twoPointRatio A B = R`. -/
theorem existsUnique_twoPointRatio_eq (R : K) {B : K} (hB : B ≠ 0) :
    ∃! A : K, twoPointRatio A B = R := by
  refine ⟨B * R, inv_mul_cancel_left₀ hB R, fun A hA ↦ ?_⟩
  dsimp only at hA
  calc
    A = B * (B⁻¹ * A) := (mul_inv_cancel_left₀ hB A).symm
    _ = B * R := by rw [twoPointRatio_def] at hA; rw [hA]

/-- Inverting a two-point ratio of nonzero elements swaps its arguments:
`(twoPointRatio A B)⁻¹ = twoPointRatio B A`. -/
theorem inv_twoPointRatio {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (twoPointRatio A B)⁻¹ = twoPointRatio B A := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    twoPointRatio A B * twoPointRatio B A = B⁻¹ * (A * A⁻¹) * B := by
      simp only [twoPointRatio_def, mul_assoc]
    _ = B⁻¹ * 1 * B := by rw [mul_inv_cancel₀ hA]
    _ = B⁻¹ * B := by rw [mul_one]
    _ = 1 := inv_mul_cancel₀ hB

/-- Two-point ratios are additive in the first argument. -/
theorem twoPointRatio_add (A B C : K) :
    twoPointRatio (A + B) C = twoPointRatio A C + twoPointRatio B C :=
  mul_add C⁻¹ A B

/-- Right multiplication in the first argument factors out on the right of a two-point ratio. -/
theorem twoPointRatio_mul_left (A B C : K) :
    twoPointRatio (A * B) C = twoPointRatio A C * B :=
  (mul_assoc C⁻¹ A B).symm

/-- Multiplication in the second argument scales a two-point ratio on the left by `C⁻¹`. -/
theorem twoPointRatio_mul_right (A B C : K) :
    twoPointRatio A (B * C) = C⁻¹ * twoPointRatio A B := by
  rw [twoPointRatio_def, mul_inv_rev, mul_assoc, twoPointRatio_def]

/-- Two nonzero elements `A, B : K` have equal symmetric two-point ratios
`twoPointRatio A B = twoPointRatio B A` if and only if `A = B` or `A = -B`. -/
theorem twoPointRatio_eq_swap_iff {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    twoPointRatio A B = twoPointRatio B A ↔ A = B ∨ A = -B := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hBA : B * (A⁻¹ * B) = A := by
      calc
        B * (A⁻¹ * B) = B * (B⁻¹ * A) := by
          simp only [twoPointRatio_def] at h
          rw [← h]
        _ = A := mul_inv_cancel_left₀ hB A
    have hprod : (A - B) * (A⁻¹ * B + 1) = 0 := by
      calc
        (A - B) * (A⁻¹ * B + 1)
            = A * (A⁻¹ * B) + A - B * (A⁻¹ * B) - B := by noncomm_ring
        _ = B + A - A - B := by rw [mul_inv_cancel_left₀ hA B, hBA]
        _ = 0 := by noncomm_ring
    rcases mul_eq_zero.mp hprod with hAB | hAB1
    · exact Or.inl (sub_eq_zero.mp hAB)
    · right
      have hinvB : A⁻¹ * B = -1 := eq_neg_of_add_eq_zero_left hAB1
      have hBnegA : B = -A := by
        calc
          B = A * (A⁻¹ * B) := (mul_inv_cancel_left₀ hA B).symm
          _ = A * (-1) := by rw [hinvB]
          _ = -A := mul_neg_one A
      exact neg_eq_iff_eq_neg.mp hBnegA.symm
  · rintro (rfl | rfl)
    · rfl
    · calc
        twoPointRatio (-B) B = -(B⁻¹ * B) := mul_neg B⁻¹ B
        _ = -1 := by rw [inv_mul_cancel₀ hB]
        _ = -(B⁻¹ * B) := by rw [inv_mul_cancel₀ hB]
        _ = twoPointRatio B (-B) := by rw [twoPointRatio_def, inv_neg, neg_mul]

/-- For `B ≠ 0`, the map `X ↦ twoPointRatio X B` is a bijection `K ≃ K` with inverse `R ↦ B * R`. -/
def twoPointRatioEquiv {B : K} (hB : B ≠ 0) : K ≃ K where
  toFun X := twoPointRatio X B
  invFun R := B * R
  left_inv X := mul_inv_cancel_left₀ hB X
  right_inv R := inv_mul_cancel_left₀ hB R

/-- Evaluation of `twoPointRatioEquiv`. -/
@[simp]
theorem twoPointRatioEquiv_apply {B : K} (hB : B ≠ 0) (X : K) :
    twoPointRatioEquiv hB X = twoPointRatio X B :=
  rfl

/-- Evaluation of the inverse of `twoPointRatioEquiv`. -/
@[simp]
theorem twoPointRatioEquiv_symm_apply {B : K} (hB : B ≠ 0) (R : K) :
    (twoPointRatioEquiv hB).symm R = B * R :=
  rfl

/-- The image set `{r(X : B) | X ∈ K}` of the two-point ratio map for a fixed `B : K`. -/
def twoPointRatioRange (B : K) : Set K :=
  Set.range fun X ↦ twoPointRatio X B

/-- Definitional unfolding of `twoPointRatioRange`. -/
theorem twoPointRatioRange_def (B : K) :
    twoPointRatioRange B = Set.range fun X ↦ twoPointRatio X B :=
  rfl

/-- Membership characterization for `twoPointRatioRange`. -/
@[simp]
theorem mem_twoPointRatioRange_iff {B R : K} :
    R ∈ twoPointRatioRange B ↔ ∃ X : K, twoPointRatio X B = R :=
  Iff.rfl

/-- For `B ≠ 0`, `twoPointRatioRange B` is all of `Set.univ`. -/
@[simp]
theorem twoPointRatioRange_eq_univ {B : K} (hB : B ≠ 0) :
    twoPointRatioRange B = Set.univ :=
  Set.eq_univ_of_forall fun R ↦ ⟨B * R, inv_mul_cancel_left₀ hB R⟩

/-- For `B ≠ 0`, the image `twoPointRatioRange B` forms a `Subfield K` (equal to `⊤`). -/
def twoPointRatioSubfield {B : K} (hB : B ≠ 0) : Subfield K where
  carrier := twoPointRatioRange B
  zero_mem' := ⟨0, twoPointRatio_zero_left B⟩
  one_mem' := ⟨B, twoPointRatio_self hB⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X + Y, twoPointRatio_add X Y B⟩
  neg_mem' := by
    rintro _ ⟨X, rfl⟩
    exact ⟨-X, by simp [twoPointRatio]⟩
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X * twoPointRatio Y B, twoPointRatio_mul_left X (twoPointRatio Y B) B⟩
  inv_mem' := by
    rintro _ ⟨X, rfl⟩
    exact ⟨B * (twoPointRatio X B)⁻¹, inv_mul_cancel_left₀ hB _⟩

/-- The underlying set of `twoPointRatioSubfield hB` is `twoPointRatioRange B`. -/
@[simp]
theorem coe_twoPointRatioSubfield {B : K} (hB : B ≠ 0) :
    ((twoPointRatioSubfield hB : Subfield K) : Set K) = twoPointRatioRange B :=
  rfl

/-- For `B ≠ 0`, `twoPointRatioSubfield hB` equals `⊤`. -/
@[simp]
theorem twoPointRatioSubfield_eq_top {B : K} (hB : B ≠ 0) :
    twoPointRatioSubfield hB = ⊤ :=
  SetLike.coe_injective (twoPointRatioRange_eq_univ hB)

end TwoPointRatio

/-! ### Ratio of three elements in a division ring -/

section ThreePointRatio

variable {K : Type*} [DivisionRing K]

/-- The ratio `r(A, B; C) = (B - C)⁻¹ * (A - C)` of three elements `A, B, C` in a division
ring `K`. -/
def threePointRatio (A B C : K) : K :=
  (B - C)⁻¹ * (A - C)

/-- Definitional unfolding of `threePointRatio`. -/
theorem threePointRatio_def (A B C : K) :
    threePointRatio A B C = (B - C)⁻¹ * (A - C) :=
  rfl

/-- Expressing a three-point ratio as a two-point ratio of shifted elements. -/
theorem threePointRatio_eq_twoPointRatio (A B C : K) :
    threePointRatio A B C = twoPointRatio (A - C) (B - C) :=
  rfl

/-- When the first and third elements coincide, `threePointRatio C B C = 0`. -/
@[simp]
theorem threePointRatio_self_first (B C : K) : threePointRatio C B C = 0 := by
  simp [threePointRatio]

/-- When the second and third elements coincide, `threePointRatio A C C = 0`. -/
@[simp]
theorem threePointRatio_self_second (A C : K) : threePointRatio A C C = 0 := by
  simp [threePointRatio]

/-- When the first two elements coincide and differ from `C`, `threePointRatio A A C = 1`. -/
@[simp]
theorem threePointRatio_eq_self {A C : K} (hAC : A ≠ C) : threePointRatio A A C = 1 :=
  inv_mul_cancel₀ (sub_ne_zero.mpr hAC)

/-- Setting the third point to `0` reduces `threePointRatio A B 0` to `twoPointRatio A B`. -/
@[simp]
theorem threePointRatio_zero_third (A B : K) :
    threePointRatio A B 0 = twoPointRatio A B := by
  simp [threePointRatio, twoPointRatio]

/-- For `B ≠ C`, `threePointRatio A B C = 0` if and only if `A = C`. -/
@[simp]
theorem threePointRatio_eq_zero_iff {A B C : K} (hBC : B ≠ C) :
    threePointRatio A B C = 0 ↔ A = C := by
  simp [threePointRatio, inv_ne_zero (sub_ne_zero.mpr hBC), sub_eq_zero]

/-- For `B ≠ C`, `threePointRatio A B C = 1` if and only if `A = B`. -/
@[simp]
theorem threePointRatio_eq_one_iff {A B C : K} (hBC : B ≠ C) :
    threePointRatio A B C = 1 ↔ A = B := by
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact threePointRatio_eq_self hBC⟩
  have hsub : A - C = B - C := by
    calc
      A - C = (B - C) * ((B - C)⁻¹ * (A - C)) := (mul_inv_cancel_left₀ hBC' (A - C)).symm
      _ = (B - C) * 1 := by rw [threePointRatio_def] at h; rw [h]
      _ = B - C := mul_one (B - C)
  exact sub_left_inj.mp hsub

/-- For distinct `A, B, C`, `threePointRatio A B C ≠ 0`. -/
theorem threePointRatio_ne_zero {A B C : K} (hAC : A ≠ C) (hBC : B ≠ C) :
    threePointRatio A B C ≠ 0 :=
  mt (threePointRatio_eq_zero_iff hBC).mp hAC

/-- For distinct `A, B, C`, `threePointRatio A B C ≠ 1`. -/
theorem threePointRatio_ne_one {A B C : K} (hAB : A ≠ B) (hBC : B ≠ C) :
    threePointRatio A B C ≠ 1 :=
  mt (threePointRatio_eq_one_iff hBC).mp hAB

/-- Negating all three elements preserves their three-point ratio:
`threePointRatio (-A) (-B) (-C) = threePointRatio A B C`. -/
theorem threePointRatio_neg (A B C : K) :
    threePointRatio (-A) (-B) (-C) = threePointRatio A B C := by
  have h1 : -B - -C = -(B - C) := by noncomm_ring
  have h2 : -A - -C = -(A - C) := by noncomm_ring
  rw [threePointRatio_def, h1, h2, inv_neg, neg_mul_neg, threePointRatio_def]

/-- Inverting a three-point ratio swaps its first two arguments:
`(threePointRatio A B C)⁻¹ = threePointRatio B A C`. -/
theorem inv_threePointRatio (A B C : K) :
    (threePointRatio A B C)⁻¹ = threePointRatio B A C := by
  rw [threePointRatio_def, mul_inv_rev, inv_inv, threePointRatio_def]

private lemma inv_sub_inv_eq {X C : K} (hX : X ≠ 0) (hC : C ≠ 0) :
    X⁻¹ - C⁻¹ = C⁻¹ * (C - X) * X⁻¹ := by
  calc
    X⁻¹ - C⁻¹ = 1 * X⁻¹ - C⁻¹ * 1 := by noncomm_ring
    _ = (C⁻¹ * C) * X⁻¹ - C⁻¹ * (X * X⁻¹) := by rw [inv_mul_cancel₀ hC, mul_inv_cancel₀ hX]
    _ = C⁻¹ * (C - X) * X⁻¹ := by noncomm_ring

private lemma inv_inv_sub_inv_eq {B C : K} (hB : B ≠ 0) (hC : C ≠ 0) (hBC : B ≠ C) :
    (B⁻¹ - C⁻¹)⁻¹ = B * (C - B)⁻¹ * C := by
  have hCB : C - B ≠ 0 := sub_ne_zero.mpr hBC.symm
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (B⁻¹ - C⁻¹) * (B * (C - B)⁻¹ * C)
        = (C⁻¹ * (C - B) * B⁻¹) * (B * (C - B)⁻¹ * C) := by rw [inv_sub_inv_eq hB hC]
    _ = C⁻¹ * (C - B) * (B⁻¹ * B) * (C - B)⁻¹ * C := by simp only [mul_assoc]
    _ = C⁻¹ * ((C - B) * (C - B)⁻¹) * C := by
      rw [inv_mul_cancel₀ hB, mul_one, mul_assoc C⁻¹ (C - B) (C - B)⁻¹]
    _ = C⁻¹ * 1 * C := by rw [mul_inv_cancel₀ hCB]
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hC]

/-- For nonzero elements `A, B, C` in a division ring `K` with `B ≠ C`, the three-point ratio
of their inverses satisfies `threePointRatio A⁻¹ B⁻¹ C⁻¹ = B * threePointRatio A B C * A⁻¹`. -/
theorem threePointRatio_inv {A B C : K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hBC : B ≠ C) :
    threePointRatio A⁻¹ B⁻¹ C⁻¹ = B * threePointRatio A B C * A⁻¹ := by
  have hneg : (C - B)⁻¹ * (C - A) = (B - C)⁻¹ * (A - C) := by
    rw [← neg_sub B C, ← neg_sub A C, inv_neg, neg_mul_neg]
  calc
    threePointRatio A⁻¹ B⁻¹ C⁻¹
        = (B⁻¹ - C⁻¹)⁻¹ * (A⁻¹ - C⁻¹) := rfl
    _ = (B * (C - B)⁻¹ * C) * (C⁻¹ * (C - A) * A⁻¹) := by
      rw [inv_inv_sub_inv_eq hB hC hBC, inv_sub_inv_eq hA hC]
    _ = B * (C - B)⁻¹ * (C * C⁻¹) * (C - A) * A⁻¹ := by simp only [mul_assoc]
    _ = B * ((C - B)⁻¹ * (C - A)) * A⁻¹ := by
      rw [mul_inv_cancel₀ hC, mul_one, mul_assoc B (C - B)⁻¹ (C - A)]
    _ = B * threePointRatio A B C * A⁻¹ := by rw [hneg, threePointRatio_def]

/-- For `B ≠ C`, the map `X ↦ threePointRatio X B C` is a bijection `K ≃ K` with inverse
`R ↦ (B - C) * R + C`. -/
def threePointRatioEquiv {B C : K} (hBC : B ≠ C) : K ≃ K where
  toFun X := threePointRatio X B C
  invFun R := (B - C) * R + C
  left_inv X := by
    simp only [threePointRatio_def]
    rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hBC) (X - C), sub_add_cancel]
  right_inv R := by
    simp only [threePointRatio_def]
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ (sub_ne_zero.mpr hBC) R]

/-- Evaluation of `threePointRatioEquiv`. -/
@[simp]
theorem threePointRatioEquiv_apply {B C : K} (hBC : B ≠ C) (X : K) :
    threePointRatioEquiv hBC X = threePointRatio X B C :=
  rfl

/-- Evaluation of the inverse of `threePointRatioEquiv`. -/
@[simp]
theorem threePointRatioEquiv_symm_apply {B C : K} (hBC : B ≠ C) (R : K) :
    (threePointRatioEquiv hBC).symm R = (B - C) * R + C :=
  rfl

/-- For any `R : K` and distinct `B, C : K`, there exists a unique `A : K` such that
`threePointRatio A B C = R`. -/
theorem existsUnique_threePointRatio_eq (R : K) {B C : K} (hBC : B ≠ C) :
    ∃! A : K, threePointRatio A B C = R :=
  (threePointRatioEquiv hBC).bijective.existsUnique R

/-- The image set `{r(X, B; C) | X ∈ K}` of the three-point ratio map for fixed `B, C : K`. -/
def threePointRatioRange (B C : K) : Set K :=
  Set.range fun X ↦ threePointRatio X B C

/-- Definitional unfolding of `threePointRatioRange`. -/
theorem threePointRatioRange_def (B C : K) :
    threePointRatioRange B C = Set.range fun X ↦ threePointRatio X B C :=
  rfl

/-- Membership characterization for `threePointRatioRange`. -/
@[simp]
theorem mem_threePointRatioRange_iff {B C R : K} :
    R ∈ threePointRatioRange B C ↔ ∃ X : K, threePointRatio X B C = R :=
  Iff.rfl

/-- For `B ≠ C`, `threePointRatioRange B C` is all of `Set.univ`. -/
@[simp]
theorem threePointRatioRange_eq_univ {B C : K} (hBC : B ≠ C) :
    threePointRatioRange B C = Set.univ :=
  Set.eq_univ_of_forall fun R ↦
    ⟨(B - C) * R + C, (threePointRatioEquiv hBC).apply_symm_apply R⟩

/-- For `B ≠ C`, the image `threePointRatioRange B C` forms a `Subfield K` (equal to `⊤`). -/
def threePointRatioSubfield {B C : K} (hBC : B ≠ C) : Subfield K where
  carrier := threePointRatioRange B C
  zero_mem' := ⟨C, threePointRatio_self_first B C⟩
  one_mem' := ⟨B, threePointRatio_eq_self hBC⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ⟨X + Y - C, ?_⟩
    have hsub : X + Y - C - C = (X - C) + (Y - C) := by noncomm_ring
    simp only [threePointRatio_def, hsub, mul_add]
  neg_mem' := by
    rintro _ ⟨X, rfl⟩
    refine ⟨C - (X - C), ?_⟩
    have hsub : C - (X - C) - C = -(X - C) := by noncomm_ring
    simp only [threePointRatio_def, hsub, mul_neg]
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ⟨(X - C) * threePointRatio Y B C + C, ?_⟩
    simp only [threePointRatio_def, add_sub_cancel_right, mul_assoc]
  inv_mem' := by
    rintro _ ⟨X, rfl⟩
    exact ⟨(B - C) * (threePointRatio X B C)⁻¹ + C,
      (threePointRatioEquiv hBC).apply_symm_apply _⟩

/-- The underlying set of `threePointRatioSubfield hBC` is `threePointRatioRange B C`. -/
@[simp]
theorem coe_threePointRatioSubfield {B C : K} (hBC : B ≠ C) :
    ((threePointRatioSubfield hBC : Subfield K) : Set K) = threePointRatioRange B C :=
  rfl

/-- For `B ≠ C`, `threePointRatioSubfield hBC` equals `⊤`. -/
@[simp]
theorem threePointRatioSubfield_eq_top {B C : K} (hBC : B ≠ C) :
    threePointRatioSubfield hBC = ⊤ :=
  SetLike.coe_injective (threePointRatioRange_eq_univ hBC)

end ThreePointRatio

section ThreePointRatioField

variable {K : Type*} [Field K]

/-- Over a commutative field `K`, for nonzero elements `A, B, C` with `B ≠ C`,
`threePointRatio A⁻¹ B⁻¹ C⁻¹ = threePointRatio A B C * threePointRatio B A 0`. -/
theorem threePointRatio_inv_field {A B C : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hBC : B ≠ C) :
    threePointRatio A⁻¹ B⁻¹ C⁻¹ = threePointRatio A B C * threePointRatio B A 0 := by
  rw [threePointRatio_inv hA hB hC hBC, threePointRatio_zero_third, twoPointRatio_def]
  ring

end ThreePointRatioField

end Papers.arxiv_2209_14241
