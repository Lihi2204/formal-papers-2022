module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Algebra.Field.CrossRatio

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Skew-Field Ratios and Cross-Ratios over Division Rings

This module formalizes Sections 1.3–1.5 of Zaka and Peters, *Invariant and Preserving Transforms
for Cross Ratio of 4-Points in a line on Desargues Affine Plane* (`arXiv:2211.16055v2`), working
over an arbitrary division ring `K` (skew field) and its one-point extension `OnePoint K`.

## Main declarations

* `Papers.«arxiv-2211.16055».center_isField`, `Papers.«arxiv-2211.16055».center_mul_comm`:
  the center `Subring.center K` of a division ring `K` is a commutative field.
* `Papers.«arxiv-2211.16055».centralizerSubfield`,
  `Papers.«arxiv-2211.16055».centralizerDivisionRing`: the centralizer `Subring.centralizer {p}`
  of `p : K` is a sub-division ring of `K`, witnessed to be non-commutative in general over
  `Quaternion ℝ`.
* `Papers.«arxiv-2211.16055».conjugacyClass`,
  `Papers.«arxiv-2211.16055».conjugacyClass_eq_singleton_of_mem_center`: conjugacy classes in `K`
  and their collapse to singletons on `Subring.center K`.
* `Papers.«arxiv-2211.16055».ratioTwo`: 2-point skew-field ratio `r(a : b) = b⁻¹ * a` and its
  inversion, additivity, scaling, symmetry (`r(a : b) = r(b : a) ↔ a = b ∨ a = -b`), and
  bijectivity identities.
* `Papers.«arxiv-2211.16055».ratioThree`: 3-point skew-field ratio
  `r(a, b; c) = (b - c)⁻¹ * (a - c)` and its negation, inversion, boundary, reciprocal, and
  bijectivity identities.
* `Papers.«arxiv-2211.16055».crossRatio`, `Papers.«arxiv-2211.16055».crossRatioOnePoint`:
  skew-field cross-ratio `((a - d)⁻¹ * (b - d)) * ((b - c)⁻¹ * (a - c))` on `K` and its
  extension to `OnePoint K` (including `∞`), comparison with `Field.crossRatio` over fields,
  anharmonic identities, reciprocal conjugation formula, and commutation criteria for
  `crossRatio a b c d = crossRatio b a d c`.
-/

public section

namespace Papers.arxiv_2211_16055

open scoped OnePoint

section SkewFieldAlgebra

variable {K : Type*} [DivisionRing K]

/-- The center `Subring.center K` of a division ring `K` is a field. -/
@[instance_reducible]
def center_isField : Field (Subring.center K) :=
  inferInstance

/-- Multiplication in `Subring.center K` is commutative. -/
theorem center_mul_comm (a b : Subring.center K) : a * b = b * a :=
  mul_comm a b

/-- The centralizer of a singleton `{p}` in a division ring `K` is closed under inversion. -/
theorem centralizer_inv_mem {p x : K} (hx : x ∈ Subring.centralizer ({p} : Set K)) :
    x⁻¹ ∈ Subring.centralizer ({p} : Set K) := by
  rw [Subring.mem_centralizer_iff] at hx ⊢
  intro g hg
  rcases Set.mem_singleton_iff.mp hg with rfl
  have hpx : g * x = x * g := hx g rfl
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · calc
      g * x⁻¹ = x⁻¹ * (x * g) * x⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (g * x) * x⁻¹ := by rw [hpx]
      _ = x⁻¹ * g := by
        rw [mul_assoc x⁻¹ (g * x) x⁻¹, mul_assoc g x x⁻¹, mul_inv_cancel₀ hx0, mul_one]

/-- The centralizer of `p : K` as a sub-division ring (`Subfield K`). -/
def centralizerSubfield (p : K) : Subfield K :=
  (Subring.centralizer ({p} : Set K)).toSubfield fun _ hx ↦ centralizer_inv_mem hx

/-- `Subring.centralizer {p}` carries a `DivisionRing` structure. -/
@[instance_reducible]
def centralizerDivisionRing (p : K) : DivisionRing (Subring.centralizer ({p} : Set K)) :=
  (centralizerSubfield p).toDivisionRing

/-- Non-commutativity witness for centralizers in a skew field: in `Quaternion ℝ`, the centralizer
of `1` contains non-commuting elements `j` and `k`. -/
theorem exists_centralizer_noncomm_quaternion :
    ∃ a b : Subring.centralizer ({(1 : Quaternion ℝ)} : Set (Quaternion ℝ)), a * b ≠ b * a := by
  let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  have hj : j ∈ Subring.centralizer ({(1 : Quaternion ℝ)} : Set (Quaternion ℝ)) := by
    rw [Subring.mem_centralizer_iff]
    intro g hg
    rcases Set.mem_singleton_iff.mp hg with rfl
    simp
  have hk : k ∈ Subring.centralizer ({(1 : Quaternion ℝ)} : Set (Quaternion ℝ)) := by
    rw [Subring.mem_centralizer_iff]
    intro g hg
    rcases Set.mem_singleton_iff.mp hg with rfl
    simp
  refine ⟨⟨j, hj⟩, ⟨k, hk⟩, ?_⟩
  intro hcomm
  have hjk : j * k = k * j := congrArg Subtype.val hcomm
  have himI : (j * k).imI = (k * j).imI := congrArg QuaternionAlgebra.imI hjk
  simp [j, k] at himI
  norm_num at himI

/-- The conjugacy class `[p_K] = {q⁻¹ * p * q | q ≠ 0}` of `p` in a division ring `K`. -/
@[expose] def conjugacyClass (p : K) : Set K :=
  {x | ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q}

/-- Explicit defining formula for `conjugacyClass`. -/
theorem conjugacyClass_def (p : K) :
    conjugacyClass p = {x | ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q} :=
  rfl

/-- Membership characterization for `conjugacyClass`. -/
@[simp, grind =]
theorem mem_conjugacyClass_iff {p x : K} :
    x ∈ conjugacyClass p ↔ ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q :=
  Iff.rfl

/-- Every element `p : K` belongs to its own conjugacy class. -/
theorem mem_conjugacyClass_self (p : K) : p ∈ conjugacyClass p :=
  ⟨1, one_ne_zero, by simp⟩

/-- If `p` lies in the center `Subring.center K`, its conjugacy class is `{p}`. -/
theorem conjugacyClass_eq_singleton_of_mem_center {p : K} (hp : p ∈ Subring.center K) :
    conjugacyClass p = {p} := by
  ext x
  simp only [mem_conjugacyClass_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqp : q * p = p * q := (Subring.mem_center_iff.mp hp) q
    calc
      q⁻¹ * p * q = q⁻¹ * (p * q) := by rw [mul_assoc]
      _ = q⁻¹ * (q * p) := by rw [hqp]
      _ = p := inv_mul_cancel_left₀ hq p
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp⟩

end SkewFieldAlgebra

section RatioTwo

variable {K : Type*} [DivisionRing K]

/-- Ratio of two points `a, b` in a division ring `K`, defined by `r(a : b) = b⁻¹ * a`. -/
@[expose] def ratioTwo (a b : K) : K :=
  b⁻¹ * a

/-- Explicit defining formula for `ratioTwo`. -/
theorem ratioTwo_def (a b : K) : ratioTwo a b = b⁻¹ * a :=
  rfl

/-- Simplification rule for `ratioTwo`. -/
@[simp, grind =]
theorem ratioTwo_apply (a b : K) : ratioTwo a b = b⁻¹ * a :=
  rfl

/-- Multiplicative inverse of a 2-point ratio: `(r(a : b))⁻¹ = r(b : a)`. -/
theorem inv_ratioTwo (a b : K) :
    (ratioTwo a b)⁻¹ = ratioTwo b a := by
  rw [ratioTwo_def, ratioTwo_def, mul_inv_rev, inv_inv]

/-- Left additivity of the 2-point ratio: `r(a + b : c) = r(a : c) + r(b : c)`. -/
theorem ratioTwo_add (a b c : K) :
    ratioTwo (a + b) c = ratioTwo a c + ratioTwo b c := by
  simp [mul_add]

/-- Right multiplication in the numerator of `ratioTwo`: `r(a * b : c) = r(a : c) * b`. -/
theorem ratioTwo_mul_right (a b c : K) :
    ratioTwo (a * b) c = ratioTwo a c * b := by
  simp [mul_assoc]

/-- Right multiplication in the denominator of `ratioTwo`:
`r(a : b * c) = c⁻¹ * r(a : b)`. -/
theorem ratioTwo_mul_left (a b c : K) :
    ratioTwo a (b * c) = c⁻¹ * ratioTwo a b := by
  rw [ratioTwo_def, ratioTwo_def, mul_inv_rev, mul_assoc]

/-- Symmetry criterion for `ratioTwo`: for `a ≠ 0` and `b ≠ 0`,
`r(a : b) = r(b : a) ↔ a = b ∨ a = -b`. -/
theorem ratioTwo_eq_swap_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratioTwo a b = ratioTwo b a ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    rw [ratioTwo_def, ratioTwo_def] at h
    have h1 : a = b * (a⁻¹ * b) := by
      rw [← h, mul_inv_cancel_left₀ hb]
    have h2 : a * b⁻¹ * a = b := by
      calc
        a * b⁻¹ * a = b * (a⁻¹ * b) * b⁻¹ * a := by nth_rw 1 [h1]
        _ = b * a⁻¹ * (b * b⁻¹) * a := by simp only [mul_assoc]
        _ = b := by rw [mul_inv_cancel₀ hb, mul_one, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    have h3 : (b⁻¹ * a) ^ 2 = 1 := by
      calc
        (b⁻¹ * a) ^ 2 = b⁻¹ * (a * b⁻¹ * a) := by
          rw [sq]
          simp only [mul_assoc]
        _ = b⁻¹ * b := by rw [h2]
        _ = 1 := inv_mul_cancel₀ hb
    have hsq : (b⁻¹ * a - 1) * (b⁻¹ * a + 1) = 0 := by
      calc
        (b⁻¹ * a - 1) * (b⁻¹ * a + 1) = (b⁻¹ * a) ^ 2 - 1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr h3
    rcases mul_eq_zero.mp hsq with hm | hp
    · left
      have hba : b⁻¹ * a = 1 := sub_eq_zero.mp hm
      calc
        a = b * (b⁻¹ * a) := (mul_inv_cancel_left₀ hb a).symm
        _ = b := by rw [hba, mul_one]
    · right
      have hba : b⁻¹ * a = -1 := eq_neg_of_add_eq_zero_left hp
      calc
        a = b * (b⁻¹ * a) := (mul_inv_cancel_left₀ hb a).symm
        _ = -b := by rw [hba, mul_neg_one]
  · rintro (rfl | rfl)
    · rfl
    · simp only [ratioTwo_def, inv_neg, neg_mul, mul_neg, inv_mul_cancel₀ hb]

/-- For `b ≠ 0`, the 2-point ratio map `x ↦ r(x : b)` is a bijection on `K`. -/
theorem ratioTwo_bijective {b : K} (hb : b ≠ 0) :
    Function.Bijective (fun x ↦ ratioTwo x b) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨b * y, ?_⟩⟩
  · simp only [ratioTwo_apply] at hxy
    exact mul_left_cancel₀ (inv_ne_zero hb) hxy
  · simp only [ratioTwo_apply, inv_mul_cancel_left₀ hb]

/-- The 2-point ratio image set `ℛ₂ = {r(x : b) | x : K}` for `b ≠ 0`, which coincides with
the whole division ring `K` and therefore forms a sub-skew-field (`Subfield K`) of `K`
(Section 1.3). -/
def ratioTwoRangeSubfield {b : K} (hb : b ≠ 0) : Subfield K where
  carrier := Set.range (fun x ↦ ratioTwo x b)
  mul_mem' _ _ := (ratioTwo_bijective hb).surjective _
  one_mem' := ⟨b, by simp [ratioTwo_apply, inv_mul_cancel₀ hb]⟩
  add_mem' _ _ := (ratioTwo_bijective hb).surjective _
  zero_mem' := ⟨0, by simp [ratioTwo_apply]⟩
  neg_mem' _ := (ratioTwo_bijective hb).surjective _
  inv_mem' := fun {_} _ ↦ (ratioTwo_bijective hb).surjective _

/-- For `b ≠ 0`, every element `y : K` lies in `ratioTwoRangeSubfield hb`. -/
theorem mem_ratioTwoRangeSubfield {b : K} (hb : b ≠ 0) (y : K) :
    y ∈ ratioTwoRangeSubfield hb :=
  (ratioTwo_bijective hb).surjective y

end RatioTwo

section RatioThree

variable {K : Type*} [DivisionRing K]

/-- Ratio of three points `a, b, c` in a division ring `K`, defined by
`r(a, b; c) = (b - c)⁻¹ * (a - c)`. -/
@[expose] def ratioThree (a b c : K) : K :=
  (b - c)⁻¹ * (a - c)

/-- Explicit defining formula for `ratioThree`. -/
theorem ratioThree_def (a b c : K) : ratioThree a b c = (b - c)⁻¹ * (a - c) :=
  rfl

/-- Simplification rule for `ratioThree`. -/
@[simp, grind =]
theorem ratioThree_apply (a b c : K) : ratioThree a b c = (b - c)⁻¹ * (a - c) :=
  rfl

/-- Negating all three points preserves `ratioThree`: `r(-a, -b; -c) = r(a, b; c)`. -/
theorem ratioThree_neg (a b c : K) :
    ratioThree (-a) (-b) (-c) = ratioThree a b c := by
  simp only [ratioThree_def, neg_sub_neg, ← neg_sub b c, ← neg_sub a c, inv_neg, neg_mul_neg]

/-- Swapping the first two arguments inverts `ratioThree`:
`(r(a, b; c))⁻¹ = r(b, a; c)`. -/
theorem inv_ratioThree (a b c : K) :
    (ratioThree a b c)⁻¹ = ratioThree b a c := by
  rw [ratioThree_def, ratioThree_def, mul_inv_rev, inv_inv]

/-- When `a ≠ c`, `r(a, a; c) = 1`. -/
theorem ratioThree_self_eq_one {a c : K} (hac : a ≠ c) :
    ratioThree a a c = 1 := by
  rw [ratioThree_def, inv_mul_cancel₀ (sub_ne_zero.mpr hac)]

/-- When the first and third points coincide, `r(c, b; c) = 0`. -/
theorem ratioThree_first_eq_third (b c : K) :
    ratioThree c b c = 0 := by
  rw [ratioThree_def, sub_self, mul_zero]

/-- Reciprocal transformation formula for `ratioThree` of nonzero points `a, b, c` in a division
ring (Section 1.4, Bullet 3): `r(a⁻¹, b⁻¹; c⁻¹) = b * r(a, b; c) * a⁻¹`. -/
theorem ratioThree_inv {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ratioThree a⁻¹ b⁻¹ c⁻¹ = b * ratioThree a b c * a⁻¹ := by
  have hbc_inv : b⁻¹ - c⁻¹ = -(c⁻¹ * (b - c) * b⁻¹) := by
    calc
      b⁻¹ - c⁻¹ = c⁻¹ * (c - b) * b⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hc, one_mul, mul_assoc, mul_inv_cancel₀ hb, mul_one]
      _ = -(c⁻¹ * (b - c) * b⁻¹) := by rw [← neg_sub b c, mul_neg, neg_mul]
  have hac_inv : a⁻¹ - c⁻¹ = -(c⁻¹ * (a - c) * a⁻¹) := by
    calc
      a⁻¹ - c⁻¹ = c⁻¹ * (c - a) * a⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hc, one_mul, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      _ = -(c⁻¹ * (a - c) * a⁻¹) := by rw [← neg_sub a c, mul_neg, neg_mul]
  have hinv_b : (b⁻¹ - c⁻¹)⁻¹ = -(b * (b - c)⁻¹ * c) := by
    rw [hbc_inv, inv_neg, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]
  rw [ratioThree_def, hinv_b, hac_inv, neg_mul_neg, ratioThree_def]
  simp only [mul_assoc]
  rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc, one_mul]

/-- Over a commutative field `K`, `r(a⁻¹, b⁻¹; c⁻¹) = r(a, b; c) * r(b, a; 0)` for nonzero
`a, b, c`. -/
theorem ratioThree_inv_field {F : Type*} [Field F] {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ratioThree a⁻¹ b⁻¹ c⁻¹ = ratioThree a b c * ratioThree b a 0 := by
  rw [ratioThree_inv ha hb hc, ratioThree_def, ratioThree_def, sub_zero, sub_zero]
  ring

/-- For `b ≠ c`, the 3-point ratio map `x ↦ r(x, b; c)` is a bijection on `K`. -/
theorem ratioThree_bijective {b c : K} (hbc : b ≠ c) :
    Function.Bijective (fun x ↦ ratioThree x b c) := by
  have hne : b - c ≠ 0 := sub_ne_zero.mpr hbc
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(b - c) * y + c, ?_⟩⟩
  · simp only [ratioThree_apply] at hxy
    exact sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero hne) hxy)
  · simp only [ratioThree_apply, add_sub_cancel_right, inv_mul_cancel_left₀ hne]

/-- The 3-point ratio image set `ℛ₃ = {r(x, b; c) | x : K}` for distinct `b ≠ c`, which
coincides with the whole division ring `K` and therefore forms a sub-skew-field (`Subfield K`)
of `K` (Section 1.4). -/
def ratioThreeRangeSubfield {b c : K} (hbc : b ≠ c) : Subfield K where
  carrier := Set.range (fun x ↦ ratioThree x b c)
  mul_mem' _ _ := (ratioThree_bijective hbc).surjective _
  one_mem' := ⟨b, ratioThree_self_eq_one hbc⟩
  add_mem' _ _ := (ratioThree_bijective hbc).surjective _
  zero_mem' := ⟨c, ratioThree_first_eq_third b c⟩
  neg_mem' _ := (ratioThree_bijective hbc).surjective _
  inv_mem' := fun {_} _ ↦ (ratioThree_bijective hbc).surjective _

/-- For `b ≠ c`, every element `y : K` lies in `ratioThreeRangeSubfield hbc`. -/
theorem mem_ratioThreeRangeSubfield {b c : K} (hbc : b ≠ c) (y : K) :
    y ∈ ratioThreeRangeSubfield hbc :=
  (ratioThree_bijective hbc).surjective y

end RatioThree

section CrossRatio

variable {K : Type*} [DivisionRing K]

/-- Cross-ratio of four elements `a, b, c, d` in a division ring `K`, defined by
`c_r(a, b; c, d) = ((a - d)⁻¹ * (b - d)) * ((b - c)⁻¹ * (a - c))`. -/
@[expose] def crossRatio (a b c d : K) : K :=
  ((a - d)⁻¹ * (b - d)) * ((b - c)⁻¹ * (a - c))

/-- Explicit defining formula for `crossRatio`. -/
theorem crossRatio_def (a b c d : K) :
    crossRatio a b c d = ((a - d)⁻¹ * (b - d)) * ((b - c)⁻¹ * (a - c)) :=
  rfl

/-- Simplification rule for `crossRatio`. -/
@[simp, grind =]
theorem crossRatio_apply (a b c d : K) :
    crossRatio a b c d = ((a - d)⁻¹ * (b - d)) * ((b - c)⁻¹ * (a - c)) :=
  rfl

/-- Product decomposition of `crossRatio` in terms of `ratioThree`:
`c_r(a, b; c, d) = r(b, a; d) * r(a, b; c)`. -/
theorem crossRatio_eq_ratioThree_mul_ratioThree (a b c d : K) :
    crossRatio a b c d = ratioThree b a d * ratioThree a b c :=
  rfl

/-- Over a commutative field `K`, `crossRatio a b c d` coincides with `Field.crossRatio b c a d`. -/
theorem crossRatio_eq_field_crossRatio {F : Type*} [Field F] (a b c d : F) :
    crossRatio a b c d = Field.crossRatio b c a d := by
  rw [crossRatio_def, Field.crossRatio_def, div_eq_mul_inv, mul_inv]
  have h1 : d - b = -(b - d) := (neg_sub b d).symm
  have h2 : c - a = -(a - c) := (neg_sub a c).symm
  have h3 : d - a = -(a - d) := (neg_sub a d).symm
  have h4 : c - b = -(b - c) := (neg_sub b c).symm
  rw [h1, h2, h3, h4, inv_neg, inv_neg]
  ring

/-- Over a commutative field `K`, `crossRatio a b c d` also equals `Field.crossRatio a d b c`. -/
theorem crossRatio_eq_field_crossRatio_swap_pairs {F : Type*} [Field F] (a b c d : F) :
    crossRatio a b c d = Field.crossRatio a d b c := by
  rw [crossRatio_eq_field_crossRatio, Field.crossRatio_swap_pairs]

/-- Extension of `crossRatio` to the one-point extension `OnePoint K`, implementing the four
single-`∞` formulas and setting `crossRatioOnePoint a b c d = ∞` when `a = d`. -/
@[expose] noncomputable def crossRatioOnePoint (a b c d : OnePoint K) : OnePoint K := by
  classical
  exact match a, b, c, d with
  | OnePoint.infty, OnePoint.some b, OnePoint.some c, OnePoint.some d =>
      OnePoint.some ((b - d) * (b - c)⁻¹)
  | OnePoint.some a, OnePoint.infty, OnePoint.some c, OnePoint.some d =>
      OnePoint.some ((a - d)⁻¹ * (a - c))
  | OnePoint.some a, OnePoint.some b, OnePoint.infty, OnePoint.some d =>
      OnePoint.some ((a - d)⁻¹ * (b - d))
  | OnePoint.some a, OnePoint.some b, OnePoint.some c, OnePoint.infty =>
      OnePoint.some ((b - c)⁻¹ * (a - c))
  | OnePoint.some a, OnePoint.some b, OnePoint.some c, OnePoint.some d =>
      if a = d then OnePoint.infty else OnePoint.some (crossRatio a b c d)
  | _, _, _, _ => OnePoint.infty

/-- Evaluation of `crossRatioOnePoint` at four finite points with `a ≠ d`. -/
theorem crossRatioOnePoint_coe_of_ne {a b c d : K} (had : a ≠ d) :
    crossRatioOnePoint (a : OnePoint K) (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) =
      OnePoint.some (crossRatio a b c d) := by
  simp [crossRatioOnePoint, had]

/-- Evaluation of `crossRatioOnePoint` at four finite points with `a = d`. -/
@[simp, grind =]
theorem crossRatioOnePoint_coe_self (d b c : K) :
    crossRatioOnePoint (d : OnePoint K) (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) = ∞ := by
  simp [crossRatioOnePoint]

/-- Single-`∞` formula in the first slot:
`c_r(∞, b; c, d) = (b - d) * (b - c)⁻¹`. -/
@[simp, grind =]
theorem crossRatioOnePoint_infty_first (b c d : K) :
    crossRatioOnePoint ∞ (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) =
      OnePoint.some ((b - d) * (b - c)⁻¹) :=
  rfl

/-- Reduction of `c_r(∞, b; c, d)` to `(r(c, d; b))⁻¹` when `d - b` and `c - b` commute. -/
theorem crossRatioOnePoint_infty_first_eq_inv_ratioThree_of_commute {b c d : K}
    (hcomm : Commute (d - b) (c - b)) :
    crossRatioOnePoint ∞ (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) =
      OnePoint.some (ratioThree c d b)⁻¹ := by
  rw [crossRatioOnePoint_infty_first, inv_ratioThree, ratioThree_def]
  have h1 : b - d = -(d - b) := (neg_sub d b).symm
  have h2 : b - c = -(c - b) := (neg_sub c b).symm
  rw [h1, h2, inv_neg, neg_mul_neg, hcomm.inv_right₀.eq]

/-- Over a commutative field `F`, `c_r(∞, b; c, d) = (r(c, d; b))⁻¹`. -/
theorem crossRatioOnePoint_infty_first_eq_inv_ratioThree {F : Type*} [Field F] (b c d : F) :
    crossRatioOnePoint ∞ (b : OnePoint F) (c : OnePoint F) (d : OnePoint F) =
      OnePoint.some (ratioThree c d b)⁻¹ :=
  crossRatioOnePoint_infty_first_eq_inv_ratioThree_of_commute (Commute.all _ _)

/-- Single-`∞` formula in the second slot:
`c_r(a, ∞; c, d) = (a - d)⁻¹ * (a - c)`. -/
@[simp, grind =]
theorem crossRatioOnePoint_infty_second (a c d : K) :
    crossRatioOnePoint (a : OnePoint K) ∞ (c : OnePoint K) (d : OnePoint K) =
      OnePoint.some ((a - d)⁻¹ * (a - c)) :=
  rfl

/-- Reduction of `c_r(a, ∞; c, d)` to `r(c, d; a)`. -/
theorem crossRatioOnePoint_infty_second_eq_ratioThree (a c d : K) :
    crossRatioOnePoint (a : OnePoint K) ∞ (c : OnePoint K) (d : OnePoint K) =
      OnePoint.some (ratioThree c d a) := by
  rw [crossRatioOnePoint_infty_second, ratioThree_def]
  have h1 : a - d = -(d - a) := (neg_sub d a).symm
  have h2 : a - c = -(c - a) := (neg_sub c a).symm
  rw [h1, h2, inv_neg, neg_mul_neg]

/-- Single-`∞` formula in the third slot:
`c_r(a, b; ∞, d) = (a - d)⁻¹ * (b - d)`. -/
@[simp, grind =]
theorem crossRatioOnePoint_infty_third (a b d : K) :
    crossRatioOnePoint (a : OnePoint K) (b : OnePoint K) ∞ (d : OnePoint K) =
      OnePoint.some ((a - d)⁻¹ * (b - d)) :=
  rfl

/-- Reduction of `c_r(a, b; ∞, d)` to `r(b, a; d)`. -/
theorem crossRatioOnePoint_infty_third_eq_ratioThree (a b d : K) :
    crossRatioOnePoint (a : OnePoint K) (b : OnePoint K) ∞ (d : OnePoint K) =
      OnePoint.some (ratioThree b a d) :=
  rfl

/-- Single-`∞` formula in the fourth slot:
`c_r(a, b; c, ∞) = (b - c)⁻¹ * (a - c)`. -/
@[simp, grind =]
theorem crossRatioOnePoint_infty_fourth (a b c : K) :
    crossRatioOnePoint (a : OnePoint K) (b : OnePoint K) (c : OnePoint K) ∞ =
      OnePoint.some ((b - c)⁻¹ * (a - c)) :=
  rfl

/-- Reduction of `c_r(a, b; c, ∞)` to `r(a, b; c)`. -/
theorem crossRatioOnePoint_infty_fourth_eq_ratioThree (a b c : K) :
    crossRatioOnePoint (a : OnePoint K) (b : OnePoint K) (c : OnePoint K) ∞ =
      OnePoint.some (ratioThree a b c) :=
  rfl

/-- Normalization `c_r(x, 1; 0, ∞) = x` on `OnePoint K`. -/
theorem crossRatioOnePoint_coe_one_zero_infty (x : K) :
    crossRatioOnePoint (x : OnePoint K) ((1 : K) : OnePoint K) ((0 : K) : OnePoint K) ∞ =
      (x : OnePoint K) := by
  simp [crossRatioOnePoint]

/-- Negating all four points preserves `crossRatio`:
`c_r(-a, -b; -c, -d) = c_r(a, b; c, d)`. -/
theorem crossRatio_neg (a b c d : K) :
    crossRatio (-a) (-b) (-c) (-d) = crossRatio a b c d := by
  rw [crossRatio_eq_ratioThree_mul_ratioThree, crossRatio_eq_ratioThree_mul_ratioThree,
    ratioThree_neg, ratioThree_neg]

/-- Swapping the last two points inverts `crossRatio`:
`(c_r(a, b; c, d))⁻¹ = c_r(a, b; d, c)`. -/
theorem inv_crossRatio (a b c d : K) :
    (crossRatio a b c d)⁻¹ = crossRatio a b d c := by
  rw [crossRatio_eq_ratioThree_mul_ratioThree, crossRatio_eq_ratioThree_mul_ratioThree,
    mul_inv_rev, inv_ratioThree, inv_ratioThree]

/-- First anharmonic identity: `1 - c_r(a, b; c, d) = c_r(a, c; b, d)` when `a ≠ d` and `b ≠ c`. -/
theorem one_sub_crossRatio {a b c d : K} (had : a ≠ d) (hbc : b ≠ c) :
    1 - crossRatio a b c d = crossRatio a c b d := by
  have had0 : a - d ≠ 0 := sub_ne_zero.mpr had
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hinner :
      (a - d) - (b - d) * ((b - c)⁻¹ * (a - c)) = (c - d) * ((c - b)⁻¹ * (a - b)) := by
    have ha_split : a - d = (a - c) + (c - d) := (sub_add_sub_cancel a c d).symm
    have hb_split : b - d = (b - c) + (c - d) := (sub_add_sub_cancel b c d).symm
    calc
      (a - d) - (b - d) * ((b - c)⁻¹ * (a - c))
        = ((a - c) + (c - d)) - ((b - c) + (c - d)) * ((b - c)⁻¹ * (a - c)) := by
          rw [ha_split, hb_split]
      _ = ((a - c) + (c - d)) - ((a - c) + (c - d) * ((b - c)⁻¹ * (a - c))) := by
          rw [add_mul, ← mul_assoc (b - c) (b - c)⁻¹ (a - c), mul_inv_cancel₀ hbc0, one_mul]
      _ = (c - d) - (c - d) * ((b - c)⁻¹ * (a - c)) := by noncomm_ring
      _ = (c - d) * ((b - c)⁻¹ * (b - c) - (b - c)⁻¹ * (a - c)) := by
          rw [inv_mul_cancel₀ hbc0]
          noncomm_ring
      _ = (c - d) * ((b - c)⁻¹ * (b - a)) := by
          rw [← mul_sub, sub_sub_sub_cancel_right]
      _ = (c - d) * ((c - b)⁻¹ * (a - b)) := by
          have h1 : b - c = -(c - b) := (neg_sub c b).symm
          have h2 : b - a = -(a - b) := (neg_sub a b).symm
          rw [h1, h2, inv_neg, neg_mul_neg]
  calc
    1 - crossRatio a b c d
      = (a - d)⁻¹ * (a - d) - (a - d)⁻¹ * ((b - d) * ((b - c)⁻¹ * (a - c))) := by
        rw [inv_mul_cancel₀ had0, crossRatio_def, mul_assoc]
    _ = (a - d)⁻¹ * ((a - d) - (b - d) * ((b - c)⁻¹ * (a - c))) := by rw [← mul_sub]
    _ = crossRatio a c b d := by rw [hinner, crossRatio_def, mul_assoc]

/-- Second anharmonic identity: `c_r(a, d; b, c) = 1 - (c_r(a, b; c, d))⁻¹` when `a ≠ c` and
`b ≠ d`. -/
theorem crossRatio_one_sub_inv {a b c d : K} (hac : a ≠ c) (hbd : b ≠ d) :
    crossRatio a d b c = 1 - (crossRatio a b c d)⁻¹ := by
  rw [inv_crossRatio, one_sub_crossRatio hac hbd]

/-- Third anharmonic identity: `c_r(a, c; d, b) = (1 - c_r(a, b; c, d))⁻¹` when `a ≠ d` and
`b ≠ c`. -/
theorem crossRatio_inv_one_sub {a b c d : K} (had : a ≠ d) (hbc : b ≠ c) :
    crossRatio a c d b = (1 - crossRatio a b c d)⁻¹ := by
  rw [one_sub_crossRatio had hbc, inv_crossRatio]

/-- Fourth anharmonic identity:
`c_r(a, d; c, b) = (c_r(a, b; c, d) - 1)⁻¹ * c_r(a, b; c, d)` for pairwise distinct
`a, b, c, d`. -/
theorem crossRatio_fourth_identity {a b c d : K}
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hac : a ≠ c) (hcd : c ≠ d) (hab : a ≠ b) :
    crossRatio a d c b = (crossRatio a b c d - 1)⁻¹ * crossRatio a b c d := by
  set r := crossRatio a b c d
  have hr_ne_zero : r ≠ 0 := by
    simp only [r, crossRatio_def]
    exact mul_ne_zero
      (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbd))
      (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hac))
  have hr_sub_one_ne : r - 1 ≠ 0 := by
    intro h0
    have hr1 : r = 1 := sub_eq_zero.mp h0
    have hzero : crossRatio a c b d = 0 := by
      have h1 : 1 - r = crossRatio a c b d := one_sub_crossRatio had hbc
      rw [← h1, hr1, sub_self]
    have hprod : crossRatio a c b d ≠ 0 := by
      simp only [crossRatio_def]
      exact mul_ne_zero
        (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hcd))
        (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hbc.symm)) (sub_ne_zero.mpr hab))
    exact hprod hzero
  have h1_sub_inv : 1 - r⁻¹ = (r - 1) * r⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hr_ne_zero, one_mul]
  have hcomm : Commute (r - 1) r := by
    unfold Commute SemiconjBy
    noncomm_ring
  have hcomm_inv : Commute r⁻¹ (r - 1)⁻¹ := hcomm.symm.inv_left₀.inv_right₀
  have hmul_one : (1 - r⁻¹) * ((r - 1)⁻¹ * r) = 1 := by
    calc
      (1 - r⁻¹) * ((r - 1)⁻¹ * r) = ((r - 1) * r⁻¹) * ((r - 1)⁻¹ * r) := by rw [h1_sub_inv]
      _ = (r - 1) * (r⁻¹ * (r - 1)⁻¹) * r := by simp only [mul_assoc]
      _ = (r - 1) * ((r - 1)⁻¹ * r⁻¹) * r := by rw [hcomm_inv.eq]
      _ = ((r - 1) * (r - 1)⁻¹) * (r⁻¹ * r) := by simp only [mul_assoc]
      _ = 1 := by rw [mul_inv_cancel₀ hr_sub_one_ne, inv_mul_cancel₀ hr_ne_zero, mul_one]
  have h1_sub_inv_ne : 1 - r⁻¹ ≠ 0 := by
    rw [h1_sub_inv]
    exact mul_ne_zero hr_sub_one_ne (inv_ne_zero hr_ne_zero)
  calc
    crossRatio a d c b = (crossRatio a d b c)⁻¹ := (inv_crossRatio a d b c).symm
    _ = (1 - r⁻¹)⁻¹ := by rw [crossRatio_one_sub_inv hac hbd]
    _ = (1 - r⁻¹)⁻¹ * ((1 - r⁻¹) * ((r - 1)⁻¹ * r)) := by rw [hmul_one, mul_one]
    _ = (r - 1)⁻¹ * r := inv_mul_cancel_left₀ h1_sub_inv_ne _

/-- Reciprocal transformation of `crossRatio` in a division ring:
`c_r(a⁻¹, b⁻¹; c⁻¹, d⁻¹) = a * c_r(a, b; c, d) * a⁻¹` for nonzero `a, b, c, d`. -/
theorem crossRatio_inv {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio a⁻¹ b⁻¹ c⁻¹ d⁻¹ = a * crossRatio a b c d * a⁻¹ := by
  have had_inv : a⁻¹ - d⁻¹ = -(d⁻¹ * (a - d) * a⁻¹) := by
    calc
      a⁻¹ - d⁻¹ = d⁻¹ * (d - a) * a⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hd, one_mul, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      _ = -(d⁻¹ * (a - d) * a⁻¹) := by rw [← neg_sub a d, mul_neg, neg_mul]
  have hbd_inv : b⁻¹ - d⁻¹ = -(d⁻¹ * (b - d) * b⁻¹) := by
    calc
      b⁻¹ - d⁻¹ = d⁻¹ * (d - b) * b⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hd, one_mul, mul_assoc, mul_inv_cancel₀ hb, mul_one]
      _ = -(d⁻¹ * (b - d) * b⁻¹) := by rw [← neg_sub b d, mul_neg, neg_mul]
  have hbc_inv : b⁻¹ - c⁻¹ = -(c⁻¹ * (b - c) * b⁻¹) := by
    calc
      b⁻¹ - c⁻¹ = c⁻¹ * (c - b) * b⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hc, one_mul, mul_assoc, mul_inv_cancel₀ hb, mul_one]
      _ = -(c⁻¹ * (b - c) * b⁻¹) := by rw [← neg_sub b c, mul_neg, neg_mul]
  have hac_inv : a⁻¹ - c⁻¹ = -(c⁻¹ * (a - c) * a⁻¹) := by
    calc
      a⁻¹ - c⁻¹ = c⁻¹ * (c - a) * a⁻¹ := by
        rw [mul_sub, sub_mul, inv_mul_cancel₀ hc, one_mul, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      _ = -(c⁻¹ * (a - c) * a⁻¹) := by rw [← neg_sub a c, mul_neg, neg_mul]
  have h1 : (a⁻¹ - d⁻¹)⁻¹ * (b⁻¹ - d⁻¹) = a * ((a - d)⁻¹ * (b - d)) * b⁻¹ := by
    rw [had_inv, hbd_inv, inv_neg, neg_mul_neg, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
    simp only [mul_assoc]
    rw [← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]
  have h2 : (b⁻¹ - c⁻¹)⁻¹ * (a⁻¹ - c⁻¹) = b * ((b - c)⁻¹ * (a - c)) * a⁻¹ := by
    rw [hbc_inv, hac_inv, inv_neg, neg_mul_neg, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
    simp only [mul_assoc]
    rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc, one_mul]
  rw [crossRatio_def, h1, h2, crossRatio_def]
  simp only [mul_assoc]
  rw [← mul_assoc b⁻¹ b, inv_mul_cancel₀ hb, one_mul]

/-- When `a ∈ Subring.center K` is nonzero (and `b, c, d ≠ 0`),
`c_r(a⁻¹, b⁻¹; c⁻¹, d⁻¹) = c_r(a, b; c, d)`. -/
theorem crossRatio_inv_of_mem_center {a b c d : K}
    (hcenter : a ∈ Subring.center K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio a⁻¹ b⁻¹ c⁻¹ d⁻¹ = crossRatio a b c d := by
  rw [crossRatio_inv ha hb hc hd]
  have hcomm : a * crossRatio a b c d = crossRatio a b c d * a :=
    ((Subring.mem_center_iff.mp hcenter) (crossRatio a b c d)).symm
  rw [hcomm, mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- Necessary and sufficient commutation criterion for swapping both pairs in `crossRatio`:
`c_r(a, b; c, d) = c_r(b, a; d, c) ↔ Commute (r(b, a; d)) (r(a, b; c))`. -/
theorem crossRatio_swap_pairs_eq_iff (a b c d : K) :
    crossRatio a b c d = crossRatio b a d c ↔
      Commute (ratioThree b a d) (ratioThree a b c) := by
  rw [crossRatio_eq_ratioThree_mul_ratioThree a b c d,
    crossRatio_eq_ratioThree_mul_ratioThree b a d c]
  rfl

/-- Sufficient condition (a) for `c_r(a, b; c, d) = c_r(b, a; d, c)`: `a, b, d` belong to
`Subring.center K`. -/
theorem crossRatio_swap_pairs_of_mem_center {a b c d : K}
    (ha : a ∈ Subring.center K) (hb : b ∈ Subring.center K) (hd : d ∈ Subring.center K) :
    crossRatio a b c d = crossRatio b a d c := by
  have hbd_sub : b - d ∈ Subring.center K := sub_mem hb hd
  have had_sub : a - d ∈ Subring.center K := sub_mem ha hd
  have hrat : ratioThree b a d ∈ Subring.center K :=
    mul_mem (Set.inv_mem_center (show a - d ∈ Set.center K from had_sub)) hbd_sub
  exact (crossRatio_swap_pairs_eq_iff a b c d).mpr
    ((Subring.mem_center_iff.mp hrat) (ratioThree a b c)).symm

/-- Sufficient condition (b) for `c_r(a, b; c, d) = c_r(b, a; d, c)`:
`r(a, b; c) ∈ Subring.center K`. -/
theorem crossRatio_swap_pairs_of_ratioThree_right_mem_center {a b c d : K}
    (h : ratioThree a b c ∈ Subring.center K) :
    crossRatio a b c d = crossRatio b a d c :=
  (crossRatio_swap_pairs_eq_iff a b c d).mpr
    ((Subring.mem_center_iff.mp h) (ratioThree b a d))

/-- Sufficient condition (c) for `c_r(a, b; c, d) = c_r(b, a; d, c)`:
`r(b, a; d) ∈ Subring.center K`. -/
theorem crossRatio_swap_pairs_of_ratioThree_left_mem_center {a b c d : K}
    (h : ratioThree b a d ∈ Subring.center K) :
    crossRatio a b c d = crossRatio b a d c :=
  (crossRatio_swap_pairs_eq_iff a b c d).mpr
    ((Subring.mem_center_iff.mp h) (ratioThree a b c)).symm

/-- Sufficient condition (d) for `c_r(a, b; c, d) = c_r(b, a; d, c)`:
`r(a, b; d)` commutes with `r(a, b; c)`. -/
theorem crossRatio_swap_pairs_of_commute {a b c d : K}
    (hcomm : Commute (ratioThree a b d) (ratioThree a b c)) :
    crossRatio a b c d = crossRatio b a d c := by
  rw [crossRatio_swap_pairs_eq_iff, ← inv_ratioThree]
  exact hcomm.inv_left₀

end CrossRatio

end Papers.arxiv_2211_16055

end
