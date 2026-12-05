module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Shared Definitions for `arXiv:2209.10124`

Shared carrier definitions and immediate `@[simp]`/`_def`/`_iff` API for the formalization of
Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in Banach \*-algebras and its
applications* (`arXiv:2209.10124v1`, `main.tex`):

- `StarProjectionCorner` and `compress`: unital `StarRing` carrier `p A p` of a star projection
  `hp : IsStarProjection p`, wrapping `hp.isIdempotentElem.Corner` so the `StarRing` instance is
  keyed cleanly on `hp`.
- `upperTriMatrix`: canonical `2 × 2` upper-triangular matrix `[[a, b], [0, d]]` over a ring `A`.
- `IsStarDMP`: predicate for `*-DMP` elements (`∃ n ≥ 1`, `a ^ n` is both Moore–Penrose invertible
  and group invertible with `moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)`), proved under
  standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_10124.StarProjectionCorner`
- `Papers.arxiv_2209_10124.compress`
- `Papers.arxiv_2209_10124.upperTriMatrix`
- `Papers.arxiv_2209_10124.IsStarDMP`

## Source correspondence

- `main.tex`:
  - Section 2, Peirce corners & `2 × 2` upper-triangular matrices (lines 99–124):
    `StarProjectionCorner`, `compress`, `upperTriMatrix`.
  - Section 3, `*-DMP` definition (line 406): `IsStarDMP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing

section CornerCarrier

variable {A : Type*} [Ring A] [StarRing A] {p : A}

/-- Corner ring `p A p` of a star projection `p` (`p ^ 2 = p = star p`), wrapping
`hp.isIdempotentElem.Corner` so the `StarRing` instance is keyed cleanly on `hp`. -/
@[ext]
structure StarProjectionCorner (hp : IsStarProjection p) where
  /-- Underlying `IsIdempotentElem.Corner` element. -/
  toCorner : hp.isIdempotentElem.Corner

namespace StarProjectionCorner

/-- Underlying element in `A` of an element of `StarProjectionCorner hp`. -/
def val {hp : IsStarProjection p} (b : StarProjectionCorner hp) : A := b.toCorner.1

/-- Definitional unfolding of `StarProjectionCorner.val`. -/
theorem val_def {hp : IsStarProjection p} (b : StarProjectionCorner hp) :
    b.val = b.toCorner.1 := by rfl

/-- Left absorption `p * b.val = b.val` for elements of `StarProjectionCorner hp`. -/
@[simp]
theorem mul_val {hp : IsStarProjection p} (b : StarProjectionCorner hp) : p * b.val = b.val :=
  hp.isIdempotentElem.mul_corner_val b.toCorner

/-- Right absorption `b.val * p = b.val` for elements of `StarProjectionCorner hp`. -/
@[simp]
theorem val_mul_proj {hp : IsStarProjection p} (b : StarProjectionCorner hp) : b.val * p = b.val :=
  hp.isIdempotentElem.corner_val_mul b.toCorner

/-- Injectivity of `StarProjectionCorner.val` into `A`. -/
theorem val_injective {hp : IsStarProjection p} :
    Function.Injective (val (hp := hp)) :=
  fun _ _ h ↦ StarProjectionCorner.ext (Subtype.ext h)

/-- Star closure of `StarProjectionCorner hp`. -/
theorem corner_star_mem {hp : IsStarProjection p} (a : StarProjectionCorner hp) :
    star a.val ∈ Subsemigroup.corner p :=
  (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr
    ⟨by calc p * star a.val = star p * star a.val := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (a.val * p) := (star_mul a.val p).symm
        _ = star a.val := by rw [a.val_mul_proj],
     by calc star a.val * p = star a.val * star p := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (p * a.val) := (star_mul p a.val).symm
        _ = star a.val := by rw [a.mul_val]⟩

/-- Canonical unital `Ring` structure on `StarProjectionCorner hp`. -/
instance instRing {hp : IsStarProjection p} : Ring (StarProjectionCorner hp) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.toCorner + b.toCorner⟩
  neg a := ⟨-a.toCorner⟩
  sub a b := ⟨a.toCorner - b.toCorner⟩
  mul a b := ⟨a.toCorner * b.toCorner⟩
  nsmul n a := ⟨n • a.toCorner⟩
  zsmul n a := ⟨n • a.toCorner⟩
  npow n a := ⟨a.toCorner ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := congrArg StarProjectionCorner.mk (add_assoc a.toCorner b.toCorner c.toCorner)
  zero_add a := congrArg StarProjectionCorner.mk (zero_add a.toCorner)
  add_zero a := congrArg StarProjectionCorner.mk (add_zero a.toCorner)
  nsmul_zero a := congrArg StarProjectionCorner.mk (zero_nsmul a.toCorner)
  nsmul_succ n a := congrArg StarProjectionCorner.mk (succ_nsmul a.toCorner n)
  zsmul_zero' a := congrArg StarProjectionCorner.mk (zero_zsmul a.toCorner)
  zsmul_succ' n a := congrArg StarProjectionCorner.mk <| by
    change (Int.ofNat n.succ) • a.toCorner = Int.ofNat n • a.toCorner + a.toCorner
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul]
  zsmul_neg' n a := congrArg StarProjectionCorner.mk <| by
    change (Int.negSucc n) • a.toCorner = -((Int.ofNat n.succ) • a.toCorner)
    rw [Int.ofNat_eq_natCast, natCast_zsmul, negSucc_zsmul]
  neg_add_cancel a := congrArg StarProjectionCorner.mk (neg_add_cancel a.toCorner)
  add_comm a b := congrArg StarProjectionCorner.mk (add_comm a.toCorner b.toCorner)
  sub_eq_add_neg a b := congrArg StarProjectionCorner.mk (sub_eq_add_neg a.toCorner b.toCorner)
  mul_assoc a b c := congrArg StarProjectionCorner.mk (mul_assoc a.toCorner b.toCorner c.toCorner)
  zero_mul a := congrArg StarProjectionCorner.mk (zero_mul a.toCorner)
  mul_zero a := congrArg StarProjectionCorner.mk (mul_zero a.toCorner)
  one_mul a := congrArg StarProjectionCorner.mk (one_mul a.toCorner)
  mul_one a := congrArg StarProjectionCorner.mk (mul_one a.toCorner)
  npow_zero a := congrArg StarProjectionCorner.mk (pow_zero a.toCorner)
  npow_succ n a := congrArg StarProjectionCorner.mk (pow_succ a.toCorner n)
  left_distrib a b c :=
    congrArg StarProjectionCorner.mk (left_distrib a.toCorner b.toCorner c.toCorner)
  right_distrib a b c :=
    congrArg StarProjectionCorner.mk (right_distrib a.toCorner b.toCorner c.toCorner)
  natCast_zero := congrArg StarProjectionCorner.mk Nat.cast_zero
  natCast_succ n := congrArg StarProjectionCorner.mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg StarProjectionCorner.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg StarProjectionCorner.mk (Int.cast_negSucc n)

/-- Canonical `StarRing` structure on `StarProjectionCorner hp`. -/
instance instStarRing {hp : IsStarProjection p} : StarRing (StarProjectionCorner hp) where
  star a := ⟨⟨star a.val, corner_star_mem a⟩⟩
  star_involutive a := by exact val_injective (star_star a.val)
  star_mul a b := by exact val_injective (star_mul a.val b.val)
  star_add a b := by exact val_injective (StarAddMonoid.star_add a.val b.val)

@[simp, grind =]
theorem val_zero {hp : IsStarProjection p} : (0 : StarProjectionCorner hp).val = 0 := by rfl

@[simp, grind =]
theorem val_one {hp : IsStarProjection p} : (1 : StarProjectionCorner hp).val = p := by rfl

@[simp, grind =]
theorem val_add {hp : IsStarProjection p} (a b : StarProjectionCorner hp) :
    (a + b).val = a.val + b.val := by rfl

@[simp, grind =]
theorem val_neg {hp : IsStarProjection p} (a : StarProjectionCorner hp) :
    (-a).val = -a.val := by rfl

@[simp, grind =]
theorem val_sub {hp : IsStarProjection p} (a b : StarProjectionCorner hp) :
    (a - b).val = a.val - b.val := by rfl

@[simp, grind =]
theorem val_mul {hp : IsStarProjection p} (a b : StarProjectionCorner hp) :
    (a * b).val = a.val * b.val := by rfl

@[simp, grind =]
theorem val_star {hp : IsStarProjection p} (a : StarProjectionCorner hp) :
    (star a).val = star a.val := by rfl

@[simp, grind =]
theorem val_pow {hp : IsStarProjection p} (a : StarProjectionCorner hp) :
    ∀ {k : ℕ}, 1 ≤ k → (a ^ k).val = a.val ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp only [pow_one]
  | k + 2, _ => by
    rw [pow_succ a (k + 1), pow_succ a.val (k + 1), val_mul, val_pow a (Nat.succ_pos k)]

@[simp, grind =]
theorem val_mk {hp : IsStarProjection p} (c : hp.isIdempotentElem.Corner) :
    (⟨c⟩ : StarProjectionCorner hp).val = c.1 := by rfl

end StarProjectionCorner

/-- Compression `x ↦ p * x * p` from `A` into `StarProjectionCorner hp`. -/
def compress (hp : IsStarProjection p) (x : A) : StarProjectionCorner hp :=
  ⟨hp.isIdempotentElem.compress x⟩

/-- Definitional unfolding of `compress`. -/
theorem compress_def (hp : IsStarProjection p) (x : A) :
    compress hp x = ⟨hp.isIdempotentElem.compress x⟩ := by rfl

@[simp, grind =]
theorem val_compress (hp : IsStarProjection p) (x : A) :
    (compress hp x).val = p * x * p :=
  hp.isIdempotentElem.val_compress x

@[simp, grind =]
theorem compress_val {hp : IsStarProjection p} (b : StarProjectionCorner hp) :
    compress hp b.val = b :=
  StarProjectionCorner.val_injective (by rw [val_compress, b.mul_val, b.val_mul_proj])

@[simp]
theorem compress_zero (hp : IsStarProjection p) : compress hp 0 = 0 :=
  StarProjectionCorner.val_injective (by simp)

@[simp]
theorem compress_one (hp : IsStarProjection p) : compress hp 1 = 1 :=
  StarProjectionCorner.val_injective (by simp [hp.isIdempotentElem.eq])

@[simp]
theorem compress_add (hp : IsStarProjection p) (x y : A) :
    compress hp (x + y) = compress hp x + compress hp y :=
  StarProjectionCorner.val_injective (by simp [mul_add, add_mul])

@[simp]
theorem compress_sub (hp : IsStarProjection p) (x y : A) :
    compress hp (x - y) = compress hp x - compress hp y :=
  StarProjectionCorner.val_injective (by simp [mul_sub, sub_mul])

@[simp]
theorem compress_neg (hp : IsStarProjection p) (x : A) :
    compress hp (-x) = -compress hp x :=
  StarProjectionCorner.val_injective (by simp)

@[simp]
theorem compress_star (hp : IsStarProjection p) (x : A) :
    compress hp (star x) = star (compress hp x) :=
  StarProjectionCorner.val_injective (by simp [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc])

end CornerCarrier

section UpperTriMatrixCarrier

variable {A : Type*} [Ring A]

/-- Canonical `2 × 2` upper-triangular matrix `[[a, b], [0, d]]` over `A`. -/
def upperTriMatrix (a b d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then 0 else d)

/-- Definitional unfolding of `upperTriMatrix`. -/
theorem upperTriMatrix_def (a b d : A) :
    upperTriMatrix a b d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then 0 else d) :=
  by rfl

@[simp, grind =]
theorem upperTriMatrix_apply_zero_zero (a b d : A) : upperTriMatrix a b d 0 0 = a := by rfl

@[simp, grind =]
theorem upperTriMatrix_apply_zero_one (a b d : A) : upperTriMatrix a b d 0 1 = b := by rfl

@[simp, grind =]
theorem upperTriMatrix_apply_one_zero (a b d : A) : upperTriMatrix a b d 1 0 = 0 := by rfl

@[simp, grind =]
theorem upperTriMatrix_apply_one_one (a b d : A) : upperTriMatrix a b d 1 1 = d := by rfl

end UpperTriMatrixCarrier

section StarDMPCarrier

/-- An element `a` of a `StarMul` monoid with zero is `*-DMP` if there exists `n ≥ 1` such that
`a ^ n` is both Moore–Penrose invertible and group invertible with equal inverses
`moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)`. -/
def IsStarDMP {A : Type*} [Monoid A] [Zero A] [StarMul A] (a : A) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ IsMoorePenroseInvertible (a ^ n) ∧ IsGroupInvertible (a ^ n) ∧
    moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)

/-- Definitional unfolding of `IsStarDMP`. -/
theorem isStarDMP_def {A : Type*} [Monoid A] [Zero A] [StarMul A] (a : A) :
    IsStarDMP a = (∃ n : ℕ, 1 ≤ n ∧ IsMoorePenroseInvertible (a ^ n) ∧
      IsGroupInvertible (a ^ n) ∧ moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)) := by rfl

@[simp, grind =]
theorem isStarDMP_iff {A : Type*} [Monoid A] [Zero A] [StarMul A] {a : A} :
    IsStarDMP a ↔ ∃ n : ℕ, 1 ≤ n ∧ IsMoorePenroseInvertible (a ^ n) ∧
      IsGroupInvertible (a ^ n) ∧ moorePenroseInverse (a ^ n) = drazinInverse (a ^ n) := by
  rfl

end StarDMPCarrier

end Papers.arxiv_2209_10124
