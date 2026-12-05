module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short Weierstrass curves and the elliptic curve family `C_m`

This module formalizes the short Weierstrass elliptic curve preliminaries, the elliptic curve
family `C_m : y^2 = x^3 - m^2 x + p^2 q^2` over `ℤ`, `ℚ`, and `ZMod ℓ`, non-vanishing of its
discriminant via 3-adic valuation parity for `p, q ≠ 0`, explicit affine point-doubling formulas,
and the canonical rational points `A_m = (0, pq)`, `B_m = (m, pq)`, and `A_m + B_m = (-m, -pq)`.

## Main declarations

* `shortWeierstrass_Δ`, `isElliptic_shortWeierstrass_iff`,
  `isElliptic_shortWeierstrass_numberField_iff`, `equation_shortWeierstrass_iff`,
  `nonsingular_shortWeierstrass_iff_of_isElliptic`
* `familyCurve`, `familyCurveRat`, `familyCurveMod`, `familyCurve_Δ`, `familyCurveRat_Δ`,
  `familyCurveMod_Δ`, `familyCurve_Δ_ne_zero`, `isElliptic_familyCurveRat`,
  `isElliptic_familyCurveRat_of_prime`
* `two_nsmul_eq_some_iff`, `two_nsmul_some_coords`, `two_nsmul_some_x_eq`
* `pointA`, `pointB`, `pointA_add_pointB`

## Source correspondence

Formalizes `arXiv:2201.00310` Section 2 (`Definition`), Section 3 (`\eqref{eqa}`, `\eqref{eqaa}`),
Section 4 (`\Delta(C_m)`), and Section 5 (`A_m`, `B_m`, and `A_m + B_m` in Lemma `\ref{lab}`).
-/

public section

namespace Papers.arxiv_2201_00310

section ShortWeierstrass

/-- Discriminant of a short Weierstrass curve `y^2 = x^3 + b * x + c` over a commutative ring. -/
theorem shortWeierstrass_Δ {R : Type*} [CommRing R] (b c : R) :
    (⟨0, 0, 0, b, c⟩ : WeierstrassCurve R).Δ = -16 * (4 * b ^ 3 + 27 * c ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Over a field with `2 ≠ 0`, a short Weierstrass curve `y^2 = x^3 + b * x + c` is elliptic
if and only if `-(4 * b ^ 3 + 27 * c ^ 2) ≠ 0`. -/
theorem isElliptic_shortWeierstrass_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b c : K) :
    (⟨0, 0, 0, b, c⟩ : WeierstrassCurve K).IsElliptic ↔ -(4 * b ^ 3 + 27 * c ^ 2) ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortWeierstrass_Δ]
  have h16 : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
  rw [show -16 * (4 * b ^ 3 + 27 * c ^ 2) = (2 : K) ^ 4 * -(4 * b ^ 3 + 27 * c ^ 2) by ring]
  exact mul_ne_zero_iff_left h16

/-- Over a number field `K`, a short Weierstrass curve `y^2 = x^3 + b * x + c` is elliptic if
and only if `-(4 * b ^ 3 + 27 * c ^ 2) ≠ 0`. -/
theorem isElliptic_shortWeierstrass_numberField_iff {K : Type*} [Field K] [NumberField K]
    (b c : K) :
    (⟨0, 0, 0, b, c⟩ : WeierstrassCurve K).IsElliptic ↔ -(4 * b ^ 3 + 27 * c ^ 2) ≠ 0 :=
  isElliptic_shortWeierstrass_iff two_ne_zero b c

/-- Affine Weierstrass equation of a short Weierstrass curve `y^2 = x^3 + b * x + c`. -/
theorem equation_shortWeierstrass_iff {R : Type*} [CommRing R] (b c x y : R) :
    (⟨0, 0, 0, b, c⟩ : WeierstrassCurve R).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + b * x + c := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [zero_mul, add_zero]

/-- Nonsingularity of an affine point on an elliptic short Weierstrass curve. -/
theorem nonsingular_shortWeierstrass_iff_of_isElliptic {K : Type*} [Field K] (b c : K)
    [(⟨0, 0, 0, b, c⟩ : WeierstrassCurve K).IsElliptic] (x y : K) :
    (⟨0, 0, 0, b, c⟩ : WeierstrassCurve K).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + b * x + c := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, equation_shortWeierstrass_iff]

end ShortWeierstrass

section FamilyCurve

/-- The integral Weierstrass curve `y^2 = x^3 - m^2 x + (p * q)^2` over `ℤ`. -/
def familyCurve (m p q : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -m ^ 2, (p * q) ^ 2⟩

/-- Definitional equation for `familyCurve`. -/
theorem familyCurve_def (m p q : ℤ) :
    familyCurve m p q = ⟨0, 0, 0, -m ^ 2, (p * q) ^ 2⟩ := by
  rfl

@[simp]
theorem familyCurve_a₁ (m p q : ℤ) : (familyCurve m p q).a₁ = 0 := by
  rfl

@[simp]
theorem familyCurve_a₂ (m p q : ℤ) : (familyCurve m p q).a₂ = 0 := by
  rfl

@[simp]
theorem familyCurve_a₃ (m p q : ℤ) : (familyCurve m p q).a₃ = 0 := by
  rfl

@[simp]
theorem familyCurve_a₄ (m p q : ℤ) : (familyCurve m p q).a₄ = -m ^ 2 := by
  rfl

@[simp]
theorem familyCurve_a₆ (m p q : ℤ) : (familyCurve m p q).a₆ = (p * q) ^ 2 := by
  rfl

@[simp]
theorem familyCurve_b₂ (m p q : ℤ) : (familyCurve m p q).b₂ = 0 := by
  simp [WeierstrassCurve.b₂]

@[simp]
theorem familyCurve_b₄ (m p q : ℤ) : (familyCurve m p q).b₄ = -2 * m ^ 2 := by
  simp [WeierstrassCurve.b₄]

@[simp]
theorem familyCurve_b₆ (m p q : ℤ) : (familyCurve m p q).b₆ = 4 * (p * q) ^ 2 := by
  simp [WeierstrassCurve.b₆]

@[simp]
theorem familyCurve_b₈ (m p q : ℤ) : (familyCurve m p q).b₈ = -m ^ 4 := by
  simp only [WeierstrassCurve.b₈, familyCurve_a₁, familyCurve_a₂, familyCurve_a₃,
    familyCurve_a₄, familyCurve_a₆]
  ring

/-- Discriminant of the integral curve `familyCurve m p q`. -/
theorem familyCurve_Δ (m p q : ℤ) :
    (familyCurve m p q).Δ = 16 * (4 * m ^ 6 - 27 * p ^ 4 * q ^ 4) := by
  rw [familyCurve_def, shortWeierstrass_Δ]
  ring

/-- Symmetry of `familyCurve` in `p` and `q`. -/
theorem familyCurve_comm (m p q : ℤ) : familyCurve m p q = familyCurve m q p := by
  simp only [familyCurve_def, mul_comm p q]

/-- The rational Weierstrass curve `y^2 = x^3 - m^2 x + (p * q)^2` over `ℚ`. -/
def familyCurveRat (m p q : ℤ) : WeierstrassCurve ℚ :=
  (familyCurve m p q).baseChange ℚ

/-- Definitional equation for `familyCurveRat`. -/
theorem familyCurveRat_def (m p q : ℤ) :
    familyCurveRat m p q = (familyCurve m p q).baseChange ℚ := by
  rfl

/-- Explicit Weierstrass curve tuple for `familyCurveRat`. -/
theorem familyCurveRat_eq (m p q : ℤ) :
    familyCurveRat m p q =
      ⟨0, 0, 0, -(m : ℚ) ^ 2, ((p : ℚ) * (q : ℚ)) ^ 2⟩ := by
  simp only [familyCurveRat_def, familyCurve_def, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, eq_intCast, Int.cast_zero, Int.cast_neg, Int.cast_pow, Int.cast_mul]

/-- Mapping `familyCurve m p q` along `Int.castRingHom ℚ` yields `familyCurveRat m p q`. -/
theorem familyCurve_map_rat (m p q : ℤ) :
    (familyCurve m p q).map (Int.castRingHom ℚ) = familyCurveRat m p q := by
  rw [familyCurveRat_def, WeierstrassCurve.baseChange]
  rfl

@[simp]
theorem familyCurveRat_a₁ (m p q : ℤ) : (familyCurveRat m p q).a₁ = 0 := by
  rw [familyCurveRat_eq]

@[simp]
theorem familyCurveRat_a₂ (m p q : ℤ) : (familyCurveRat m p q).a₂ = 0 := by
  rw [familyCurveRat_eq]

@[simp]
theorem familyCurveRat_a₃ (m p q : ℤ) : (familyCurveRat m p q).a₃ = 0 := by
  rw [familyCurveRat_eq]

@[simp]
theorem familyCurveRat_a₄ (m p q : ℤ) : (familyCurveRat m p q).a₄ = -(m : ℚ) ^ 2 := by
  rw [familyCurveRat_eq]

@[simp]
theorem familyCurveRat_a₆ (m p q : ℤ) :
    (familyCurveRat m p q).a₆ = (p : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
  rw [familyCurveRat_eq]
  ring

@[simp]
theorem familyCurveRat_b₂ (m p q : ℤ) : (familyCurveRat m p q).b₂ = 0 := by
  simp [WeierstrassCurve.b₂]

@[simp]
theorem familyCurveRat_b₄ (m p q : ℤ) : (familyCurveRat m p q).b₄ = -2 * (m : ℚ) ^ 2 := by
  simp [WeierstrassCurve.b₄]

@[simp]
theorem familyCurveRat_b₆ (m p q : ℤ) :
    (familyCurveRat m p q).b₆ = 4 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
  simp [WeierstrassCurve.b₆]
  ring

@[simp]
theorem familyCurveRat_b₈ (m p q : ℤ) : (familyCurveRat m p q).b₈ = -(m : ℚ) ^ 4 := by
  simp only [WeierstrassCurve.b₈, familyCurveRat_a₁, familyCurveRat_a₂, familyCurveRat_a₃,
    familyCurveRat_a₄, familyCurveRat_a₆]
  ring

/-- Discriminant of `familyCurveRat m p q`. -/
theorem familyCurveRat_Δ (m p q : ℤ) :
    (familyCurveRat m p q).Δ =
      16 * (4 * (m : ℚ) ^ 6 - 27 * (p : ℚ) ^ 4 * (q : ℚ) ^ 4) := by
  rw [familyCurveRat_eq, shortWeierstrass_Δ]
  ring

/-- Symmetry of `familyCurveRat` in `p` and `q`. -/
theorem familyCurveRat_comm (m p q : ℤ) : familyCurveRat m p q = familyCurveRat m q p := by
  simp only [familyCurveRat_def, familyCurve_comm]

/-- The reduction modulo `ℓ` of `familyCurve m p q` as a Weierstrass curve over `ZMod ℓ`. -/
def familyCurveMod (m p q : ℤ) (ℓ : ℕ) : WeierstrassCurve (ZMod ℓ) :=
  (familyCurve m p q).map (Int.castRingHom (ZMod ℓ))

/-- Definitional equation for `familyCurveMod`. -/
theorem familyCurveMod_def (m p q : ℤ) (ℓ : ℕ) :
    familyCurveMod m p q ℓ = (familyCurve m p q).map (Int.castRingHom (ZMod ℓ)) := by
  rfl

/-- Explicit Weierstrass curve tuple for `familyCurveMod`. -/
theorem familyCurveMod_eq (m p q : ℤ) (ℓ : ℕ) :
    familyCurveMod m p q ℓ =
      ⟨0, 0, 0, -(m : ZMod ℓ) ^ 2, ((p : ZMod ℓ) * (q : ZMod ℓ)) ^ 2⟩ := by
  simp only [familyCurveMod_def, familyCurve_def, WeierstrassCurve.map, Int.coe_castRingHom,
    Int.cast_zero, Int.cast_neg, Int.cast_pow, Int.cast_mul]

@[simp]
theorem familyCurveMod_a₁ (m p q : ℤ) (ℓ : ℕ) : (familyCurveMod m p q ℓ).a₁ = 0 := by
  rw [familyCurveMod_eq]

@[simp]
theorem familyCurveMod_a₂ (m p q : ℤ) (ℓ : ℕ) : (familyCurveMod m p q ℓ).a₂ = 0 := by
  rw [familyCurveMod_eq]

@[simp]
theorem familyCurveMod_a₃ (m p q : ℤ) (ℓ : ℕ) : (familyCurveMod m p q ℓ).a₃ = 0 := by
  rw [familyCurveMod_eq]

@[simp]
theorem familyCurveMod_a₄ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).a₄ = -(m : ZMod ℓ) ^ 2 := by
  rw [familyCurveMod_eq]

@[simp]
theorem familyCurveMod_a₆ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).a₆ = (p : ZMod ℓ) ^ 2 * (q : ZMod ℓ) ^ 2 := by
  rw [familyCurveMod_eq]
  ring

@[simp]
theorem familyCurveMod_b₂ (m p q : ℤ) (ℓ : ℕ) : (familyCurveMod m p q ℓ).b₂ = 0 := by
  simp [WeierstrassCurve.b₂]

@[simp]
theorem familyCurveMod_b₄ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).b₄ = -2 * (m : ZMod ℓ) ^ 2 := by
  simp [WeierstrassCurve.b₄]

@[simp]
theorem familyCurveMod_b₆ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).b₆ = 4 * (p : ZMod ℓ) ^ 2 * (q : ZMod ℓ) ^ 2 := by
  simp [WeierstrassCurve.b₆]
  ring

@[simp]
theorem familyCurveMod_b₈ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).b₈ = -(m : ZMod ℓ) ^ 4 := by
  simp only [WeierstrassCurve.b₈, familyCurveMod_a₁, familyCurveMod_a₂, familyCurveMod_a₃,
    familyCurveMod_a₄, familyCurveMod_a₆]
  ring

/-- Discriminant of `familyCurveMod m p q ℓ`. -/
theorem familyCurveMod_Δ (m p q : ℤ) (ℓ : ℕ) :
    (familyCurveMod m p q ℓ).Δ =
      16 * (4 * (m : ZMod ℓ) ^ 6 - 27 * (p : ZMod ℓ) ^ 4 * (q : ZMod ℓ) ^ 4) := by
  rw [familyCurveMod_eq, shortWeierstrass_Δ]
  ring

/-- Symmetry of `familyCurveMod` in `p` and `q`. -/
theorem familyCurveMod_comm (m p q : ℤ) (ℓ : ℕ) :
    familyCurveMod m p q ℓ = familyCurveMod m q p ℓ := by
  simp only [familyCurveMod_def, familyCurve_comm]

private theorem padicValInt_pow (r : ℕ) [Fact r.Prime] {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt r (a ^ n) = n * padicValInt r a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero n ha) ha, ih, add_mul, one_mul]

/-- For nonzero integers `p` and `q`, `4 * m ^ 6 - 27 * p ^ 4 * q ^ 4 ≠ 0` by 3-adic
valuation parity. -/
private theorem four_mul_pow_six_sub_ne_zero {m p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    4 * m ^ 6 - 27 * p ^ 4 * q ^ 4 ≠ 0 := by
  intro hsub
  have hm_eq : 4 * m ^ 6 = 27 * p ^ 4 * q ^ 4 := sub_eq_zero.mp hsub
  by_cases hm : m = 0
  · subst hm
    simp [hp, hq] at hm_eq
  · have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hval := congrArg (padicValInt 3) hm_eq
    have hlhs : padicValInt 3 (4 * m ^ 6) = 6 * padicValInt 3 m := by
      rw [padicValInt.mul (by decide) (pow_ne_zero 6 hm),
        padicValInt.eq_zero_of_not_dvd (by decide), zero_add, padicValInt_pow 3 hm 6]
    have hrhs :
        padicValInt 3 (27 * p ^ 4 * q ^ 4) =
          3 + 4 * padicValInt 3 p + 4 * padicValInt 3 q := by
      have h27 : (27 : ℤ) = (3 : ℤ) ^ 3 := by norm_num
      have hv3 : padicValInt 3 (3 : ℤ) = 1 := padicValInt.self (by decide)
      rw [padicValInt.mul (mul_ne_zero (by decide) (pow_ne_zero 4 hp)) (pow_ne_zero 4 hq),
        padicValInt.mul (by decide) (pow_ne_zero 4 hp), h27,
        padicValInt_pow 3 (by decide) 3, hv3, mul_one,
        padicValInt_pow 3 hp 4, padicValInt_pow 3 hq 4]
    rw [hlhs, hrhs] at hval
    omega

/-- For nonzero integers `p` and `q`, the discriminant of `familyCurve m p q` is nonzero. -/
theorem familyCurve_Δ_ne_zero {m p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurve m p q).Δ ≠ 0 := by
  rw [familyCurve_Δ]
  exact mul_ne_zero (by decide) (four_mul_pow_six_sub_ne_zero hp hq)

/-- For nonzero integers `p` and `q`, the discriminant of `familyCurveRat m p q` is nonzero. -/
theorem familyCurveRat_Δ_ne_zero {m p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).Δ ≠ 0 := by
  rw [familyCurveRat_def, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
  exact_mod_cast familyCurve_Δ_ne_zero hp hq

/-- For nonzero integers `p` and `q`, `familyCurveRat m p q` is an elliptic curve over `ℚ`. -/
theorem isElliptic_familyCurveRat {m p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).IsElliptic :=
  (WeierstrassCurve.isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (familyCurveRat_Δ_ne_zero hp hq))

/-- For primes `p` and `q`, `familyCurveRat m p q` is an elliptic curve over `ℚ`. -/
theorem isElliptic_familyCurveRat_of_prime (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (familyCurveRat m p q).IsElliptic :=
  isElliptic_familyCurveRat (Int.natCast_ne_zero.mpr hp.ne_zero)
    (Int.natCast_ne_zero.mpr hq.ne_zero)

/-- Affine Weierstrass equation for `familyCurveRat m p q`. -/
theorem equation_familyCurveRat_iff (m p q : ℤ) (x y : ℚ) :
    (familyCurveRat m p q).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - (m : ℚ) ^ 2 * x + (p : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [familyCurveRat_a₁, familyCurveRat_a₂, familyCurveRat_a₃, familyCurveRat_a₄,
    familyCurveRat_a₆]
  ring_nf

/-- Nonsingularity condition for `familyCurveRat m p q` when `p ≠ 0` and `q ≠ 0`. -/
theorem nonsingular_familyCurveRat_iff {m p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (x y : ℚ) :
    (familyCurveRat m p q).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 - (m : ℚ) ^ 2 * x + (p : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
  have : (familyCurveRat m p q).IsElliptic := isElliptic_familyCurveRat hp hq
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, equation_familyCurveRat_iff]

/-- Affine Weierstrass equation for `familyCurveMod m p q ℓ`. -/
theorem equation_familyCurveMod_iff (m p q : ℤ) (ℓ : ℕ) (x y : ZMod ℓ) :
    (familyCurveMod m p q ℓ).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - (m : ZMod ℓ) ^ 2 * x + (p : ZMod ℓ) ^ 2 * (q : ZMod ℓ) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [familyCurveMod_a₁, familyCurveMod_a₂, familyCurveMod_a₃, familyCurveMod_a₄,
    familyCurveMod_a₆]
  ring_nf

/-- Nonsingularity condition for `familyCurveMod m p q ℓ` when its discriminant is nonzero. -/
theorem nonsingular_familyCurveMod_iff_of_Δ_ne_zero {m p q : ℤ} {ℓ : ℕ}
    (hΔ : (familyCurveMod m p q ℓ).Δ ≠ 0) (x y : ZMod ℓ) :
    (familyCurveMod m p q ℓ).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 - (m : ZMod ℓ) ^ 2 * x + (p : ZMod ℓ) ^ 2 * (q : ZMod ℓ) ^ 2 := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
    equation_familyCurveMod_iff]

/-- Negated `y`-coordinate on `familyCurveRat m p q`. -/
theorem negY_familyCurveRat (m p q : ℤ) (x y : ℚ) :
    (familyCurveRat m p q).toAffine.negY x y = -y := by
  simp only [WeierstrassCurve.Affine.negY, familyCurveRat_a₁, familyCurveRat_a₃]
  ring

/-- Negation preserves nonsingularity in `y ↦ -y` on `familyCurveRat m p q`. -/
theorem nonsingular_neg_y_familyCurveRat {m p q : ℤ} {x y : ℚ}
    (h : (familyCurveRat m p q).toAffine.Nonsingular x y) :
    (familyCurveRat m p q).toAffine.Nonsingular x (-y) := by
  rw [← negY_familyCurveRat m p q x y]
  exact (WeierstrassCurve.Affine.nonsingular_neg x y).mpr h

/-- Negation of a rational affine point on `familyCurveRat m p q`. -/
theorem neg_some_familyCurveRat {m p q : ℤ} {x y : ℚ}
    (h : (familyCurveRat m p q).toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      .some x (-y) (nonsingular_neg_y_familyCurveRat h) := by
  simp only [WeierstrassCurve.Affine.Point.neg_some, negY_familyCurveRat]

end FamilyCurve

section Doubling

/-- A rational affine point `(x, y)` on `familyCurveRat m p q` doubles to `0` if and only if
`y = 0`. -/
theorem two_nsmul_some_eq_zero_iff {m p q : ℤ} {x y : ℚ}
    (hns : (familyCurveRat m p q).toAffine.Nonsingular x y) :
    2 • (WeierstrassCurve.Affine.Point.some x y hns) = 0 ↔ y = 0 := by
  rw [two_nsmul]
  constructor
  · intro h0
    by_contra hy
    have hny : y ≠ (familyCurveRat m p q).toAffine.negY x y := by
      rw [negY_familyCurveRat]
      intro hneg
      have h2y : (2 : ℚ) * y = 0 := by linear_combination hneg
      exact hy ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hny] at h0
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
  · intro hy
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    rw [negY_familyCurveRat, hy, neg_zero]

/-- Explicit coordinates for doubling a rational affine point `P = (x, y)` on
`familyCurveRat m p q`. -/
theorem two_nsmul_eq_some_iff {m p q : ℤ} {x y x' y' : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'} :
    2 • (WeierstrassCurve.Affine.Point.some x y hns) = .some x' y' hns' ↔
      y ≠ 0 ∧
        x' = (x ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x ^ 2 -
          8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * x) / (4 * y ^ 2) ∧
        y' = -y - (3 * x ^ 2 - (m : ℚ) ^ 2) / (2 * y) * (x' - x) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : 2 • (WeierstrassCurve.Affine.Point.some x 0 hns) = 0 :=
      (two_nsmul_some_eq_zero_iff hns).mpr rfl
    rw [h0]
    constructor
    · intro h0'
      exact absurd h0'.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · rintro ⟨hne, _⟩
      exact absurd rfl hne
  · have hny : y ≠ (familyCurveRat m p q).toAffine.negY x y := by
      rw [negY_familyCurveRat]
      intro hneg
      have h2y : (2 : ℚ) * y = 0 := by linear_combination hneg
      exact hy ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    have h2 :
        2 • (WeierstrassCurve.Affine.Point.some x y hns) =
          .some ((familyCurveRat m p q).toAffine.addX x x
              ((familyCurveRat m p q).toAffine.slope x x y y))
            ((familyCurveRat m p q).toAffine.addY x x y
              ((familyCurveRat m p q).toAffine.slope x x y y))
            (WeierstrassCurve.Affine.nonsingular_add hns hns fun hxy ↦ hny hxy.2) := by
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hny]
    have hslope :
        (familyCurveRat m p q).toAffine.slope x x y y =
          (3 * x ^ 2 - (m : ℚ) ^ 2) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny, negY_familyCurveRat]
      simp only [familyCurveRat_a₁, familyCurveRat_a₂, familyCurveRat_a₄]
      ring
    have hx_coord :
        (familyCurveRat m p q).toAffine.addX x x
            ((familyCurveRat m p q).toAffine.slope x x y y) =
          (x ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x ^ 2 -
            8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * x) / (4 * y ^ 2) := by
      rw [WeierstrassCurve.Affine.addX_self_of_Y_ne hns.1 hny,
        WeierstrassCurve.Affine.den_duplication_eq hns.1]
      simp only [familyCurveRat_a₁, familyCurveRat_a₃, familyCurveRat_b₄,
        familyCurveRat_b₆, familyCurveRat_b₈]
      ring
    have hy_coord :
        (familyCurveRat m p q).toAffine.addY x x y
            ((familyCurveRat m p q).toAffine.slope x x y y) =
          -y - (3 * x ^ 2 - (m : ℚ) ^ 2) / (2 * y) *
            ((familyCurveRat m p q).toAffine.addX x x
              ((familyCurveRat m p q).toAffine.slope x x y y) - x) := by
      rw [WeierstrassCurve.Affine.addY, negY_familyCurveRat,
        WeierstrassCurve.Affine.negAddY, hslope]
      ring
    rw [h2, WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rintro ⟨hx_eq, hy_eq⟩
      refine ⟨hy, ?_, ?_⟩
      · rw [← hx_eq, hx_coord]
      · rw [← hy_eq, hy_coord, hx_eq]
    · rintro ⟨_, hx_eq, hy_eq⟩
      refine ⟨?_, ?_⟩
      · rw [hx_coord, ← hx_eq]
      · rw [hy_coord, hx_coord, ← hx_eq, ← hy_eq]

/-- Forward coordinate extraction from `2 • P = .some x' y' hns'` on `familyCurveRat m p q`. -/
theorem two_nsmul_some_coords {m p q : ℤ} {x y x' y' : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    (h : 2 • (WeierstrassCurve.Affine.Point.some x y hns) = .some x' y' hns') :
    y ≠ 0 ∧
      x' = (x ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x ^ 2 -
        8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * x) / (4 * y ^ 2) ∧
      y' = -y - (3 * x ^ 2 - (m : ℚ) ^ 2) / (2 * y) * (x' - x) :=
  two_nsmul_eq_some_iff.mp h

/-- Non-vanishing of `y` when `2 • (.some x y hns) = .some x' y' hns'` on
`familyCurveRat m p q`. -/
theorem two_nsmul_some_y_ne_zero {m p q : ℤ} {x y x' y' : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    (h : 2 • (WeierstrassCurve.Affine.Point.some x y hns) = .some x' y' hns') :
    y ≠ 0 :=
  (two_nsmul_some_coords h).1

/-- Non-vanishing of the doubling denominator `4 * y ^ 2` when
`2 • (.some x y hns) = .some x' y' hns'` on `familyCurveRat m p q`. -/
theorem two_nsmul_some_four_mul_y_sq_ne_zero {m p q : ℤ} {x y x' y' : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    (h : 2 • (WeierstrassCurve.Affine.Point.some x y hns) = .some x' y' hns') :
    4 * y ^ 2 ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 (two_nsmul_some_y_ne_zero h))

/-- Cleared-denominator polynomial relation for the `x`-coordinate of `2 • (.some x y hns)` on
`familyCurveRat m p q`. -/
theorem two_nsmul_some_x_eq {m p q : ℤ} {x y x' y' : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    (h : 2 • (WeierstrassCurve.Affine.Point.some x y hns) = .some x' y' hns') :
    x' * (4 * y ^ 2) =
      x ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x ^ 2 -
        8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * x := by
  have hx :
      x' = (x ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x ^ 2 -
        8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * x) / (4 * y ^ 2) :=
    (two_nsmul_some_coords h).2.1
  rw [hx, div_mul_cancel₀ _ (two_nsmul_some_four_mul_y_sq_ne_zero h)]

end Doubling

section CanonicalPoints

/-- Nonsingularity of `(0, p * q)` on `familyCurveRat m p q`. -/
theorem nonsingular_pointA (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).toAffine.Nonsingular 0 ((p : ℚ) * (q : ℚ)) := by
  rw [nonsingular_familyCurveRat_iff hp hq]
  ring

/-- Nonsingularity of `(m, p * q)` on `familyCurveRat m p q`. -/
theorem nonsingular_pointB (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).toAffine.Nonsingular (m : ℚ) ((p : ℚ) * (q : ℚ)) := by
  rw [nonsingular_familyCurveRat_iff hp hq]
  ring

/-- Nonsingularity of `(-m, -(p * q))` on `familyCurveRat m p q`. -/
theorem nonsingular_neg_m_neg_pq (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).toAffine.Nonsingular (-(m : ℚ)) (-((p : ℚ) * (q : ℚ))) := by
  rw [nonsingular_familyCurveRat_iff hp hq]
  ring

/-- The canonical rational point `A_m = (0, p * q)` on `familyCurveRat m p q`. -/
noncomputable def pointA (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).toAffine.Point :=
  .some 0 ((p : ℚ) * (q : ℚ)) (nonsingular_pointA m p q hp hq)

/-- Definitional equation for `pointA`. -/
theorem pointA_def (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointA m p q hp hq = .some 0 ((p : ℚ) * (q : ℚ)) (nonsingular_pointA m p q hp hq) := by
  rfl

/-- The canonical rational point `B_m = (m, p * q)` on `familyCurveRat m p q`. -/
noncomputable def pointB (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (familyCurveRat m p q).toAffine.Point :=
  .some (m : ℚ) ((p : ℚ) * (q : ℚ)) (nonsingular_pointB m p q hp hq)

/-- Definitional equation for `pointB`. -/
theorem pointB_def (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointB m p q hp hq =
      .some (m : ℚ) ((p : ℚ) * (q : ℚ)) (nonsingular_pointB m p q hp hq) := by
  rfl

/-- `pointA` is nonzero in the Mordell-Weil group of `familyCurveRat m p q`. -/
theorem pointA_ne_zero (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointA m p q hp hq ≠ 0 := by
  rw [pointA_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- `pointB` is nonzero in the Mordell-Weil group of `familyCurveRat m p q`. -/
theorem pointB_ne_zero (m p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointB m p q hp hq ≠ 0 := by
  rw [pointB_def]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Explicit addition formula `A_m + B_m = (-m, -(p * q))` when `m ≠ 0`. -/
theorem pointA_add_pointB {m p q : ℤ} (hm : m ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointA m p q hp hq + pointB m p q hp hq =
      .some (-(m : ℚ)) (-((p : ℚ) * (q : ℚ))) (nonsingular_neg_m_neg_pq m p q hp hq) := by
  have hx : (0 : ℚ) ≠ (m : ℚ) := by
    exact_mod_cast hm.symm
  rw [pointA_def, pointB_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
    WeierstrassCurve.Affine.Point.some.injEq]
  have hslope :
      (familyCurveRat m p q).toAffine.slope 0 (m : ℚ)
        ((p : ℚ) * (q : ℚ)) ((p : ℚ) * (q : ℚ)) = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    ring
  refine ⟨?_, ?_⟩
  · rw [hslope, WeierstrassCurve.Affine.addX]
    simp only [familyCurveRat_a₁, familyCurveRat_a₂]
    ring
  · rw [WeierstrassCurve.Affine.addY, negY_familyCurveRat,
      WeierstrassCurve.Affine.negAddY, hslope]
    ring

/-- `pointA + pointB` is nonzero in the Mordell-Weil group of `familyCurveRat m p q` when
`m ≠ 0`. -/
theorem pointA_add_pointB_ne_zero {m p q : ℤ} (hm : m ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    pointA m p q hp hq + pointB m p q hp hq ≠ 0 := by
  rw [pointA_add_pointB hm hp hq]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

end CanonicalPoints

end Papers.arxiv_2201_00310
