module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Furthur
   developements regarding Euler equation xyz(x+y+z)=a", arXiv:2209.08157 (v1),
   https://arxiv.org/abs/2209.08157v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Papers.arxiv_2209_08157.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 3 (Algebraic Derivation): Elkies's Parametric Solution and `2P`

Formalizes the algebraic and elliptic-curve derivation in Section 3 ("Derive Elkies's solution")
of Tomita and Couto (`arXiv:2209.08157v1`):
1. Substitution of Elkies's rational ansatz into `x * y * z * (x + y + z) = a` and equivalence
   with `ElkiesEqOne`.
2. Discriminant factorization in `C`, specialization `B = -A + 4 * s ^ 4` to the Weierstrass
   elliptic curve `E₂ = elkiesCurve a s`, and unique determination of the polynomial ansatz
   `(p, q, r) = (-4 a, 0, 12 a)`.
3. Discriminant of `E₂`, nonsingularity of `P = (s^4 - 4a, s^6 + 12as^2)`, explicit doubling
   coordinates `2 • P`, and recovery of `elkiesParamSol` and `elkiesTwoPSol`.

## Main declarations

- `elkiesAnsatz_eq`, `elkiesAnsatz_isEulerThreeSol_iff`: evaluation of `x * y * z * (x + y + z)`
  on `elkiesAnsatz a s A B C` and equivalence with `ElkiesEqOne a s A B C`.
- `elkiesEqOne_discriminant`, `elkiesCurve_equation_iff`, `elkiesCurve_of_specialization`,
  `elkies_ansatz_coeffs_unique`, `elkiesBaseCoords_recover_paramSol`: discriminant in `C`,
  specialization `B = -A + 4 * s ^ 4`, unique polynomial parametrization, and recovery of
  `elkiesParamSol a s`.
- `elkiesCurve_Δ`, `elkiesCurve_isElliptic`, `elkiesBasePoint_equation`,
  `elkiesBasePoint_nonsingular`, `elkiesBasePoint`, `elkiesBasePoint_double_coords`:
  discriminant, nonsingularity of `P`, and doubling coordinates `2P`.
- `elkiesParamSol_isEulerThreeSol`, `elkiesParamSol_inElkiesFamily`,
  `elkiesTwoPSol_inElkiesFamily`, `elkiesTwoPSol_isEulerThreeSol`: verification of Elkies's
  parametric solution and the `2P` solution.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Section 3 (`Derive Elkies's
  solution`, lines 127–203).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

private lemma four_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

private lemma eight_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (8 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [show (8 : K) = 4 * 2 by ring]
  exact mul_ne_zero four_ne_zero h2

/-! ### Elkies's Rational Ansatz and Governing Equation (1) -/

/-- Evaluation of `x * y * z * (x + y + z)` on Elkies's rational ansatz `elkiesAnsatz a s A B C`. -/
theorem elkiesAnsatz_eq {K : Type*} [Field K] [NeZero (2 : K)] {a s A B C : K}
    (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let xyz := elkiesAnsatz a s A B C
    xyz.1 * xyz.2.1 * xyz.2.2 * (xyz.1 + xyz.2.1 + xyz.2.2) =
      a * (A ^ 3 * B + 4 * a * B ^ 3 + s ^ 4 * C ^ 2 * A) / (4 * s ^ 8 * C ^ 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  simp only [elkiesAnsatz_fst, elkiesAnsatz_snd_fst, elkiesAnsatz_snd_snd]
  field_simp
  ring

/-- For nonzero `a, s, A, B, C` in a field of characteristic not `2`, `elkiesAnsatz a s A B C`
solves `x * y * z * (x + y + z) = a` if and only if `ElkiesEqOne a s A B C` holds. -/
theorem elkiesAnsatz_isEulerThreeSol_iff {K : Type*} [Field K] [NeZero (2 : K)] {a s A B C : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let xyz := elkiesAnsatz a s A B C
    IsEulerThreeSol a xyz.1 xyz.2.1 xyz.2.2 ↔ ElkiesEqOne a s A B C := by
  have hden : (4 * s ^ 8 * C ^ 2 : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 8 hs)) (pow_ne_zero 2 hC)
  simp only [isEulerThreeSol_iff, elkiesEqOne_iff]
  rw [elkiesAnsatz_eq hs hA hB hC, div_eq_iff hden, sub_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ ha
    linear_combination h
  · intro h
    rw [h]

/-! ### Discriminant Factorization and Specialization to the Weierstrass Curve `E₂` -/

/-- The discriminant with respect to `C` of `(s^4 A - 4 s^8) C^2 + (A^3 B + 4 a B^3) = 0`. -/
theorem elkiesEqOne_discriminant {R : Type*} [CommRing R] (a s A B : R) :
    0 ^ 2 - 4 * (s ^ 4 * A - 4 * s ^ 8) * (A ^ 3 * B + 4 * a * B ^ 3) =
      -4 * (A - 4 * s ^ 4) * s ^ 4 * B * (A ^ 3 + 4 * a * B ^ 2) := by
  ring

/-- Expanded affine equation of the Weierstrass curve `elkiesCurve a s`. -/
theorem elkiesCurve_equation_iff {R : Type*} [CommRing R] (a s A V : R) :
    (elkiesCurve a s).toAffine.Equation A V ↔
      V ^ 2 = A ^ 3 + 4 * a * A ^ 2 - 32 * s ^ 4 * a * A + 64 * a * s ^ 8 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [elkiesCurve_a₁, elkiesCurve_a₂, elkiesCurve_a₃, elkiesCurve_a₄, elkiesCurve_a₆]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Setting `B = -A + 4 * s ^ 4` identifies `V ^ 2 = A ^ 3 + 4 * a * B ^ 2` with the Weierstrass
equation of `elkiesCurve a s`, and setting `C = V / s ^ 2` solves `ElkiesEqOne`. -/
theorem elkiesCurve_of_specialization {K : Type*} [Field K] {a s A V : K} (hs : s ≠ 0) :
    ((elkiesCurve a s).toAffine.Equation A V ↔ V ^ 2 = A ^ 3 + 4 * a * (-A + 4 * s ^ 4) ^ 2) ∧
      ((elkiesCurve a s).toAffine.Equation A V →
        ElkiesEqOne a s A (-A + 4 * s ^ 4) (V / s ^ 2)) := by
  have heq : (elkiesCurve a s).toAffine.Equation A V ↔
      V ^ 2 = A ^ 3 + 4 * a * (-A + 4 * s ^ 4) ^ 2 := by
    rw [elkiesCurve_equation_iff]
    exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [h]; ring⟩
  refine ⟨heq, fun hW ↦ ?_⟩
  have hV : V ^ 2 = A ^ 3 + 4 * a * (-A + 4 * s ^ 4) ^ 2 := heq.mp hW
  rw [elkiesEqOne_iff]
  field_simp
  linear_combination (A - 4 * s ^ 4) * hV

/-- Substituting the polynomial ansatz `(A, V) = (s^4 + p, s^6 + q s^4 + r s^2)` into
`V^2 = A^3 + 4 a A^2 - 32 s^4 a A + 64 a s^8` for `a ≠ 0` uniquely determines
`(p, q, r) = (-4 a, 0, 12 a)`. -/
theorem elkies_ansatz_coeffs_unique {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a p q r : R} (ha : a ≠ 0) (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (hpoly : ((Polynomial.X ^ 6 + Polynomial.C q * Polynomial.X ^ 4 +
        Polynomial.C r * Polynomial.X ^ 2 : Polynomial R) ^ 2) =
      (Polynomial.X ^ 4 + Polynomial.C p) ^ 3 +
        Polynomial.C (4 * a) * (Polynomial.X ^ 4 + Polynomial.C p) ^ 2 -
        Polynomial.C (32 * a) * Polynomial.X ^ 4 * (Polynomial.X ^ 4 + Polynomial.C p) +
        Polynomial.C (64 * a) * Polynomial.X ^ 8) :
    p = -4 * a ∧ q = 0 ∧ r = 12 * a := by
  have hc10 := congrArg (fun f : Polynomial R ↦ f.coeff 10) hpoly
  have hc8 := congrArg (fun f : Polynomial R ↦ f.coeff 8) hpoly
  have hc4 := congrArg (fun f : Polynomial R ↦ f.coeff 4) hpoly
  have hc0 := congrArg (fun f : Polynomial R ↦ f.coeff 0) hpoly
  simp only [sq, pow_three, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
    Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at hc10 hc8 hc4 hc0
  norm_num at hc10 hc8 hc4 hc0
  have h2q : 2 * q = 0 := by linear_combination hc10
  have hq : q = 0 := (mul_eq_zero.mp h2q).resolve_left h2
  have h2r : 2 * r = 3 * p + 36 * a := by linear_combination hc8 - q * hq
  have hr2 : r ^ 2 = 3 * p ^ 2 - 24 * a * p := by linear_combination hc4
  have hp0_eq : p ^ 2 * (p + 4 * a) = 0 := by linear_combination -hc0
  rcases mul_eq_zero.mp hp0_eq with hp2 | hp4
  · exfalso
    have hp : p = 0 := eq_zero_of_pow_eq_zero hp2
    have hr2_zero : r ^ 2 = 0 := by rw [hr2, hp]; ring
    have h2r_a : 2 * r = 36 * a := by rw [h2r, hp]; ring
    have hsq : (36 * a) ^ 2 = 0 := by
      calc
        (36 * a) ^ 2 = (2 * r) ^ 2 := by rw [h2r_a]
        _ = 4 * r ^ 2 := by ring
        _ = 0 := by rw [hr2_zero, mul_zero]
    have h36 : (36 : R) ≠ 0 := by
      rw [show (36 : R) = 2 * 2 * 3 * 3 by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3
    exact mul_ne_zero h36 ha (eq_zero_of_pow_eq_zero hsq)
  · have hp : p = -4 * a := by linear_combination hp4
    have hr : r = 12 * a := by
      apply mul_left_cancel₀ h2
      linear_combination h2r + 3 * hp
    exact ⟨hp, hq, hr⟩

/-- Substituting `(A, V) = (s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)` into `(B, C) = (-A + 4 * s ^ 4,
V / s ^ 2)` yields `(A, B, C) = (s ^ 4 - 4 * a, 3 * s ^ 4 + 4 * a, s ^ 4 + 12 * a)` and recovers
`elkiesParamSol a s`. -/
theorem elkiesBaseCoords_recover_paramSol {K : Type*} [Field K] {a s : K} (hs : s ≠ 0) :
    let A := (elkiesCurveBaseCoords a s).1;
    let V := (elkiesCurveBaseCoords a s).2;
    -A + 4 * s ^ 4 = 3 * s ^ 4 + 4 * a ∧
      V / s ^ 2 = s ^ 4 + 12 * a ∧
      elkiesSolOfCoords a s A V = elkiesParamSol a s := by
  simp only [elkiesCurveBaseCoords_fst, elkiesCurveBaseCoords_snd, elkiesSolOfCoords_def,
    elkiesAnsatz_def, elkiesParamSol_def]
  have hC : (s ^ 6 + 12 * a * s ^ 2) / s ^ 2 = s ^ 4 + 12 * a := by field_simp
  have hB : -(s ^ 4 - 4 * a) + 4 * s ^ 4 = 3 * s ^ 4 + 4 * a := by ring
  exact ⟨hB, hC, by rw [hB, hC]⟩

/-! ### Discriminant, Base Point, and Doubling on `elkiesCurve a s` -/

/-- The discriminant of `elkiesCurve a s` is `-65536 * a ^ 2 * s ^ 12 * (4 * a + 27 * s ^ 4)`. -/
theorem elkiesCurve_Δ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).Δ = -65536 * a ^ 2 * s ^ 12 * (4 * a + 27 * s ^ 4) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, elkiesCurve_a₁, elkiesCurve_a₂,
    elkiesCurve_a₃, elkiesCurve_a₄, elkiesCurve_a₆]
  ring

/-- `elkiesCurve a s` is an elliptic curve whenever `a ≠ 0`, `s ≠ 0`, `4 * a + 27 * s ^ 4 ≠ 0`,
and `2 ≠ 0` in `K`. -/
theorem elkiesCurve_isElliptic {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0) :
    (elkiesCurve a s).IsElliptic := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, elkiesCurve_Δ,
    show (-65536 : K) = -(2 ^ 16) by norm_num]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 16 h2))
    (pow_ne_zero 2 ha)) (pow_ne_zero 12 hs)) hΔ

/-- The base point `(s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)` satisfies the equation of
`elkiesCurve a s`. -/
theorem elkiesBasePoint_equation {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).toAffine.Equation
      (elkiesCurveBaseCoords a s).1 (elkiesCurveBaseCoords a s).2 := by
  rw [elkiesCurve_equation_iff]
  simp only [elkiesCurveBaseCoords_fst, elkiesCurveBaseCoords_snd]
  ring

/-- The base point `(s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)` is nonsingular on `elkiesCurve a s`. -/
theorem elkiesBasePoint_nonsingular {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0) :
    (elkiesCurve a s).toAffine.Nonsingular
      (elkiesCurveBaseCoords a s).1 (elkiesCurveBaseCoords a s).2 := by
  have : (elkiesCurve a s).IsElliptic := elkiesCurve_isElliptic ha hs hΔ
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (elkiesBasePoint_equation a s)

/-- The rational base point `P = (s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)` on
`(elkiesCurve a s).toAffine.Point`. -/
@[expose] def elkiesBasePoint {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0) :
    (elkiesCurve a s).toAffine.Point :=
  .some _ _ (elkiesBasePoint_nonsingular ha hs hΔ)

theorem elkiesBasePoint_def {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0) :
    elkiesBasePoint ha hs hΔ = .some _ _ (elkiesBasePoint_nonsingular ha hs hΔ) :=
  rfl

/-- Explicit affine coordinates of `-(2 • P)` on `elkiesCurve a s` and recovery of
`elkiesTwoPSol a s`. -/
theorem elkiesBasePoint_double_coords {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)]
    {a s : K} (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0)
    (hC : s ^ 4 + 12 * a ≠ 0) :
    let x₂ := (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
        768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)
    let y₂ := -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
        (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
          1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)
    ∃ (hns₂ : (elkiesCurve a s).toAffine.Nonsingular x₂ y₂),
      (2 : ℕ) • elkiesBasePoint ha hs hΔ = -(.some x₂ y₂ hns₂) ∧
        elkiesSolOfCoords a s x₂ y₂ = elkiesTwoPSol a s := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  set E := (elkiesCurve a s).toAffine
  set x₀ := (elkiesCurveBaseCoords a s).1
  set y₀ := (elkiesCurveBaseCoords a s).2
  have hdℓ : 2 * s ^ 2 * (s ^ 4 + 12 * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hs)) hC
  have hdx : 4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 4 hs)) (pow_ne_zero 2 hC)
  have hdy : 8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 6 hs)) (pow_ne_zero 3 hC)
  have hy₀_ne : y₀ ≠ E.negY x₀ y₀ := by
    simp only [y₀, E, WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃,
      elkiesCurveBaseCoords_snd]
    intro h
    exact hdℓ (by linear_combination h)
  have h2P_raw : (2 : ℕ) • elkiesBasePoint ha hs hΔ =
      .some _ _ (WeierstrassCurve.Affine.nonsingular_add
        (elkiesBasePoint_nonsingular ha hs hΔ) (elkiesBasePoint_nonsingular ha hs hΔ)
        fun hxy ↦ hy₀_ne hxy.2) := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_ne hy₀_ne
  set ℓ := E.slope x₀ x₀ y₀ y₀
  have hℓ : ℓ = (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a)) := by
    have hy_diff : y₀ - E.negY x₀ y₀ = 2 * s ^ 2 * (s ^ 4 + 12 * a) := by
      simp only [y₀, E, WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃,
        elkiesCurveBaseCoords_snd]
      ring
    simp only [ℓ, E, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₀_ne, hy_diff,
      div_eq_div_iff hdℓ hdℓ]
    simp only [elkiesCurve_a₁, elkiesCurve_a₂, elkiesCurve_a₄, x₀, elkiesCurveBaseCoords_fst]
    ring
  have hx₂ : E.addX x₀ x₀ ℓ =
      (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
        768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by
    simp only [WeierstrassCurve.Affine.addX, E, elkiesCurve_a₁, elkiesCurve_a₂, x₀,
      elkiesCurveBaseCoords_fst, hℓ]
    apply mul_right_cancel₀ hdx
    have hdx_eq : 4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2 = (2 * s ^ 2 * (s ^ 4 + 12 * a)) ^ 2 := by ring
    have hℓ_sq : ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) /
        (2 * s ^ 2 * (s ^ 4 + 12 * a))) ^ 2 * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) =
        (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) ^ 2 := by
      rw [hdx_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdℓ)]
    calc
      (((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) ^ 2 +
          0 * ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) -
          4 * a - (s ^ 4 - 4 * a) - (s ^ 4 - 4 * a)) *
        (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)
      _ = ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) ^ 2 *
            (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) +
            (-4 * a - 2 * (s ^ 4 - 4 * a)) * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by ring
      _ = (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) ^ 2 +
            (-4 * a - 2 * (s ^ 4 - 4 * a)) * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by
          rw [hℓ_sq]
      _ = s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
            768 * a ^ 3 * s ^ 4 + 256 * a ^ 4 := by ring
      _ = ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
            768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) *
          (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := (div_mul_cancel₀ _ hdx).symm
  have hy₂ : E.addY x₀ x₀ y₀ ℓ =
      ((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
        (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
          1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx₂]
    simp only [WeierstrassCurve.Affine.negY, E, elkiesCurve_a₁, elkiesCurve_a₃, x₀, y₀,
      elkiesCurveBaseCoords_fst, elkiesCurveBaseCoords_snd, hℓ]
    apply mul_right_cancel₀ hdy
    have hdy_split : 8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3 =
        (2 * s ^ 2 * (s ^ 4 + 12 * a)) * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by ring
    have hℓ_mul : ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) *
        (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) =
        (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by
      rw [hdy_split, ← mul_assoc, div_mul_cancel₀ _ hdℓ]
    have hx₂_mul : ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
          768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) *
        (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) =
        (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
          768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) * (2 * s ^ 2 * (s ^ 4 + 12 * a)) := by
      rw [hdy_split, mul_comm (2 * s ^ 2 * (s ^ 4 + 12 * a)), ← mul_assoc,
        div_mul_cancel₀ _ hdx]
    have hℓx₂_mul : ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) *
        ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
          768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) *
        (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) =
        (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) *
          (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
            768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) := by
      rw [div_mul_div_comm, ← hdy_split, div_mul_cancel₀ _ hdy]
    calc
      (-(((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) *
          ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
            768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) -
            (s ^ 4 - 4 * a)) +
          (s ^ 6 + 12 * a * s ^ 2)) -
          0 * ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
            768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) - 0) *
        (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)
      _ = -(s ^ 6 + 12 * a * s ^ 2) * (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) -
            (((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) / (2 * s ^ 2 * (s ^ 4 + 12 * a))) *
              ((s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
                768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) *
              (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)) +
            (s ^ 4 - 4 * a) * (((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) /
              (2 * s ^ 2 * (s ^ 4 + 12 * a))) * (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)) := by
          have _ := hx₂_mul; ring
      _ = -(s ^ 6 + 12 * a * s ^ 2) * (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) -
            (3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) *
              (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
                768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) +
            (s ^ 4 - 4 * a) * ((3 * s ^ 8 - 48 * a * s ^ 4 + 16 * a ^ 2) *
              (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) := by
          rw [hℓx₂_mul, hℓ_mul]
      _ = (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
            (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
              1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) := by ring
      _ = (((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
            (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
              1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)) *
          (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3) := (div_mul_cancel₀ _ hdy).symm
  set x₂ := (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
      768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)
  set y₂_pos := ((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
      (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
        1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)
  set y₂ := -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
      (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
        1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)
  have hns₂_pos : E.Nonsingular x₂ y₂_pos :=
    hx₂ ▸ hy₂ ▸ WeierstrassCurve.Affine.nonsingular_add
      (elkiesBasePoint_nonsingular ha hs hΔ) (elkiesBasePoint_nonsingular ha hs hΔ)
      fun hxy ↦ hy₀_ne hxy.2
  have hnegY : E.negY x₂ y₂_pos = y₂ := by
    simp only [E, WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃, y₂_pos, y₂]
    ring
  have hns₂ : E.Nonsingular x₂ y₂ :=
    hnegY ▸ (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂_pos).mpr hns₂_pos
  refine ⟨hns₂, ?_, ?_⟩
  · rw [h2P_raw, WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx₂, by
      simp only [WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃]
      rw [hy₂]
      simp only [y₂_pos, y₂]
      ring⟩
  · have hB_fac : -x₂ + 4 * s ^ 4 =
        ((-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
          (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2)) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) := by
      simp only [x₂]
      apply mul_right_cancel₀ hdx
      rw [add_mul, neg_mul, div_mul_cancel₀ _ hdx, div_mul_cancel₀ _ hdx]
      ring
    have hd8 : 8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 8 hs)) (pow_ne_zero 3 hC)
    have hC_fac : y₂ / s ^ 2 =
        -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
          (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
            1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3) := by
      simp only [y₂]
      rw [div_div, show 8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3 * s ^ 2 =
        8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3 by ring]
    simp only [elkiesSolOfCoords_def, elkiesAnsatz_def, elkiesTwoPSol_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [hC_fac]
      simp only [x₂]
      rw [div_pow, mul_div_assoc', div_div_div_eq]
      have hcomm : (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) ^ 2 *
          (2 * s ^ 3 * -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
            (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
              1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4))) =
          (4 * s ^ 3 * (s ^ 4 + 12 * a) * (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
            (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
              1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * (-(8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3)) := by
        ring
      have hnum : (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
          768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) ^ 2 * (8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3) =
          -((-4 * a + s ^ 4) ^ 2 *
            (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3) ^ 2) *
            (-(8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3)) := by ring
      rw [hnum, hcomm, mul_div_mul_right _ _ (neg_ne_zero.mpr hd8)]
    · dsimp only
      rw [hB_fac, hC_fac]
      simp only [x₂]
      set N₁ := s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
        768 * a ^ 3 * s ^ 4 + 256 * a ^ 4
      set N₂ := (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
        (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
          1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)
      set N₃ := (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
        (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2)
      set D₁ := 4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2
      set D₂ := 8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3
      set D_rhs := (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
          1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) *
        (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) * (-4 * a + s ^ 4) *
        (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3)
      have hD_rel : D_rhs = N₁ * N₂ := by
        simp only [D_rhs, N₁, N₂]; ring
      by_cases hN : N₁ * N₂ = 0
      · have hL0 : s ^ 3 * (N₁ / D₁) * (-N₂ / D₂) = 0 := by
          calc
            s ^ 3 * (N₁ / D₁) * (-N₂ / D₂) = -s ^ 3 * (N₁ * N₂) / (D₁ * D₂) := by
              field_simp
            _ = 0 := by rw [hN, mul_zero, zero_div]
        have hR0 : D_rhs = 0 := hD_rel.trans hN
        rw [hL0, hR0, div_zero, div_zero]
      · have hdenL : s ^ 3 * (N₁ / D₁) * (-N₂ / D₂) ≠ 0 := by
          have hrew : s ^ 3 * (N₁ / D₁) * (-N₂ / D₂) = -(s ^ 3 * (N₁ * N₂)) / (D₁ * D₂) := by
            field_simp
          rw [hrew]
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hs) hN))
            (mul_ne_zero hdx hd8)
        have hdenR : D_rhs ≠ 0 := hD_rel ▸ hN
        rw [div_eq_div_iff hdenL hdenR]
        apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hdx) hd8)
        have hLHS : 2 * a * (N₃ / D₁) ^ 2 * D_rhs * (D₁ ^ 2 * D₂) =
            2 * a * N₃ ^ 2 * D_rhs * D₂ := by
          rw [div_pow, show 2 * a * (N₃ ^ 2 / D₁ ^ 2) * D_rhs * (D₁ ^ 2 * D₂) =
            2 * a * (N₃ ^ 2 / D₁ ^ 2 * D₁ ^ 2) * D_rhs * D₂ by ring,
            div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
        have hRHS : -(4 * (s ^ 4 + 12 * a) * s * (-4 * a + 5 * s ^ 4) ^ 2 *
              (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a) *
            (s ^ 3 * (N₁ / D₁) * (-N₂ / D₂)) * (D₁ ^ 2 * D₂) =
            4 * (s ^ 4 + 12 * a) * s ^ 4 * (-4 * a + 5 * s ^ 4) ^ 2 *
              (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a *
              N₁ * N₂ * D₁ := by
          rw [show -(4 * (s ^ 4 + 12 * a) * s * (-4 * a + 5 * s ^ 4) ^ 2 *
                (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a) *
              (s ^ 3 * (N₁ / D₁) * (-N₂ / D₂)) * (D₁ ^ 2 * D₂) =
              4 * (s ^ 4 + 12 * a) * s ^ 4 * (-4 * a + 5 * s ^ 4) ^ 2 *
                (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a *
                (N₁ / D₁ * D₁) * (N₂ / D₂ * D₂) * D₁ by ring,
            div_mul_cancel₀ _ hdx, div_mul_cancel₀ _ hd8]
        rw [hLHS, hRHS]
        dsimp only [N₁, N₂, N₃, D₁, D₂, D_rhs]
        ring
    · dsimp only
      rw [hB_fac, hC_fac, mul_div_assoc', mul_div_assoc', div_div_div_eq]
      have hnum : s * -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
          (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
            1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2) =
          -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
            (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
              1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * (s * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) := by
        ring
      have hden : (8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3) *
          (2 * ((-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
          (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2))) =
          (4 * s ^ 3 * (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
            (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) * (s ^ 4 + 12 * a)) *
            (s * (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)) := by ring
      rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hs hdx)]

/-! ### Verification of `elkiesParamSol` and `elkiesTwoPSol` -/

/-- Elkies's explicit 2014 parametric triple `elkiesParamSol a s` solves
`x * y * z * (x + y + z) = a` whenever its denominators are nonzero. -/
theorem elkiesParamSol_isEulerThreeSol {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (hs : s ≠ 0) (hA : s ^ 4 - 4 * a ≠ 0) (hB : 3 * s ^ 4 + 4 * a ≠ 0)
    (hC : s ^ 4 + 12 * a ≠ 0) :
    let xyz := elkiesParamSol a s
    IsEulerThreeSol a xyz.1 xyz.2.1 xyz.2.2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hd1 : 2 * s ^ 3 * (s ^ 4 + 12 * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 3 hs)) hC
  have hd2 : s ^ 3 * (s ^ 4 - 4 * a) * (s ^ 4 + 12 * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hs) hA) hC
  have hd3 : 2 * (3 * s ^ 4 + 4 * a) ≠ 0 := mul_ne_zero h2 hB
  simp only [isEulerThreeSol_iff, elkiesParamSol_fst, elkiesParamSol_snd_fst,
    elkiesParamSol_snd_snd]
  rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ hd1 hd2,
    div_add_div _ _ (mul_ne_zero hd1 hd2) hd3, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
      (mul_ne_zero (mul_ne_zero hd1 hd2) hd3))]
  ring

/-- `elkiesParamSol a s` lies in `InElkiesFamily a s` whenever its denominators are nonzero. -/
theorem elkiesParamSol_inElkiesFamily {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (hs : s ≠ 0) (hA : s ^ 4 - 4 * a ≠ 0) (hB : 3 * s ^ 4 + 4 * a ≠ 0)
    (hC : s ^ 4 + 12 * a ≠ 0) :
    let xyz := elkiesParamSol a s
    InElkiesFamily a s xyz.1 xyz.2.1 xyz.2.2 := by
  refine ⟨s ^ 4 - 4 * a, 3 * s ^ 4 + 4 * a, s ^ 4 + 12 * a, hA, hB, hC, ?_,
    elkiesParamSol_isEulerThreeSol hs hA hB hC⟩
  simp only [elkiesParamSol_def, elkiesAnsatz_def]

/-- `elkiesTwoPSol a s` lies in `InElkiesFamily a s` whenever its denominators are nonzero. -/
theorem elkiesTwoPSol_inElkiesFamily {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (hs : s ≠ 0) (hC : s ^ 4 + 12 * a ≠ 0)
    (hp₁ : -4 * a + s ^ 4 ≠ 0)
    (hp₂ : s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3 ≠ 0)
    (hp₃ : -4 * a + 5 * s ^ 4 ≠ 0)
    (hp₄ : 4 * a + 3 * s ^ 4 ≠ 0)
    (hp₅ : s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2 ≠ 0)
    (hp₆ : -16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8 ≠ 0)
    (hp₇ : s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
      1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4 ≠ 0) :
    let xyz := elkiesTwoPSol a s
    InElkiesFamily a s xyz.1 xyz.2.1 xyz.2.2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  set N_A := (-4 * a + s ^ 4) * (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3)
  set N_B := (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2)
  set N_C := -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
    (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 + 1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4))
  set D₄ := 4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2
  set D₈ := 8 * s ^ 8 * (s ^ 4 + 12 * a) ^ 3
  set A₂ := N_A / D₄
  set B₂ := N_B / D₄
  set C₂ := N_C / D₈
  have hd4 : D₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 4 hs)) (pow_ne_zero 2 hC)
  have hd8 : D₈ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 8 hs)) (pow_ne_zero 3 hC)
  have hA₂ : A₂ ≠ 0 := div_ne_zero (mul_ne_zero hp₁ hp₂) hd4
  have hB₂ : B₂ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hp₃ hp₄) hp₅) hd4
  have hC₂ : C₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hp₆ hp₇)) hd8
  have hsol : elkiesTwoPSol a s = elkiesAnsatz a s A₂ B₂ C₂ := by
    simp only [elkiesTwoPSol_def, elkiesAnsatz_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [A₂, C₂, N_A, N_C, D₄, D₈]
      have hdL : 4 * s ^ 3 * (s ^ 4 + 12 * a) * (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
          (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 + 1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) ≠
          0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 hs)) hC) hp₆) hp₇
      have hdR : 2 * s ^ 3 * C₂ ≠ 0 := mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 3 hs)) hC₂
      rw [div_eq_div_iff hdL hdR]
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd4) hd8)
      rw [show ((-4 * a + s ^ 4) *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3) / D₄) ^ 2 *
            (4 * s ^ 3 * (s ^ 4 + 12 * a) * (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * (D₄ ^ 2 * D₈) =
          ((((-4 * a + s ^ 4) *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3)) ^ 2 / D₄ ^ 2) *
            D₄ ^ 2) *
            (4 * s ^ 3 * (s ^ 4 + 12 * a) * (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * D₈ by rw [div_pow]; ring,
        div_mul_cancel₀ _ (pow_ne_zero 2 hd4),
        show -((-4 * a + s ^ 4) ^ 2 *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3) ^ 2) *
            (2 * s ^ 3 * (-((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / D₈)) * (D₄ ^ 2 * D₈) =
          -((-4 * a + s ^ 4) ^ 2 *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3) ^ 2) *
            (2 * s ^ 3) * ((-((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / D₈) * D₈) * D₄ ^ 2 by ring,
        div_mul_cancel₀ _ hd8]
      dsimp only [D₄, D₈]
      ring
    · dsimp only
      have hdL : (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
            1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) *
          (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) * (-4 * a + s ^ 4) *
          (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hp₇ hp₆) hp₁) hp₂
      have hdR : s ^ 3 * A₂ * C₂ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hs) hA₂) hC₂
      rw [div_eq_div_iff hdL hdR]
      dsimp only [A₂, B₂, C₂]
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd4) hd8)
      rw [show -(4 * (s ^ 4 + 12 * a) * s * (-4 * a + 5 * s ^ 4) ^ 2 *
              (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a) *
            (s ^ 3 * (N_A / D₄) * (N_C / D₈)) * (D₄ ^ 2 * D₈) =
          -(4 * (s ^ 4 + 12 * a) * s ^ 4 * (-4 * a + 5 * s ^ 4) ^ 2 *
              (4 * a + 3 * s ^ 4) ^ 2 * (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) ^ 2 * a) *
            (N_A / D₄ * D₄) * (N_C / D₈ * D₈) * D₄ by ring,
        div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd8,
        show 2 * a * (N_B / D₄) ^ 2 *
            ((s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) *
              (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) * (-4 * a + s ^ 4) *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3)) * (D₄ ^ 2 * D₈) =
          2 * a * ((N_B ^ 2 / D₄ ^ 2) * D₄ ^ 2) *
            ((s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4) *
              (-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) * (-4 * a + s ^ 4) *
              (s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3)) * D₈ by
            rw [div_pow]; ring,
        div_mul_cancel₀ _ (pow_ne_zero 2 hd4)]
      dsimp only [N_A, N_B, N_C, D₄, D₈]
      ring
    · dsimp only
      have hdL : 4 * s ^ 3 * (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
          (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) * (s ^ 4 + 12 * a) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero h4 (pow_ne_zero 3 hs)) hp₃) hp₄) hp₅) hC
      have hdR : 2 * B₂ ≠ 0 := mul_ne_zero h2 hB₂
      rw [div_eq_div_iff hdL hdR]
      dsimp only [B₂, C₂]
      apply mul_right_cancel₀ (mul_ne_zero hd4 hd8)
      rw [show -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) *
            (2 * (N_B / D₄)) * (D₄ * D₈) =
          -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
              (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
                1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) * 2 * (N_B / D₄ * D₄) * D₈ by ring,
        div_mul_cancel₀ _ hd4,
        show s * (N_C / D₈) * (4 * s ^ 3 * (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
            (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) * (s ^ 4 + 12 * a)) * (D₄ * D₈) =
          s * (N_C / D₈ * D₈) * (4 * s ^ 3 * (-4 * a + 5 * s ^ 4) * (4 * a + 3 * s ^ 4) *
            (s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2) * (s ^ 4 + 12 * a)) * D₄ by ring,
        div_mul_cancel₀ _ hd8]
      dsimp only [N_B, N_C, D₄, D₈]
      ring
  have heq1 : ElkiesEqOne a s A₂ B₂ C₂ := by
    rw [elkiesEqOne_iff]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hd4) (pow_ne_zero 2 hd8))
    dsimp only [A₂, B₂, C₂]
    have h1 : (N_A / D₄) ^ 3 * (N_B / D₄) * (D₄ ^ 4 * D₈ ^ 2) = N_A ^ 3 * N_B * D₈ ^ 2 := by
      rw [div_pow, div_mul_div_comm, show D₄ ^ 3 * D₄ = D₄ ^ 4 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 4 hd4)]
    have h2' : 4 * a * (N_B / D₄) ^ 3 * (D₄ ^ 4 * D₈ ^ 2) = 4 * a * N_B ^ 3 * D₄ * D₈ ^ 2 := by
      rw [div_pow, show 4 * a * (N_B ^ 3 / D₄ ^ 3) * (D₄ ^ 4 * D₈ ^ 2) =
        4 * a * (N_B ^ 3 / D₄ ^ 3 * D₄ ^ 3) * D₄ * D₈ ^ 2 by ring,
        div_mul_cancel₀ _ (pow_ne_zero 3 hd4)]
    have h3 : s ^ 4 * (N_C / D₈) ^ 2 * (N_A / D₄) * (D₄ ^ 4 * D₈ ^ 2) =
        s ^ 4 * N_C ^ 2 * N_A * D₄ ^ 3 := by
      rw [div_pow, show s ^ 4 * (N_C ^ 2 / D₈ ^ 2) * (N_A / D₄) * (D₄ ^ 4 * D₈ ^ 2) =
        s ^ 4 * (N_C ^ 2 / D₈ ^ 2 * D₈ ^ 2) * (N_A / D₄ * D₄) * D₄ ^ 3 by ring,
        div_mul_cancel₀ _ (pow_ne_zero 2 hd8), div_mul_cancel₀ _ hd4]
    have h4' : 4 * s ^ 8 * (N_C / D₈) ^ 2 * (D₄ ^ 4 * D₈ ^ 2) =
        4 * s ^ 8 * N_C ^ 2 * D₄ ^ 4 := by
      rw [div_pow, show 4 * s ^ 8 * (N_C ^ 2 / D₈ ^ 2) * (D₄ ^ 4 * D₈ ^ 2) =
        4 * s ^ 8 * (N_C ^ 2 / D₈ ^ 2 * D₈ ^ 2) * D₄ ^ 4 by ring,
        div_mul_cancel₀ _ (pow_ne_zero 2 hd8)]
    calc
      ((N_A / D₄) ^ 3 * (N_B / D₄) + 4 * a * (N_B / D₄) ^ 3 +
          s ^ 4 * (N_C / D₈) ^ 2 * (N_A / D₄) - 4 * s ^ 8 * (N_C / D₈) ^ 2) *
        (D₄ ^ 4 * D₈ ^ 2)
      _ = (N_A / D₄) ^ 3 * (N_B / D₄) * (D₄ ^ 4 * D₈ ^ 2) +
            4 * a * (N_B / D₄) ^ 3 * (D₄ ^ 4 * D₈ ^ 2) +
            s ^ 4 * (N_C / D₈) ^ 2 * (N_A / D₄) * (D₄ ^ 4 * D₈ ^ 2) -
            4 * s ^ 8 * (N_C / D₈) ^ 2 * (D₄ ^ 4 * D₈ ^ 2) := by ring
      _ = N_A ^ 3 * N_B * D₈ ^ 2 + 4 * a * N_B ^ 3 * D₄ * D₈ ^ 2 +
            s ^ 4 * N_C ^ 2 * N_A * D₄ ^ 3 - 4 * s ^ 8 * N_C ^ 2 * D₄ ^ 4 := by
          rw [h1, h2', h3, h4']
      _ = 0 := by dsimp only [N_A, N_B, N_C, D₄, D₈]; ring
      _ = 0 * (D₄ ^ 4 * D₈ ^ 2) := (zero_mul _).symm
  have hxyz : IsEulerThreeSol a (elkiesTwoPSol a s).1
      (elkiesTwoPSol a s).2.1 (elkiesTwoPSol a s).2.2 := by
    rw [hsol]
    by_cases ha : a = 0
    · simp only [ha, elkiesAnsatz_snd_fst, zero_mul, zero_div, mul_zero, isEulerThreeSol_iff]
    · exact (elkiesAnsatz_isEulerThreeSol_iff ha hs hA₂ hB₂ hC₂).mpr heq1
  exact ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, hsol, hxyz⟩

/-- The higher-degree `2P` triple `elkiesTwoPSol a s` solves `x * y * z * (x + y + z) = a`
whenever its denominators are nonzero. -/
theorem elkiesTwoPSol_isEulerThreeSol {K : Type*} [Field K] [NeZero (2 : K)] {a s : K}
    (hs : s ≠ 0) (hC : s ^ 4 + 12 * a ≠ 0)
    (hp₁ : -4 * a + s ^ 4 ≠ 0)
    (hp₂ : s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3 ≠ 0)
    (hp₃ : -4 * a + 5 * s ^ 4 ≠ 0)
    (hp₄ : 4 * a + 3 * s ^ 4 ≠ 0)
    (hp₅ : s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2 ≠ 0)
    (hp₆ : -16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8 ≠ 0)
    (hp₇ : s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
      1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4 ≠ 0) :
    let xyz := elkiesTwoPSol a s
    IsEulerThreeSol a xyz.1 xyz.2.1 xyz.2.2 := by
  rcases elkiesTwoPSol_inElkiesFamily hs hC hp₁ hp₂ hp₃ hp₄ hp₅ hp₆ hp₇ with
    ⟨_, _, _, _, _, _, _, h⟩
  exact h

end Papers.arxiv_2209_08157
