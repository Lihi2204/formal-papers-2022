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

public import Papers.arxiv_2209_08157.FourVarDefs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix (Algebraic Derivation): Four-Variable Parametric Solution and `2P`

Formalizes the algebraic and elliptic-curve derivation in the Appendix of Tomita and Couto
(`arXiv:2209.08157v1`):
1. General four-variable ansatz product-sum evaluation, quadratic criterion in `C`, and general
   discriminant factorization.
2. Specialization `(c₁, c₂, c₃, c₄) = (1, 1, 1, 1)`, `(t₁, t₂, t₃, t₄) = (1, 1, 1, 1)`, `B = 1`
   and equivalence with the quartic curve `FourVarQuarticEq`.
3. Birational equivalence between the Weierstrass elliptic curve `E₃ = fourVarCurve a t` and
   `FourVarQuarticEq`, together with the discriminant of `E₃`.
4. Nonsingularity of `P = (-4 t^5 a + 4 t^10 a^2, -16 t^10 a^2 + 16 t^15 a^3 + 8 t^15)`, explicit
   doubling coordinates `2 • P`, and recovery of `fourVarParamSol a t`.

## Main declarations

- `fourVarGenAnsatz_eq`, `fourVarGenAnsatz_isEulerFourSol_iff`, `fourVarGen_discriminant_id`,
  `fourVarAnsatz_isEulerFourSol_iff`: four-variable ansatz identities and quadratic criterion.
- `fourVarQuad_of_fourVarQuartic`, `fourVarQuartic_iff_quad`, `fourVarCurve_equation_iff`,
  `fourVarCurve_Δ`, `fourVarQuartic_of_fourVarCurve`, `fourVarCurve_of_fourVarQuartic`,
  `fourVarQuartic_inv_roundtrip`: quartic reduction and birational equivalence with `E₃`.
- `fourVarBasePoint_equation`, `fourVarBasePoint_nonsingular`, `fourVarBasePoint_double_coords`,
  `fourVarQuarticA_double_basePoint`, `fourVarSolOfCoords_double_basePoint`,
  `fourVarParamSol_inFourVarFamily`, `fourVarParamSol_isEulerFourSol`: group-law doubling `2 • P`
  and verification of the explicit parametric solution.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Appendix (`Extension to
  wxyz(w+x+y+z) = a`, lines 333–401).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

/-! ### Four-Variable Rational Ansatz -/

/-- The general four-variable ansatz `(w, x, y, z)` satisfies the algebraic product-sum identity
from the Appendix. -/
theorem fourVarGenAnsatz_eq {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) {t A B C : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let sol := fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C
    sol.1 * sol.2.1 * sol.2.2.1 * sol.2.2.2 *
      (sol.1 + sol.2.1 + sol.2.2.1 + sol.2.2.2) =
    a * c₁ * t ^ t₁ * c₂ * t ^ t₂ * c₃ * t ^ t₃ * c₄ * t ^ t₄ *
      (a * c₁ * t ^ t₁ + c₂ * B ^ 2 * t ^ t₂ * C +
        c₃ * A ^ 2 * t ^ t₃ * B + c₄ * C ^ 2 * t ^ t₄ * A) /
      (A ^ 2 * B ^ 2 * C ^ 2) := by
  simp only [fourVarGenAnsatz_fst, fourVarGenAnsatz_snd_fst,
    fourVarGenAnsatz_snd_snd_fst, fourVarGenAnsatz_snd_snd_snd]
  field_simp

/-- For nonzero `a, A, B, C`, the general four-variable ansatz solves `wxyz(w + x + y + z) = a` if
and only if the quadratic relation in `C` from the Appendix holds. -/
theorem fourVarGenAnsatz_isEulerFourSol_iff {K : Type*} [Field K]
    {a c₁ c₂ c₃ c₄ : K} (ha : a ≠ 0) (t₁ t₂ t₃ t₄ : ℕ) {t A B C : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let sol := fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C
    IsEulerFourSol a sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ↔
      (c₁ * c₂ * c₃ * c₄ ^ 2 * t ^ (t₁ + t₂ + t₃ + 2 * t₄) * A - A ^ 2 * B ^ 2) * C ^ 2 +
        c₁ * c₂ ^ 2 * c₃ * c₄ * t ^ (t₄ + t₃ + t₁ + 2 * t₂) * B ^ 2 * C +
        a * c₁ ^ 2 * c₂ * c₃ * c₄ * t ^ (t₄ + t₃ + t₂ + 2 * t₁) +
        c₁ * c₂ * c₃ ^ 2 * c₄ * t ^ (t₁ + t₂ + t₄ + 2 * t₃) * A ^ 2 * B = 0 := by
  simp only [isEulerFourSol_iff]
  rw [fourVarGenAnsatz_eq a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ hA hB hC]
  have hden : A ^ 2 * B ^ 2 * C ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  simp only [pow_add, pow_mul]
  exact ⟨fun h ↦ mul_left_cancel₀ ha (by linear_combination h), fun h ↦ by linear_combination a * h⟩

/-- The discriminant with respect to `C` of the general quadratic equation in the Appendix. -/
theorem fourVarGen_discriminant_id {R : Type*} [CommRing R]
    (a c₁ c₂ c₃ c₄ t A B : R) (t₁ t₂ t₃ t₄ : ℕ) :
    let α := c₁ * c₂ * c₃ * c₄ ^ 2 * t ^ (t₁ + t₂ + t₃ + 2 * t₄) * A - A ^ 2 * B ^ 2
    let β := c₁ * c₂ ^ 2 * c₃ * c₄ * t ^ (t₄ + t₃ + t₁ + 2 * t₂) * B ^ 2
    let γ := a * c₁ ^ 2 * c₂ * c₃ * c₄ * t ^ (t₄ + t₃ + t₂ + 2 * t₁) +
      c₁ * c₂ * c₃ ^ 2 * c₄ * t ^ (t₁ + t₂ + t₄ + 2 * t₃) * A ^ 2 * B
    β ^ 2 - 4 * α * γ =
      4 * c₁ * c₂ * c₃ ^ 2 * c₄ * t ^ (t₄ + t₂ + t₁ + 2 * t₃) * B ^ 3 * A ^ 4 -
        4 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 3 * c₄ ^ 3 * B * t ^ (3 * t₄ + 3 * t₃ + 2 * t₂ + 2 * t₁) *
          A ^ 3 +
        4 * a * c₁ ^ 2 * c₂ * c₃ * c₄ * t ^ (t₄ + t₃ + t₂ + 2 * t₁) * B ^ 2 * A ^ 2 -
        4 * a * c₁ ^ 3 * c₂ ^ 2 * c₃ ^ 2 * c₄ ^ 3 * t ^ (3 * t₄ + 2 * t₃ + 2 * t₂ + 3 * t₁) * A +
        c₁ ^ 2 * c₂ ^ 4 * c₃ ^ 2 * c₄ ^ 2 * B ^ 4 * t ^ (2 * t₄ + 2 * t₃ + 4 * t₂ + 2 * t₁) := by
  dsimp only
  simp only [pow_add, pow_mul]
  ring

/-- For nonzero `a, t, A, C`, the specialized four-variable ansatz `(a t / (A C), t / A, A t / C,
C t)` solves `wxyz(w + x + y + z) = a` if and only if
`(t^5 A - A^2) C^2 + t^5 C + (a t^5 + t^5 A^2) = 0`. -/
theorem fourVarAnsatz_isEulerFourSol_iff {K : Type*} [Field K]
    {a t A C : K} (ha : a ≠ 0) (ht : t ≠ 0) (hA : A ≠ 0) (hC : C ≠ 0) :
    IsEulerFourSol a (a * t / (A * C)) (t / A) (A * t / C) (C * t) ↔
      (t ^ 5 * A - A ^ 2) * C ^ 2 + t ^ 5 * C + (a * t ^ 5 + t ^ 5 * A ^ 2) = 0 := by
  have _ := ht
  have h := fourVarGenAnsatz_isEulerFourSol_iff
    (c₁ := 1) (c₂ := 1) (c₃ := 1) (c₄ := 1) ha 1 1 1 1 (t := t) (B := 1) hA one_ne_zero hC
  simp only [fourVarGenAnsatz_fst, fourVarGenAnsatz_snd_fst,
    fourVarGenAnsatz_snd_snd_fst, fourVarGenAnsatz_snd_snd_snd,
    one_mul, mul_one, pow_one, div_one, one_pow] at h
  exact h.trans ⟨fun he ↦ by linear_combination he, fun he ↦ by linear_combination he⟩

/-! ### Quartic Discriminant Condition and Birational Equivalence with `E₃` -/

private lemma fourVarQuad_discriminant_id {R : Type*} [CommRing R] (a t A C : R) :
    4 * (t ^ 5 * A - A ^ 2) *
      ((t ^ 5 * A - A ^ 2) * C ^ 2 + t ^ 5 * C + (a * t ^ 5 + t ^ 5 * A ^ 2)) =
    (2 * (t ^ 5 * A - A ^ 2) * C + t ^ 5) ^ 2 -
      (4 * t ^ 5 * A ^ 4 - 4 * t ^ 10 * A ^ 3 +
        4 * t ^ 5 * a * A ^ 2 - 4 * t ^ 10 * a * A + t ^ 10) := by
  ring

/-- When `(A, v)` lies on `FourVarQuarticEq a t` and `t^5 A - A^2 ≠ 0`, setting
`C = (-t^5 + v) / (2 (t^5 A - A^2))` solves the quadratic equation in `C`. -/
theorem fourVarQuad_of_fourVarQuartic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a t A v : K} (hq : FourVarQuarticEq a t A v) (hcoeff : t ^ 5 * A - A ^ 2 ≠ 0) :
    let C := (-t ^ 5 + v) / (2 * (t ^ 5 * A - A ^ 2))
    (t ^ 5 * A - A ^ 2) * C ^ 2 + t ^ 5 * C + (a * t ^ 5 + t ^ 5 * A ^ 2) = 0 := by
  intro C
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  apply mul_left_cancel₀ (mul_ne_zero h4 hcoeff)
  rw [mul_zero, fourVarQuad_discriminant_id]
  have hC : 2 * (t ^ 5 * A - A ^ 2) * C + t ^ 5 = v := by
    dsimp [C]
    rw [mul_div_cancel₀ _ (mul_ne_zero h2 hcoeff)]
    ring
  rw [hC, (fourVarQuarticEq_iff a t A v).mp hq, sub_self]

/-- Existence of a root `C` to `(t^5 A - A^2) C^2 + t^5 C + (a t^5 + t^5 A^2) = 0` is equivalent
to existence of `v` satisfying `FourVarQuarticEq a t A v`. -/
theorem fourVarQuartic_iff_quad {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a t A : K} (hcoeff : t ^ 5 * A - A ^ 2 ≠ 0) :
    (∃ C : K, (t ^ 5 * A - A ^ 2) * C ^ 2 + t ^ 5 * C + (a * t ^ 5 + t ^ 5 * A ^ 2) = 0) ↔
      ∃ v : K, FourVarQuarticEq a t A v := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨2 * (t ^ 5 * A - A ^ 2) * C + t ^ 5, ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨_, fourVarQuad_of_fourVarQuartic h2 hv hcoeff⟩⟩
  rw [fourVarQuarticEq_iff]
  have hid := fourVarQuad_discriminant_id a t A C
  rw [hC, mul_zero] at hid
  linear_combination -hid

/-- Expanded affine equation of the Weierstrass curve `fourVarCurve a t`. -/
theorem fourVarCurve_equation_iff {R : Type*} [CommRing R] (a t X Y : R) :
    (fourVarCurve a t).toAffine.Equation X Y ↔
      Y ^ 2 - 4 * t ^ 5 * a * Y * X - 8 * t ^ 15 * Y =
        X ^ 3 + (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * X ^ 2 -
          16 * t ^ 15 * X - 64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [fourVarCurve_a₁, fourVarCurve_a₂, fourVarCurve_a₃, fourVarCurve_a₄, fourVarCurve_a₆]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The discriminant of `fourVarCurve a t`. -/
theorem fourVarCurve_Δ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).Δ =
      -4096 * t ^ 35 *
        (64 * a ^ 5 * t ^ 5 + 128 * a ^ 4 * t ^ 15 - 64 * a ^ 4 + 64 * a ^ 3 * t ^ 25 -
          240 * a ^ 3 * t ^ 10 - 48 * a ^ 2 * t ^ 20 + 128 * a ^ 2 * t ^ 5 +
          48 * a * t ^ 15 + 27 * t ^ 25 - 64 * t ^ 10) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, fourVarCurve_a₁, fourVarCurve_a₂,
    fourVarCurve_a₃, fourVarCurve_a₄, fourVarCurve_a₆]
  ring

/-- The explicit birational map `(X, Y) ↦ (fourVarQuarticA a t X Y, fourVarQuarticV a t X Y)`
sends affine solutions `(X, Y)` of `fourVarCurve a t` with `Y ≠ 0` to `FourVarQuarticEq a t`. -/
theorem fourVarQuartic_of_fourVarCurve {K : Type*} [Field K] {a t X Y : K}
    (heq : (fourVarCurve a t).toAffine.Equation X Y) (hY : Y ≠ 0) :
    FourVarQuarticEq a t (fourVarQuarticA a t X Y) (fourVarQuarticV a t X Y) := by
  rw [fourVarCurve_equation_iff] at heq
  have hY2 : Y ^ 2 = 4 * t ^ 5 * a * Y * X + 8 * t ^ 15 * Y +
      X ^ 3 + (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * X ^ 2 -
      16 * t ^ 15 * X - 64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2 := by
    linear_combination heq
  have hY3 : Y ^ 3 = Y * Y ^ 2 := by ring
  have hY4 : Y ^ 4 = (Y ^ 2) ^ 2 := by ring
  rw [fourVarQuarticEq_iff, fourVarQuarticA_def, fourVarQuarticV_def]
  field_simp
  ring_nf
  simp only [hY4, hY3, hY2]
  ring_nf
  simp only [hY2]
  ring

/-- The inverse birational map `(A, v) ↦ (fourVarCurveXOfQuartic a t A v,
fourVarCurveYOfQuartic a t A v)` sends solutions of `FourVarQuarticEq a t` with `A ≠ 0` to
affine points on `fourVarCurve a t`. -/
theorem fourVarCurve_of_fourVarQuartic {K : Type*} [Field K] {a t A v : K}
    (hq : FourVarQuarticEq a t A v) (hA : A ≠ 0) :
    (fourVarCurve a t).toAffine.Equation
      (fourVarCurveXOfQuartic a t A v) (fourVarCurveYOfQuartic a t A v) := by
  rw [fourVarQuarticEq_iff] at hq
  rw [fourVarCurve_equation_iff, fourVarCurveXOfQuartic_def, fourVarCurveYOfQuartic_def]
  field_simp
  ring_nf
  simp only [show v ^ 3 = v * v ^ 2 by ring, hq]
  ring

/-- Composing the forward and inverse birational maps recovers `(X, Y)` on `fourVarCurve a t`
whenever `Y ≠ 0` and `X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2 ≠ 0`. -/
theorem fourVarQuartic_inv_roundtrip {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a t X Y : K} (ht : t ≠ 0)
    (heq : (fourVarCurve a t).toAffine.Equation X Y)
    (hY : Y ≠ 0) (hX : X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2 ≠ 0) :
    let A := fourVarQuarticA a t X Y
    let v := fourVarQuarticV a t X Y
    fourVarCurveXOfQuartic a t A v = X ∧ fourVarCurveYOfQuartic a t A v = Y := by
  rw [fourVarCurve_equation_iff] at heq
  have hY2 : Y ^ 2 = 4 * t ^ 5 * a * Y * X + 8 * t ^ 15 * Y +
      X ^ 3 + (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * X ^ 2 -
      16 * t ^ 15 * X - 64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2 := by
    linear_combination heq
  set A₀ := 2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2)
  have hA₀ : A₀ ≠ 0 := mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 5 ht)) hX
  set V₀ := -64 * a * t ^ 25 * (a * t ^ 5 - 1) +
    16 * t ^ 15 * (2 * a ^ 4 * t ^ 10 - 4 * a ^ 3 * t ^ 5 + 2 * a ^ 2 + t ^ 5) * X -
    12 * a * t ^ 10 * (a * t ^ 5 - 1) * X ^ 2 + t ^ 5 * X ^ 3 -
    8 * t ^ 15 * (2 * a ^ 3 * t ^ 5 - 2 * a ^ 2 + t ^ 5) * Y
  dsimp only
  rw [fourVarCurveXOfQuartic_def, fourVarCurveYOfQuartic_def,
    fourVarQuarticA_def, fourVarQuarticV_def]
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff (pow_ne_zero 2 (div_ne_zero hA₀ hY))]
    apply mul_right_cancel₀ (pow_ne_zero 2 hY)
    have h1 : (V₀ / Y ^ 2) * Y ^ 2 = V₀ := div_mul_cancel₀ _ (pow_ne_zero 2 hY)
    have h2' : (A₀ / Y) * Y ^ 2 = A₀ * Y := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hY]
    have h3 : X * ((A₀ / Y) ^ 2 * Y ^ 2) = X * A₀ ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hY)]
    calc
      -2 * t ^ 5 * (2 * (A₀ / Y) * a * t ^ 5 - t ^ 5 - V₀ / Y ^ 2) * Y ^ 2
      _ = -2 * t ^ 5 * (2 * ((A₀ / Y) * Y ^ 2) * a * t ^ 5 - t ^ 5 * Y ^ 2 -
            (V₀ / Y ^ 2) * Y ^ 2) := by ring
      _ = -2 * t ^ 5 * (2 * (A₀ * Y) * a * t ^ 5 - t ^ 5 * Y ^ 2 - V₀) := by rw [h1, h2']
      _ = X * ((A₀ / Y) ^ 2 * Y ^ 2) := by
            rw [h3]
            dsimp only [A₀, V₀]
            rw [hY2]
            ring
      _ = X * (A₀ / Y) ^ 2 * Y ^ 2 := by ring
  · rw [div_eq_iff (pow_ne_zero 3 (div_ne_zero hA₀ hY))]
    apply mul_right_cancel₀ (pow_ne_zero 3 hY)
    have h1 : (V₀ / Y ^ 2) * Y ^ 3 = V₀ * Y := by
      rw [show Y ^ 3 = Y ^ 2 * Y by ring, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hY)]
    have h2' : (A₀ / Y) * Y ^ 3 = A₀ * Y ^ 2 := by
      rw [show Y ^ 3 = Y * Y ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hY]
    have h3 : (A₀ / Y) ^ 2 * Y ^ 3 = A₀ ^ 2 * Y := by
      rw [div_pow, show Y ^ 3 = Y ^ 2 * Y by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hY)]
    have h4 : Y * ((A₀ / Y) ^ 3 * Y ^ 3) = Y * A₀ ^ 3 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hY)]
    calc
      -4 * t ^ 10 * (2 * (A₀ / Y) ^ 2 * a ^ 2 * t ^ 5 - 2 * (A₀ / Y) ^ 2 * a +
          2 * (A₀ / Y) * a * t ^ 5 - t ^ 5 - V₀ / Y ^ 2) * Y ^ 3
      _ = -4 * t ^ 10 * (2 * ((A₀ / Y) ^ 2 * Y ^ 3) * a ^ 2 * t ^ 5 -
            2 * ((A₀ / Y) ^ 2 * Y ^ 3) * a + 2 * ((A₀ / Y) * Y ^ 3) * a * t ^ 5 -
            t ^ 5 * Y ^ 3 - (V₀ / Y ^ 2) * Y ^ 3) := by ring
      _ = -4 * t ^ 10 * (2 * (A₀ ^ 2 * Y) * a ^ 2 * t ^ 5 - 2 * (A₀ ^ 2 * Y) * a +
            2 * (A₀ * Y ^ 2) * a * t ^ 5 - t ^ 5 * (Y * Y ^ 2) - V₀ * Y) := by
            rw [h1, h2', h3, show Y ^ 3 = Y * Y ^ 2 by ring]
      _ = Y * ((A₀ / Y) ^ 3 * Y ^ 3) := by
            rw [h4]
            dsimp only [A₀, V₀]
            rw [hY2]
            ring_nf
            rw [hY2]
            ring
      _ = Y * (A₀ / Y) ^ 3 * Y ^ 3 := by ring

/-! ### Base Point `P`, Doubling on `E₃`, and Explicit Parametric Solution -/

private def fourVarDoubleX {K : Type*} [Field K] (a t : K) : K :=
  4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
      (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
      (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
      (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) /
    ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 2

private def fourVarDoubleY {K : Type*} [Field K] (a t : K) : K :=
  8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
    (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
      6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
      2 * a ^ 2 * t ^ 5 - t ^ 10) /
    ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 3

/-- The base point `P = (-4 t^5 a + 4 t^10 a^2, -16 t^10 a^2 + 16 t^15 a^3 + 8 t^15)` lies on
`fourVarCurve a t`. -/
theorem fourVarBasePoint_equation {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).toAffine.Equation
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [fourVarCurveBaseCoords_fst, fourVarCurveBaseCoords_snd,
    fourVarCurve_a₁, fourVarCurve_a₂, fourVarCurve_a₃, fourVarCurve_a₄, fourVarCurve_a₆]
  ring

/-- The base point `P` on `fourVarCurve a t` is nonsingular whenever `8 ≠ 0`, `t ≠ 0`, and
`(2 a^3 + 1) t^5 - 2 a^2 ≠ 0`. -/
theorem fourVarBasePoint_nonsingular {K : Type*} [Field K] (h8 : (8 : K) ≠ 0)
    {a t : K} (ht : t ≠ 0) (hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0) :
    (fourVarCurve a t).toAffine.Nonsingular
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨fourVarBasePoint_equation a t, Or.inr fun h ↦ ?_⟩
  simp only [fourVarCurveBaseCoords_fst, fourVarCurveBaseCoords_snd,
    fourVarCurve_a₁, fourVarCurve_a₃] at h
  have hval : 8 * t ^ 10 * ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) = 0 := by
    linear_combination h
  exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 10 ht)) hd hval

/-- Doubling the base point `P` on `fourVarCurve a t` yields the explicit affine coordinates of
`2 • P` from the Appendix. -/
theorem fourVarBasePoint_double_coords {K : Type*} [Field K] [DecidableEq K]
    (h8 : (8 : K) ≠ 0) {a t : K} (ht : t ≠ 0)
    (hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0)
    (hns : (fourVarCurve a t).toAffine.Nonsingular
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2) :
    ∃ hns₂ : (fourVarCurve a t).toAffine.Nonsingular
      (4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
          (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
          (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
          (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) /
        ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 2)
      (8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
        (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
          6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
          2 * a ^ 2 * t ^ 5 - t ^ 10) /
        ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 3),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some _ _ hns =
        WeierstrassCurve.Affine.Point.some _ _ hns₂ := by
  set X₀ := (fourVarCurveBaseCoords a t).1
  set Y₀ := (fourVarCurveBaseCoords a t).2
  have hY_diff : Y₀ - (fourVarCurve a t).toAffine.negY X₀ Y₀ =
      8 * t ^ 10 * ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) := by
    simp only [WeierstrassCurve.Affine.negY, X₀, Y₀, fourVarCurveBaseCoords_fst,
      fourVarCurveBaseCoords_snd, fourVarCurve_a₁, fourVarCurve_a₃]
    ring
  have hY_ne : Y₀ ≠ (fourVarCurve a t).toAffine.negY X₀ Y₀ := fun h ↦
    mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 10 ht)) hd (hY_diff ▸ sub_eq_zero.mpr h)
  have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some _ _ hns =
      WeierstrassCurve.Affine.Point.some _ _
        (WeierstrassCurve.Affine.nonsingular_add hns hns fun hxy ↦ hY_ne hxy.right) := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY_ne]
  have h8t : 8 * t ^ 10 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 10 ht)
  have hden1 : Y₀ - (fourVarCurve a t).toAffine.negY X₀ Y₀ ≠ 0 :=
    hY_diff ▸ mul_ne_zero h8t hd
  have hslope : (fourVarCurve a t).toAffine.slope X₀ X₀ Y₀ Y₀ =
      2 * (5 * t ^ 10 * a ^ 4 - 6 * t ^ 5 * a ^ 3 + 2 * t ^ 10 * a + a ^ 2 - t ^ 5) /
        ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY_ne, div_eq_div_iff hden1 hd, hY_diff]
    simp only [X₀, Y₀, fourVarCurveBaseCoords_fst, fourVarCurveBaseCoords_snd,
      fourVarCurve_a₁, fourVarCurve_a₂, fourVarCurve_a₄]
    ring
  have hX : (fourVarCurve a t).toAffine.addX X₀ X₀
      ((fourVarCurve a t).toAffine.slope X₀ X₀ Y₀ Y₀) = fourVarDoubleX a t := by
    simp only [WeierstrassCurve.Affine.addX, fourVarDoubleX]; rw [hslope]
    simp only [X₀, fourVarCurveBaseCoords_fst, fourVarCurve_a₁, fourVarCurve_a₂]
    set D := (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2
    set S := 2 * (5 * t ^ 10 * a ^ 4 - 6 * t ^ 5 * a ^ 3 + 2 * t ^ 10 * a + a ^ 2 - t ^ 5)
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hd
    apply mul_right_cancel₀ hD2
    have h1 : (S / D) ^ 2 * D ^ 2 = S ^ 2 := by rw [div_pow, div_mul_cancel₀ _ hD2]
    have h2' : -4 * t ^ 5 * a * (S / D) * D ^ 2 = -4 * t ^ 5 * a * S * D := by
      rw [show -4 * t ^ 5 * a * (S / D) * D ^ 2 = (-4 * t ^ 5 * a * D) * ((S / D) * D) by ring,
        div_mul_cancel₀ _ hd]
      ring
    calc
      ((S / D) ^ 2 + -4 * t ^ 5 * a * (S / D) - (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) -
          (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) - (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)) *
        D ^ 2
      _ = (S / D) ^ 2 * D ^ 2 + -4 * t ^ 5 * a * (S / D) * D ^ 2 -
            (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * D ^ 2 -
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * D ^ 2 -
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * D ^ 2 := by ring
      _ = S ^ 2 + -4 * t ^ 5 * a * S * D -
            (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * D ^ 2 -
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * D ^ 2 -
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * D ^ 2 := by rw [h1, h2']
      _ = 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
            (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
            (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
            (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) := by dsimp only [S, D]; ring
      _ = (4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
            (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
            (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
            (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) / D ^ 2) * D ^ 2 :=
          (div_mul_cancel₀ _ hD2).symm
  have hY : (fourVarCurve a t).toAffine.addY X₀ X₀ Y₀
      ((fourVarCurve a t).toAffine.slope X₀ X₀ Y₀ Y₀) = fourVarDoubleY a t := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, fourVarDoubleY]
    rw [hX, hslope]
    simp only [X₀, Y₀, fourVarCurveBaseCoords_fst, fourVarCurveBaseCoords_snd,
      fourVarCurve_a₁, fourVarCurve_a₃, fourVarDoubleX]
    set D := (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2
    set S := 2 * (5 * t ^ 10 * a ^ 4 - 6 * t ^ 5 * a ^ 3 + 2 * t ^ 10 * a + a ^ 2 - t ^ 5)
    set NX := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
      (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
      (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
      (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4)
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hd
    apply mul_right_cancel₀ hD3
    have h1 : (S / D) * (NX / D ^ 2) * D ^ 3 = S * NX := by
      rw [div_mul_div_comm, ← pow_succ', div_mul_cancel₀ _ hD3]
    have h2' : (S / D) * D ^ 3 = S * D ^ 2 := by
      rw [show D ^ 3 = D * D ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hd]
    have h3 : (NX / D ^ 2) * D ^ 3 = NX * D := by
      rw [show D ^ 3 = D ^ 2 * D by ring, ← mul_assoc, div_mul_cancel₀ _ hD2]
    calc
      (-(S / D * (NX / D ^ 2 - (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)) +
          (-16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15)) -
        -4 * t ^ 5 * a * (NX / D ^ 2) - -8 * t ^ 15) * D ^ 3
      _ = -(-16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15) * D ^ 3 -
            (S / D) * (NX / D ^ 2) * D ^ 3 +
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * ((S / D) * D ^ 3) +
            4 * t ^ 5 * a * ((NX / D ^ 2) * D ^ 3) + 8 * t ^ 15 * D ^ 3 := by ring
      _ = -(-16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15) * D ^ 3 -
            S * NX +
            (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2) * (S * D ^ 2) +
            4 * t ^ 5 * a * (NX * D) + 8 * t ^ 15 * D ^ 3 := by rw [h1, h2', h3]
      _ = 8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
            (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
              6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
              2 * a ^ 2 * t ^ 5 - t ^ 10) := by dsimp only [NX, S, D]; ring
      _ = (8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
            (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
              6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
              2 * a ^ 2 * t ^ 5 - t ^ 10) / D ^ 3) * D ^ 3 :=
          (div_mul_cancel₀ _ hD3).symm
  have hns₂ : (fourVarCurve a t).toAffine.Nonsingular
      (fourVarDoubleX a t) (fourVarDoubleY a t) := by
    rw [← hX, ← hY]
    exact WeierstrassCurve.Affine.nonsingular_add hns hns fun hxy ↦ hY_ne hxy.right
  refine ⟨hns₂, h2P.trans ?_⟩
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hX, hY⟩

/-- Applying the birational map `fourVarQuarticA` to `2 • P` recovers
`A = -t^5 (-2 a^2 + 2 t^5 a^3 + t^5) / (t^10 a^4 - 2 t^5 a^3 - t^5 + a^2)`. -/
theorem fourVarQuarticA_double_basePoint {K : Type*} [Field K] (h8 : (8 : K) ≠ 0) {a t : K}
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hfac : 3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 +
      6 * a ^ 5 * t ^ 20 - 6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 +
      2 * a ^ 2 * t ^ 20 + 2 * a ^ 2 * t ^ 5 - t ^ 10 ≠ 0)
    (hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0) :
    let X₂ := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
        (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
        (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
        (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) /
      ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 2
    let Y₂ := 8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
      (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
        6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
        2 * a ^ 2 * t ^ 5 - t ^ 10) /
      ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 3
    fourVarQuarticA a t X₂ Y₂ =
      -t ^ 5 * (-2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5) /
        (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2) := by
  dsimp only; rw [fourVarQuarticA_def]
  have hq₁' : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5 ≠ 0 :=
    fun h ↦ hq₁ (by linear_combination h)
  set D := (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2
  set NX := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
    (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
    (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
    (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4)
  set NY := 8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
    (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
      6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
      2 * a ^ 2 * t ^ 5 - t ^ 10)
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hY₂ : NY / D ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero h8 hq₁') hfac) hD3
  rw [div_eq_div_iff hY₂ hq₁]
  apply mul_right_cancel₀ hD3
  have h1 : (NX / D ^ 2) * D ^ 3 = NX * D := by
    rw [show D ^ 3 = D ^ 2 * D by ring, ← mul_assoc, div_mul_cancel₀ _ hD2]
  have h2' : (NY / D ^ 3) * D ^ 3 = NY := div_mul_cancel₀ _ hD3
  calc
    2 * t ^ 5 * (NX / D ^ 2 + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) *
        (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2) * D ^ 3
    _ = 2 * t ^ 5 * ((NX / D ^ 2) * D ^ 3 + (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * D ^ 3) *
          (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2) := by ring
    _ = 2 * t ^ 5 * (NX * D + (4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) * D ^ 3) *
          (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2) := by rw [h1]
    _ = -t ^ 5 * (-2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5) * NY := by
          dsimp only [NX, NY, D]; ring
    _ = -t ^ 5 * (-2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5) * ((NY / D ^ 3) * D ^ 3) := by rw [h2']
    _ = -t ^ 5 * (-2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5) * (NY / D ^ 3) * D ^ 3 := by ring

private lemma fourVarQuarticV_double_basePoint {K : Type*} [Field K] (h8 : (8 : K) ≠ 0) {a t : K}
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hfac : 3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 +
      6 * a ^ 5 * t ^ 20 - 6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 +
      2 * a ^ 2 * t ^ 20 + 2 * a ^ 2 * t ^ 5 - t ^ 10 ≠ 0)
    (hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0) :
    fourVarQuarticV a t (fourVarDoubleX a t) (fourVarDoubleY a t) =
      -t ^ 5 * (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 +
        6 * a ^ 5 * t ^ 20 - 6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 +
        2 * a ^ 2 * t ^ 20 + 2 * a ^ 2 * t ^ 5 - t ^ 10) /
      (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2) ^ 2 := by
  simp only [fourVarDoubleX, fourVarDoubleY, fourVarQuarticV_def]
  have hq₁' : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5 ≠ 0 :=
    fun h ↦ hq₁ (by linear_combination h)
  set u := t ^ 5
  have ht10 : t ^ 10 = u ^ 2 := by dsimp only [u]; ring
  have ht15 : t ^ 15 = u ^ 3 := by dsimp only [u]; ring
  have ht20 : t ^ 20 = u ^ 4 := by dsimp only [u]; ring
  have ht25 : t ^ 25 = u ^ 5 := by dsimp only [u]; ring
  simp only [ht10, ht15, ht20, ht25] at hq₁ hq₁' hfac ⊢
  set D := (2 * a ^ 3 + 1) * u - 2 * a ^ 2
  set F := 3 * a ^ 8 * u ^ 4 - 8 * a ^ 7 * u ^ 3 + 6 * a ^ 6 * u ^ 2 +
    6 * a ^ 5 * u ^ 4 - 6 * a ^ 4 * u ^ 3 - a ^ 4 - 2 * a ^ 3 * u ^ 2 +
    2 * a ^ 2 * u ^ 4 + 2 * a ^ 2 * u - u ^ 2
  set q₁ := u ^ 2 * a ^ 4 - 2 * u * a ^ 3 - u + a ^ 2
  set NX := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * u ^ 4 +
    (-2 * a ^ 4 - a - 4 * a ^ 7) * u ^ 3 +
    (1 + 6 * a ^ 6 + 6 * a ^ 3) * u ^ 2 +
    (-2 * a ^ 2 - 4 * a ^ 5) * u + a ^ 4)
  set NY := 8 * (u ^ 2 * a ^ 4 - 2 * u * a ^ 3 + a ^ 2 - u) * F
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hD6 : D ^ 6 ≠ 0 := pow_ne_zero 6 hd
  have hNY : NY ≠ 0 := mul_ne_zero (mul_ne_zero h8 hq₁') hfac
  have hY₂ : NY / D ^ 3 ≠ 0 := div_ne_zero hNY hD3
  rw [div_eq_div_iff (pow_ne_zero 2 hY₂) (pow_ne_zero 2 hq₁)]
  apply mul_right_cancel₀ hD6
  have hx1 : (NX / D ^ 2) * D ^ 6 = NX * D ^ 4 := by
    rw [show D ^ 6 = D ^ 2 * D ^ 4 by ring, ← mul_assoc, div_mul_cancel₀ _ hD2]
  have hx2 : (NX / D ^ 2) ^ 2 * D ^ 6 = NX ^ 2 * D ^ 2 := by
    rw [div_pow, show D ^ 6 = (D ^ 2) ^ 2 * D ^ 2 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hD2)]
  have hx3 : (NX / D ^ 2) ^ 3 * D ^ 6 = NX ^ 3 := by
    rw [div_pow, show (D ^ 2) ^ 3 = D ^ 6 by ring, div_mul_cancel₀ _ hD6]
  have hy1 : (NY / D ^ 3) * D ^ 6 = NY * D ^ 3 := by
    rw [show D ^ 6 = D ^ 3 * D ^ 3 by ring, ← mul_assoc, div_mul_cancel₀ _ hD3]
  have hy2 : (NY / D ^ 3) ^ 2 * D ^ 6 = NY ^ 2 := by
    rw [div_pow, show (D ^ 3) ^ 2 = D ^ 6 by ring, div_mul_cancel₀ _ hD6]
  calc
    (-64 * a * u ^ 5 * (a * u - 1) +
        16 * u ^ 3 * (2 * a ^ 4 * u ^ 2 - 4 * a ^ 3 * u + 2 * a ^ 2 + u) * (NX / D ^ 2) -
        12 * a * u ^ 2 * (a * u - 1) * (NX / D ^ 2) ^ 2 + u * (NX / D ^ 2) ^ 3 -
        8 * u ^ 3 * (2 * a ^ 3 * u - 2 * a ^ 2 + u) * (NY / D ^ 3)) * q₁ ^ 2 * D ^ 6
    _ = (-64 * a * u ^ 5 * (a * u - 1) * D ^ 6 +
          16 * u ^ 3 * (2 * a ^ 4 * u ^ 2 - 4 * a ^ 3 * u + 2 * a ^ 2 + u) *
            ((NX / D ^ 2) * D ^ 6) -
          12 * a * u ^ 2 * (a * u - 1) * ((NX / D ^ 2) ^ 2 * D ^ 6) +
          u * ((NX / D ^ 2) ^ 3 * D ^ 6) -
          8 * u ^ 3 * (2 * a ^ 3 * u - 2 * a ^ 2 + u) * ((NY / D ^ 3) * D ^ 6)) *
        q₁ ^ 2 := by ring
    _ = (-64 * a * u ^ 5 * (a * u - 1) * D ^ 6 +
          16 * u ^ 3 * (2 * a ^ 4 * u ^ 2 - 4 * a ^ 3 * u + 2 * a ^ 2 + u) * (NX * D ^ 4) -
          12 * a * u ^ 2 * (a * u - 1) * (NX ^ 2 * D ^ 2) + u * NX ^ 3 -
          8 * u ^ 3 * (2 * a ^ 3 * u - 2 * a ^ 2 + u) * (NY * D ^ 3)) * q₁ ^ 2 := by
          rw [hx1, hx2, hx3, hy1]
    _ = -u * F * NY ^ 2 := by dsimp only [NX, NY, D, F, q₁]; ring
    _ = -u * F * ((NY / D ^ 3) ^ 2 * D ^ 6) := by rw [hy2]
    _ = -u * F * (NY / D ^ 3) ^ 2 * D ^ 6 := by ring

private lemma fourVarParamSol_eq_ansatz {K : Type*} [Field K] {a t : K}
    (ht : t ≠ 0)
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hq₂ : -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5 ≠ 0)
    (hq₃ : t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3 ≠ 0) :
    let q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
    let q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
    let q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
    fourVarParamSol a t = fourVarAnsatz a t (-t ^ 5 * q₂ / q₁) (q₃ / (t ^ 10 * a ^ 2 - 1)) := by
  dsimp only
  have hta_fac : (t ^ 5 * a + 1) * (t ^ 5 * a - 1) = t ^ 10 * a ^ 2 - 1 := by ring
  set q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
  set q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
  set q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
  set d := t ^ 10 * a ^ 2 - 1
  set A := -t ^ 5 * q₂ / q₁
  set C := q₃ / d
  rw [fourVarParamSol_def, fourVarAnsatz_def]
  dsimp only
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A, C]
    rw [div_mul_div_comm, div_div_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ht) hq₂) hq₃)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 ht)) hq₂) hq₃)]
    ring
  · dsimp only [A]
    rw [div_div_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 ht) hq₂)
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 ht)) hq₂)]
    ring
  · dsimp only [A, C]
    rw [div_mul_eq_mul_div, div_div_div_eq,
      div_eq_div_iff (mul_ne_zero hq₁ hq₃) (mul_ne_zero hq₁ hq₃)]
    ring
  · dsimp only [C]
    rw [hta_fac, div_mul_eq_mul_div]

/-- Evaluating `fourVarSolOfCoords` at `2 • P` yields the explicit parametric solution
`fourVarParamSol a t`. -/
theorem fourVarSolOfCoords_double_basePoint {K : Type*} [Field K] (h8 : (8 : K) ≠ 0) {a t : K}
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hq₂ : -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5 ≠ 0)
    (hq₃ : t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3 ≠ 0)
    (hta : t ^ 10 * a ^ 2 - 1 ≠ 0)
    (hfac : 3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 +
      6 * a ^ 5 * t ^ 20 - 6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 +
      2 * a ^ 2 * t ^ 20 + 2 * a ^ 2 * t ^ 5 - t ^ 10 ≠ 0)
    (hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0) :
    let X₂ := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
        (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
        (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
        (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) /
      ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 2
    let Y₂ := 8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
      (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
        6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
        2 * a ^ 2 * t ^ 5 - t ^ 10) /
      ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 3
    fourVarSolOfCoords a t X₂ Y₂ = fourVarParamSol a t := by
  dsimp only
  have hv_eq := fourVarQuarticV_double_basePoint h8 hq₁ hfac hd
  dsimp only [fourVarDoubleX, fourVarDoubleY] at hv_eq
  rw [fourVarSolOfCoords_def, fourVarQuarticA_double_basePoint h8 hq₁ hfac hd, hv_eq,
    fourVarParamSol_eq_ansatz ht hq₁ hq₂ hq₃]
  dsimp only
  congr 1
  have h2 : (2 : K) ≠ 0 := fun h ↦ h8 (by linear_combination (4 : K) * h)
  set F := 3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 +
    6 * a ^ 5 * t ^ 20 - 6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 +
    2 * a ^ 2 * t ^ 20 + 2 * a ^ 2 * t ^ 5 - t ^ 10
  set q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
  set q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
  set q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
  set d := t ^ 10 * a ^ 2 - 1
  set A := -t ^ 5 * q₂ / q₁
  have hq₁2 : q₁ ^ 2 ≠ 0 := pow_ne_zero 2 hq₁
  have hcoeff : t ^ 5 * A - A ^ 2 ≠ 0 := by
    have hcoeff_eq : t ^ 5 * A - A ^ 2 = -t ^ 10 * q₂ * a ^ 2 * d / q₁ ^ 2 := by
      apply mul_right_cancel₀ hq₁2
      have hA1 : (t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 = t ^ 5 * (-t ^ 5 * q₂) * q₁ := by
        rw [show (t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 =
          (t ^ 5 * q₁) * ((-t ^ 5 * q₂ / q₁) * q₁) by ring, div_mul_cancel₀ _ hq₁]
        ring
      have hA2 : ((-t ^ 5 * q₂ / q₁) ^ 2) * q₁ ^ 2 = (-t ^ 5 * q₂) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ hq₁2]
      calc
        (t ^ 5 * A - A ^ 2) * q₁ ^ 2
        _ = (t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 - ((-t ^ 5 * q₂ / q₁) ^ 2) * q₁ ^ 2 := by
              dsimp only [A]; ring
        _ = t ^ 5 * (-t ^ 5 * q₂) * q₁ - (-t ^ 5 * q₂) ^ 2 := by rw [hA1, hA2]
        _ = -t ^ 10 * q₂ * a ^ 2 * d := by dsimp only [q₁, q₂, d]; ring
        _ = (-t ^ 10 * q₂ * a ^ 2 * d / q₁ ^ 2) * q₁ ^ 2 := (div_mul_cancel₀ _ hq₁2).symm
    rw [hcoeff_eq]
    exact div_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 10 ht)) hq₂)
          (pow_ne_zero 2 ha))
        hta)
      hq₁2
  rw [div_eq_div_iff (mul_ne_zero h2 hcoeff) hta]
  apply mul_right_cancel₀ hq₁2
  have hV_mul : (-t ^ 5 * F / q₁ ^ 2) * q₁ ^ 2 = -t ^ 5 * F := div_mul_cancel₀ _ hq₁2
  have hA1_mul : (t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 = t ^ 5 * (-t ^ 5 * q₂) * q₁ := by
    rw [show (t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 =
      (t ^ 5 * q₁) * ((-t ^ 5 * q₂ / q₁) * q₁) by ring, div_mul_cancel₀ _ hq₁]
    ring
  have hA2_mul : ((-t ^ 5 * q₂ / q₁) ^ 2) * q₁ ^ 2 = (-t ^ 5 * q₂) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ hq₁2]
  calc
    (-t ^ 5 + -t ^ 5 * F / q₁ ^ 2) * d * q₁ ^ 2
    _ = (-t ^ 5 * q₁ ^ 2 + (-t ^ 5 * F / q₁ ^ 2) * q₁ ^ 2) * d := by ring
    _ = (-t ^ 5 * q₁ ^ 2 + -t ^ 5 * F) * d := by rw [hV_mul]
    _ = q₃ * (2 * (t ^ 5 * (-t ^ 5 * q₂) * q₁ - (-t ^ 5 * q₂) ^ 2)) := by
          dsimp only [F, q₁, q₂, q₃, d]; ring
    _ = q₃ * (2 * ((t ^ 5 * (-t ^ 5 * q₂ / q₁)) * q₁ ^ 2 -
          ((-t ^ 5 * q₂ / q₁) ^ 2) * q₁ ^ 2)) := by rw [hA1_mul, hA2_mul]
    _ = q₃ * (2 * (t ^ 5 * A - A ^ 2)) * q₁ ^ 2 := by dsimp only [A]; ring

/-- The explicit parametric quadruple `fourVarParamSol a t` belongs to `InFourVarFamily a t` with
`A = -t^5 (-2 a^2 + 2 t^5 a^3 + t^5) / (t^10 a^4 - 2 t^5 a^3 - t^5 + a^2)` and
`C = (t^10 + a - 2 t^5 a^2 + t^10 a^3) / (t^10 a^2 - 1)`. -/
theorem fourVarParamSol_inFourVarFamily {K : Type*} [Field K] {a t : K}
    (ht : t ≠ 0)
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hq₂ : -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5 ≠ 0)
    (hq₃ : t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3 ≠ 0)
    (hta : t ^ 10 * a ^ 2 - 1 ≠ 0) :
    let sol := fourVarParamSol a t
    InFourVarFamily a t sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 := by
  set q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
  set q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
  set q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
  set d := t ^ 10 * a ^ 2 - 1
  have hA : -t ^ 5 * q₂ / q₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 ht)) hq₂) hq₁
  have hC : q₃ / d ≠ 0 := div_ne_zero hq₃ hta
  set A := -t ^ 5 * q₂ / q₁
  set C := q₃ / d
  have hsol : fourVarParamSol a t = fourVarAnsatz a t A C :=
    fourVarParamSol_eq_ansatz ht hq₁ hq₂ hq₃
  refine ⟨A, C, hA, hC, hsol, ?_⟩
  by_cases ha : a = 0
  · subst ha; rw [fourVarParamSol_def]; simp [isEulerFourSol_iff]
  · rw [hsol]
    have hquad : (t ^ 5 * A - A ^ 2) * C ^ 2 + t ^ 5 * C + (a * t ^ 5 + t ^ 5 * A ^ 2) = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hta))
      rw [zero_mul]
      dsimp only [A, C]
      rw [div_pow, div_pow]
      have hA2_mul : ((-t ^ 5 * q₂) ^ 2 / q₁ ^ 2) * (q₁ ^ 2 * d ^ 2) =
          (-t ^ 5 * q₂) ^ 2 * d ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hq₁)]
      have hC_mul : (q₃ / d) * (q₁ ^ 2 * d ^ 2) = q₃ * q₁ ^ 2 * d := by
        rw [show q₁ ^ 2 * d ^ 2 = d * (q₁ ^ 2 * d) by ring, ← mul_assoc,
          div_mul_cancel₀ _ hta]
        ring
      have hA2C2_mul :
          ((-t ^ 5 * q₂) ^ 2 / q₁ ^ 2) * (q₃ ^ 2 / d ^ 2) * (q₁ ^ 2 * d ^ 2) =
            (-t ^ 5 * q₂) ^ 2 * q₃ ^ 2 := by
        rw [div_mul_div_comm,
          div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hta))]
      have hAC2_mul :
          (-t ^ 5 * q₂ / q₁) * (q₃ ^ 2 / d ^ 2) * (q₁ ^ 2 * d ^ 2) =
            -t ^ 5 * q₂ * q₁ * q₃ ^ 2 := by
        rw [div_mul_div_comm, show q₁ ^ 2 * d ^ 2 = (q₁ * d ^ 2) * q₁ by ring, ← mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hq₁ (pow_ne_zero 2 hta))]
        ring
      calc
        ((t ^ 5 * (-t ^ 5 * q₂ / q₁) - (-t ^ 5 * q₂) ^ 2 / q₁ ^ 2) * (q₃ ^ 2 / d ^ 2) +
            t ^ 5 * (q₃ / d) + (a * t ^ 5 + t ^ 5 * ((-t ^ 5 * q₂) ^ 2 / q₁ ^ 2))) *
          (q₁ ^ 2 * d ^ 2)
        _ = t ^ 5 * ((-t ^ 5 * q₂ / q₁) * (q₃ ^ 2 / d ^ 2) * (q₁ ^ 2 * d ^ 2)) -
              ((-t ^ 5 * q₂) ^ 2 / q₁ ^ 2) * (q₃ ^ 2 / d ^ 2) * (q₁ ^ 2 * d ^ 2) +
              t ^ 5 * ((q₃ / d) * (q₁ ^ 2 * d ^ 2)) +
              a * t ^ 5 * (q₁ ^ 2 * d ^ 2) +
              t ^ 5 * (((-t ^ 5 * q₂) ^ 2 / q₁ ^ 2) * (q₁ ^ 2 * d ^ 2)) := by ring
        _ = t ^ 5 * (-t ^ 5 * q₂ * q₁ * q₃ ^ 2) - (-t ^ 5 * q₂) ^ 2 * q₃ ^ 2 +
              t ^ 5 * (q₃ * q₁ ^ 2 * d) + a * t ^ 5 * (q₁ ^ 2 * d ^ 2) +
              t ^ 5 * ((-t ^ 5 * q₂) ^ 2 * d ^ 2) := by
            rw [hAC2_mul, hA2C2_mul, hC_mul, hA2_mul]
        _ = 0 := by dsimp only [q₁, q₂, q₃, d]; ring
    exact (fourVarAnsatz_isEulerFourSol_iff ha ht hA hC).mpr hquad

/-- The explicit parametric quadruple `fourVarParamSol a t` satisfies `wxyz(w + x + y + z) = a`
whenever its denominators are nonzero. -/
theorem fourVarParamSol_isEulerFourSol {K : Type*} [Field K] {a t : K}
    (ht : t ≠ 0)
    (hq₁ : t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2 ≠ 0)
    (hq₂ : -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5 ≠ 0)
    (hq₃ : t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3 ≠ 0)
    (hta : t ^ 10 * a ^ 2 - 1 ≠ 0) :
    let sol := fourVarParamSol a t
    IsEulerFourSol a sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 :=
  (fourVarParamSol_inFourVarFamily ht hq₁ hq₂ hq₃ hta).choose_spec.choose_spec.2.2.2

end Papers.arxiv_2209_08157
