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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Core Four-Variable Definitions for `wxyz(w + x + y + z) = a`

Defines the four-variable Diophantine equation `w * x * y * z * (w + x + y + z) = a`, the
rational ansatzes and explicit parametric solution from the Appendix, and the associated quartic
curve, Weierstrass elliptic curve, and birational coordinate maps.

## Main declarations

- `IsEulerFourSol`: four-variable solution predicate.
- `fourVarGenAnsatz`, `fourVarAnsatz`, `InFourVarFamily`, `fourVarParamSol`,
  `FourVarQuarticEq`, `fourVarCurve`, `fourVarCurveBaseCoords`, `fourVarQuarticA`,
  `fourVarQuarticV`, `fourVarCurveXOfQuartic`, `fourVarCurveYOfQuartic`, `fourVarSolOfCoords`:
  definitions for the four-variable extension.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Appendix.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2209_08157

/-- A quadruple `(w, x, y, z)` in a commutative ring `R` satisfies the four-variable equation
`w * x * y * z * (w + x + y + z) = a`. -/
def IsEulerFourSol {R : Type*} [CommRing R] (a w x y z : R) : Prop :=
  w * x * y * z * (w + x + y + z) = a

@[simp]
theorem isEulerFourSol_iff {R : Type*} [CommRing R] (a w x y z : R) :
    IsEulerFourSol a w x y z ↔ w * x * y * z * (w + x + y + z) = a :=
  Iff.rfl

/-- The general four-variable rational ansatz `(w, x, y, z)` in the Appendix. -/
def fourVarGenAnsatz {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) : K × K × K × K :=
  (a * c₁ * t ^ t₁ / (A * B * C),
    c₂ * B * t ^ t₂ / A,
    c₃ * A * t ^ t₃ / C,
    c₄ * C * t ^ t₄ / B)

theorem fourVarGenAnsatz_def {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) :
    fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C =
      (a * c₁ * t ^ t₁ / (A * B * C),
        c₂ * B * t ^ t₂ / A,
        c₃ * A * t ^ t₃ / C,
        c₄ * C * t ^ t₄ / B) :=
  rfl

@[simp]
theorem fourVarGenAnsatz_fst {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) :
    (fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C).1 = a * c₁ * t ^ t₁ / (A * B * C) :=
  rfl

@[simp]
theorem fourVarGenAnsatz_snd_fst {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) :
    (fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C).2.1 = c₂ * B * t ^ t₂ / A :=
  rfl

@[simp]
theorem fourVarGenAnsatz_snd_snd_fst {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) :
    (fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C).2.2.1 = c₃ * A * t ^ t₃ / C :=
  rfl

@[simp]
theorem fourVarGenAnsatz_snd_snd_snd {K : Type*} [Field K]
    (a c₁ c₂ c₃ c₄ : K) (t₁ t₂ t₃ t₄ : ℕ) (t A B C : K) :
    (fourVarGenAnsatz a c₁ c₂ c₃ c₄ t₁ t₂ t₃ t₄ t A B C).2.2.2 = c₄ * C * t ^ t₄ / B :=
  rfl

/-- The specialized four-variable ansatz `(a t / (A C), t / A, A t / C, C t)` obtained by taking
`(c₁, c₂, c₃, c₄) = (1, 1, 1, 1)`, `(t₁, t₂, t₃, t₄) = (1, 1, 1, 1)`, and `B = 1`. -/
def fourVarAnsatz {K : Type*} [Field K] (a t A C : K) : K × K × K × K :=
  (a * t / (A * C), t / A, A * t / C, C * t)

theorem fourVarAnsatz_def {K : Type*} [Field K] (a t A C : K) :
    fourVarAnsatz a t A C = (a * t / (A * C), t / A, A * t / C, C * t) :=
  rfl

@[simp]
theorem fourVarAnsatz_fst {K : Type*} [Field K] (a t A C : K) :
    (fourVarAnsatz a t A C).1 = a * t / (A * C) :=
  rfl

@[simp]
theorem fourVarAnsatz_snd_fst {K : Type*} [Field K] (a t A C : K) :
    (fourVarAnsatz a t A C).2.1 = t / A :=
  rfl

@[simp]
theorem fourVarAnsatz_snd_snd_fst {K : Type*} [Field K] (a t A C : K) :
    (fourVarAnsatz a t A C).2.2.1 = A * t / C :=
  rfl

@[simp]
theorem fourVarAnsatz_snd_snd_snd {K : Type*} [Field K] (a t A C : K) :
    (fourVarAnsatz a t A C).2.2.2 = C * t :=
  rfl

/-- A quadruple `(w, x, y, z)` belongs to the Appendix solution family for `(a, t)` if it arises
from `fourVarAnsatz` for nonzero `(A, C)` and solves `w * x * y * z * (w + x + y + z) = a`. -/
def InFourVarFamily {K : Type*} [Field K] (a t w x y z : K) : Prop :=
  ∃ A C : K, A ≠ 0 ∧ C ≠ 0 ∧
    (w, x, y, z) = fourVarAnsatz a t A C ∧ IsEulerFourSol a w x y z

@[simp]
theorem inFourVarFamily_iff {K : Type*} [Field K] (a t w x y z : K) :
    InFourVarFamily a t w x y z ↔
      ∃ A C : K, A ≠ 0 ∧ C ≠ 0 ∧
        (w, x, y, z) = fourVarAnsatz a t A C ∧ IsEulerFourSol a w x y z :=
  Iff.rfl

/-- The explicit parametric solution `(w, x, y, z)` to `w * x * y * z * (w + x + y + z) = a`
derived in the Appendix. -/
def fourVarParamSol {K : Type*} [Field K] (a t : K) : K × K × K × K :=
  let q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
  let q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
  let q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
  (-(a * q₁ * (t ^ 5 * a + 1) * (t ^ 5 * a - 1)) / (t ^ 4 * q₂ * q₃),
    -q₁ / (t ^ 4 * q₂),
    -(t ^ 6 * q₂ * (t ^ 5 * a + 1) * (t ^ 5 * a - 1)) / (q₁ * q₃),
    q₃ * t / ((t ^ 5 * a + 1) * (t ^ 5 * a - 1)))

theorem fourVarParamSol_def {K : Type*} [Field K] (a t : K) :
    fourVarParamSol a t =
      (let q₁ := t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 - t ^ 5 + a ^ 2
      let q₂ := -2 * a ^ 2 + 2 * t ^ 5 * a ^ 3 + t ^ 5
      let q₃ := t ^ 10 + a - 2 * t ^ 5 * a ^ 2 + t ^ 10 * a ^ 3
      (-(a * q₁ * (t ^ 5 * a + 1) * (t ^ 5 * a - 1)) / (t ^ 4 * q₂ * q₃),
        -q₁ / (t ^ 4 * q₂),
        -(t ^ 6 * q₂ * (t ^ 5 * a + 1) * (t ^ 5 * a - 1)) / (q₁ * q₃),
        q₃ * t / ((t ^ 5 * a + 1) * (t ^ 5 * a - 1)))) :=
  rfl

/-- The quartic curve
`v^2 = 4 t^5 A^4 - 4 t^10 A^3 + 4 t^5 a A^2 - 4 t^10 a A + t^10`
from the Appendix. -/
def FourVarQuarticEq {R : Type*} [CommRing R] (a t A v : R) : Prop :=
  v ^ 2 = 4 * t ^ 5 * A ^ 4 - 4 * t ^ 10 * A ^ 3 +
    4 * t ^ 5 * a * A ^ 2 - 4 * t ^ 10 * a * A + t ^ 10

@[simp]
theorem fourVarQuarticEq_iff {R : Type*} [CommRing R] (a t A v : R) :
    FourVarQuarticEq a t A v ↔
      v ^ 2 = 4 * t ^ 5 * A ^ 4 - 4 * t ^ 10 * A ^ 3 +
        4 * t ^ 5 * a * A ^ 2 - 4 * t ^ 10 * a * A + t ^ 10 :=
  Iff.rfl

/-- The Weierstrass elliptic curve
`E₃ : Y^2 - 4 t^5 a Y X - 8 t^15 Y = X^3 + (4 t^5 a - 4 t^10 a^2) X^2 - 16 t^15 X`
`- 64 t^20 a + 64 t^25 a^2` birationally equivalent to the Appendix quartic curve. -/
def fourVarCurve {R : Type*} [CommRing R] (a t : R) : WeierstrassCurve R where
  a₁ := -4 * t ^ 5 * a
  a₂ := 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2
  a₃ := -8 * t ^ 15
  a₄ := -16 * t ^ 15
  a₆ := -64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2

theorem fourVarCurve_def {R : Type*} [CommRing R] (a t : R) :
    fourVarCurve a t =
      ⟨-4 * t ^ 5 * a, 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2, -8 * t ^ 15,
        -16 * t ^ 15, -64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2⟩ :=
  rfl

@[simp]
theorem fourVarCurve_a₁ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).a₁ = -4 * t ^ 5 * a :=
  rfl

@[simp]
theorem fourVarCurve_a₂ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).a₂ = 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2 :=
  rfl

@[simp]
theorem fourVarCurve_a₃ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).a₃ = -8 * t ^ 15 :=
  rfl

@[simp]
theorem fourVarCurve_a₄ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).a₄ = -16 * t ^ 15 :=
  rfl

@[simp]
theorem fourVarCurve_a₆ {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurve a t).a₆ = -64 * t ^ 20 * a + 64 * t ^ 25 * a ^ 2 :=
  rfl

/-- The affine coordinates of the rational base point `P` on `fourVarCurve a t`. -/
def fourVarCurveBaseCoords {R : Type*} [CommRing R] (a t : R) : R × R :=
  (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2, -16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15)

theorem fourVarCurveBaseCoords_def {R : Type*} [CommRing R] (a t : R) :
    fourVarCurveBaseCoords a t =
      (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2,
        -16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15) :=
  rfl

@[simp]
theorem fourVarCurveBaseCoords_fst {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurveBaseCoords a t).1 = -4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2 :=
  rfl

@[simp]
theorem fourVarCurveBaseCoords_snd {R : Type*} [CommRing R] (a t : R) :
    (fourVarCurveBaseCoords a t).2 =
      -16 * t ^ 10 * a ^ 2 + 16 * t ^ 15 * a ^ 3 + 8 * t ^ 15 :=
  rfl

/-- The `A`-coordinate `2 t^5 (X + 4 t^5 a - 4 t^10 a^2) / Y` of the birational map from
`fourVarCurve a t` to the Appendix quartic curve. -/
def fourVarQuarticA {K : Type*} [Field K] (a t X Y : K) : K :=
  2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) / Y

theorem fourVarQuarticA_def {K : Type*} [Field K] (a t X Y : K) :
    fourVarQuarticA a t X Y = 2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) / Y :=
  rfl

/-- The `v`-coordinate of the birational map from `fourVarCurve a t` to the Appendix quartic
curve. -/
def fourVarQuarticV {K : Type*} [Field K] (a t X Y : K) : K :=
  (-64 * a * t ^ 25 * (a * t ^ 5 - 1) +
      16 * t ^ 15 * (2 * a ^ 4 * t ^ 10 - 4 * a ^ 3 * t ^ 5 + 2 * a ^ 2 + t ^ 5) * X -
      12 * a * t ^ 10 * (a * t ^ 5 - 1) * X ^ 2 + t ^ 5 * X ^ 3 -
      8 * t ^ 15 * (2 * a ^ 3 * t ^ 5 - 2 * a ^ 2 + t ^ 5) * Y) / Y ^ 2

theorem fourVarQuarticV_def {K : Type*} [Field K] (a t X Y : K) :
    fourVarQuarticV a t X Y =
      (-64 * a * t ^ 25 * (a * t ^ 5 - 1) +
        16 * t ^ 15 * (2 * a ^ 4 * t ^ 10 - 4 * a ^ 3 * t ^ 5 + 2 * a ^ 2 + t ^ 5) * X -
        12 * a * t ^ 10 * (a * t ^ 5 - 1) * X ^ 2 + t ^ 5 * X ^ 3 -
        8 * t ^ 15 * (2 * a ^ 3 * t ^ 5 - 2 * a ^ 2 + t ^ 5) * Y) / Y ^ 2 :=
  rfl

/-- The `X`-coordinate `-2 t^5 (2 A a t^5 - t^5 - v) / A^2` of the inverse birational map from
the Appendix quartic curve to `fourVarCurve a t`. -/
def fourVarCurveXOfQuartic {K : Type*} [Field K] (a t A v : K) : K :=
  -2 * t ^ 5 * (2 * A * a * t ^ 5 - t ^ 5 - v) / A ^ 2

theorem fourVarCurveXOfQuartic_def {K : Type*} [Field K] (a t A v : K) :
    fourVarCurveXOfQuartic a t A v = -2 * t ^ 5 * (2 * A * a * t ^ 5 - t ^ 5 - v) / A ^ 2 :=
  rfl

/-- The `Y`-coordinate `-4 t^10 (2 A^2 a^2 t^5 - 2 A^2 a + 2 A a t^5 - t^5 - v) / A^3` of the
inverse birational map from the Appendix quartic curve to `fourVarCurve a t`. -/
def fourVarCurveYOfQuartic {K : Type*} [Field K] (a t A v : K) : K :=
  -4 * t ^ 10 * (2 * A ^ 2 * a ^ 2 * t ^ 5 - 2 * A ^ 2 * a + 2 * A * a * t ^ 5 - t ^ 5 - v) /
    A ^ 3

theorem fourVarCurveYOfQuartic_def {K : Type*} [Field K] (a t A v : K) :
    fourVarCurveYOfQuartic a t A v =
      -4 * t ^ 10 *
        (2 * A ^ 2 * a ^ 2 * t ^ 5 - 2 * A ^ 2 * a + 2 * A * a * t ^ 5 - t ^ 5 - v) / A ^ 3 :=
  rfl

/-- The quadruple `(w, x, y, z)` in `fourVarAnsatz` associated to an affine point `(X, Y)` on
`fourVarCurve a t` via `A = fourVarQuarticA a t X Y` and
`C = (-t^5 + v) / (2 (t^5 A - A^2))`. -/
def fourVarSolOfCoords {K : Type*} [Field K] (a t X Y : K) : K × K × K × K :=
  let A := fourVarQuarticA a t X Y
  let v := fourVarQuarticV a t X Y
  fourVarAnsatz a t A ((-t ^ 5 + v) / (2 * (t ^ 5 * A - A ^ 2)))

theorem fourVarSolOfCoords_def {K : Type*} [Field K] (a t X Y : K) :
    fourVarSolOfCoords a t X Y =
      let A := fourVarQuarticA a t X Y
      let v := fourVarQuarticV a t X Y
      fourVarAnsatz a t A ((-t ^ 5 + v) / (2 * (t ^ 5 * A - A ^ 2))) :=
  rfl

end Papers.arxiv_2209_08157
