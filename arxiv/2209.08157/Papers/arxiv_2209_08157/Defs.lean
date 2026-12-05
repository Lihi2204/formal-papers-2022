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
public import Mathlib.Data.Rat.Defs

/-!
# Core Three-Variable Definitions for `xyz(x + y + z) = a`

Defines the three-variable Diophantine equation `x * y * z * (x + y + z) = a`, the rational
ansatzes and explicit parametric solutions of Euler and Elkies, and the associated quartic curves,
Weierstrass elliptic curves, and birational coordinate maps.

## Main declarations

- `IsEulerThreeSol`, `IsPositiveRatThreeSol`: three-variable solution predicates.
- `eulerGenAnsatz`, `eulerAnsatz`, `InEulerFamily`, `eulerParamABC`, `eulerParamSol`,
  `eulerThreePSol`, `EulerCubicCond`, `EulerQuarticEq`, `eulerCurve`, `eulerCurveBaseCoords`,
  `eulerQuarticU`, `eulerQuarticV`, `eulerCurveXOfQuartic`, `eulerCurveYOfQuartic`,
  `eulerSolOfCoords`: definitions for Euler's family of solutions.
- `elkiesAnsatz`, `InElkiesFamily`, `elkiesParamSol`, `elkiesTwoPSol`, `ElkiesEqOne`,
  `elkiesCurve`, `elkiesCurveBaseCoords`, `elkiesSolOfCoords`: definitions for Elkies's family of
  solutions.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Sections 1–4.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2209_08157

/-! ### Solution Predicates -/

/-- A triple `(x, y, z)` in a commutative ring `R` satisfies Euler's three-variable equation
`x * y * z * (x + y + z) = a`. -/
def IsEulerThreeSol {R : Type*} [CommRing R] (a x y z : R) : Prop :=
  x * y * z * (x + y + z) = a

@[simp]
theorem isEulerThreeSol_iff {R : Type*} [CommRing R] (a x y z : R) :
    IsEulerThreeSol a x y z ↔ x * y * z * (x + y + z) = a :=
  Iff.rfl

/-- A triple `(x, y, z)` of strictly positive rational numbers satisfies
`x * y * z * (x + y + z) = a` for a natural number `a`. -/
def IsPositiveRatThreeSol (a : ℕ) (x y z : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ IsEulerThreeSol (a : ℚ) x y z

@[simp]
theorem isPositiveRatThreeSol_iff (a : ℕ) (x y z : ℚ) :
    IsPositiveRatThreeSol a x y z ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ IsEulerThreeSol (a : ℚ) x y z :=
  Iff.rfl

/-! ### Section 2: Euler's Family of Solutions -/

/-- Euler's general parameterized ansatz `(c₁ a s^s₁ t^t₁ A^2 / (B C), c₂ s^s₂ t^t₂ B^2 / (A C),
c₃ s^s₃ t^t₃ C / B)` from Section 2. -/
def eulerGenAnsatz {K : Type*} [Field K]
    (a c₁ c₂ c₃ : K) (s₁ s₂ s₃ t₁ t₂ t₃ : ℤ) (s t A B C : K) : K × K × K :=
  (c₁ * a * s ^ s₁ * t ^ t₁ * A ^ 2 / (B * C),
    c₂ * s ^ s₂ * t ^ t₂ * B ^ 2 / (A * C),
    c₃ * s ^ s₃ * t ^ t₃ * C / B)

theorem eulerGenAnsatz_def {K : Type*} [Field K]
    (a c₁ c₂ c₃ : K) (s₁ s₂ s₃ t₁ t₂ t₃ : ℤ) (s t A B C : K) :
    eulerGenAnsatz a c₁ c₂ c₃ s₁ s₂ s₃ t₁ t₂ t₃ s t A B C =
      (c₁ * a * s ^ s₁ * t ^ t₁ * A ^ 2 / (B * C),
        c₂ * s ^ s₂ * t ^ t₂ * B ^ 2 / (A * C),
        c₃ * s ^ s₃ * t ^ t₃ * C / B) :=
  rfl

@[simp]
theorem eulerGenAnsatz_fst {K : Type*} [Field K]
    (a c₁ c₂ c₃ : K) (s₁ s₂ s₃ t₁ t₂ t₃ : ℤ) (s t A B C : K) :
    (eulerGenAnsatz a c₁ c₂ c₃ s₁ s₂ s₃ t₁ t₂ t₃ s t A B C).1 =
      c₁ * a * s ^ s₁ * t ^ t₁ * A ^ 2 / (B * C) :=
  rfl

@[simp]
theorem eulerGenAnsatz_snd_fst {K : Type*} [Field K]
    (a c₁ c₂ c₃ : K) (s₁ s₂ s₃ t₁ t₂ t₃ : ℤ) (s t A B C : K) :
    (eulerGenAnsatz a c₁ c₂ c₃ s₁ s₂ s₃ t₁ t₂ t₃ s t A B C).2.1 =
      c₂ * s ^ s₂ * t ^ t₂ * B ^ 2 / (A * C) :=
  rfl

@[simp]
theorem eulerGenAnsatz_snd_snd {K : Type*} [Field K]
    (a c₁ c₂ c₃ : K) (s₁ s₂ s₃ t₁ t₂ t₃ : ℤ) (s t A B C : K) :
    (eulerGenAnsatz a c₁ c₂ c₃ s₁ s₂ s₃ t₁ t₂ t₃ s t A B C).2.2 =
      c₃ * s ^ s₃ * t ^ t₃ * C / B :=
  rfl

/-- Euler's specialized rational ansatz `(x, y, z)` parametrized by `(a, s, t)` and auxiliary
variables `(A, B, C)`: `x = 6 a s t^3 A^2 / (B C)`, `y = 3 s^5 B^2 / (2 t A C)`,
`z = 2 C / (3 s^3 t B)`. -/
def eulerAnsatz {K : Type*} [Field K] (a s t A B C : K) : K × K × K :=
  (6 * a * s * t ^ 3 * A ^ 2 / (B * C),
    3 * s ^ 5 * B ^ 2 / (2 * t * A * C),
    2 * C / (3 * s ^ 3 * t * B))

theorem eulerAnsatz_def {K : Type*} [Field K] (a s t A B C : K) :
    eulerAnsatz a s t A B C =
      (6 * a * s * t ^ 3 * A ^ 2 / (B * C),
        3 * s ^ 5 * B ^ 2 / (2 * t * A * C),
        2 * C / (3 * s ^ 3 * t * B)) :=
  rfl

@[simp]
theorem eulerAnsatz_fst {K : Type*} [Field K] (a s t A B C : K) :
    (eulerAnsatz a s t A B C).1 = 6 * a * s * t ^ 3 * A ^ 2 / (B * C) :=
  rfl

@[simp]
theorem eulerAnsatz_snd_fst {K : Type*} [Field K] (a s t A B C : K) :
    (eulerAnsatz a s t A B C).2.1 = 3 * s ^ 5 * B ^ 2 / (2 * t * A * C) :=
  rfl

@[simp]
theorem eulerAnsatz_snd_snd {K : Type*} [Field K] (a s t A B C : K) :
    (eulerAnsatz a s t A B C).2.2 = 2 * C / (3 * s ^ 3 * t * B) :=
  rfl

/-- A triple `(x, y, z)` belongs to Euler's solution family for `(a, s, t)` if it arises from
`eulerAnsatz` for nonzero `(A, B, C)` and solves `x * y * z * (x + y + z) = a`. -/
def InEulerFamily {K : Type*} [Field K] (a s t x y z : K) : Prop :=
  ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
    (x, y, z) = eulerAnsatz a s t A B C ∧ IsEulerThreeSol a x y z

@[simp]
theorem inEulerFamily_iff {K : Type*} [Field K] (a s t x y z : K) :
    InEulerFamily a s t x y z ↔
      ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
        (x, y, z) = eulerAnsatz a s t A B C ∧ IsEulerThreeSol a x y z :=
  Iff.rfl

/-- The triple `(A, B, C) = (a t^4 - 2 s^4, 4 a t^4 + s^4, -s^8 + 10 a s^4 t^4 + 2 a^2 t^8)`
corresponding to `2P` in Euler's derivation. -/
def eulerParamABC {R : Type*} [CommRing R] (a s t : R) : R × R × R :=
  (a * t ^ 4 - 2 * s ^ 4,
    4 * a * t ^ 4 + s ^ 4,
    -s ^ 8 + 10 * a * s ^ 4 * t ^ 4 + 2 * a ^ 2 * t ^ 8)

theorem eulerParamABC_def {R : Type*} [CommRing R] (a s t : R) :
    eulerParamABC a s t =
      (a * t ^ 4 - 2 * s ^ 4,
        4 * a * t ^ 4 + s ^ 4,
        -s ^ 8 + 10 * a * s ^ 4 * t ^ 4 + 2 * a ^ 2 * t ^ 8) :=
  rfl

@[simp]
theorem eulerParamABC_fst {R : Type*} [CommRing R] (a s t : R) :
    (eulerParamABC a s t).1 = a * t ^ 4 - 2 * s ^ 4 :=
  rfl

@[simp]
theorem eulerParamABC_snd_fst {R : Type*} [CommRing R] (a s t : R) :
    (eulerParamABC a s t).2.1 = 4 * a * t ^ 4 + s ^ 4 :=
  rfl

@[simp]
theorem eulerParamABC_snd_snd {R : Type*} [CommRing R] (a s t : R) :
    (eulerParamABC a s t).2.2 = -s ^ 8 + 10 * a * s ^ 4 * t ^ 4 + 2 * a ^ 2 * t ^ 8 :=
  rfl

/-- Euler's explicit 1749 parametric solution `(x, y, z)` to `x * y * z * (x + y + z) = a`. -/
def eulerParamSol {K : Type*} [Field K] (a s t : K) : K × K × K :=
  (6 * a * s * t ^ 3 * (a * t ^ 4 - 2 * s ^ 4) ^ 2 /
      ((4 * a * t ^ 4 + s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)),
    3 * s ^ 5 * (4 * a * t ^ 4 + s ^ 4) ^ 2 /
      (2 * t * (a * t ^ 4 - 2 * s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)),
    2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
      (3 * s ^ 3 * t * (4 * a * t ^ 4 + s ^ 4)))

theorem eulerParamSol_def {K : Type*} [Field K] (a s t : K) :
    eulerParamSol a s t =
      (6 * a * s * t ^ 3 * (a * t ^ 4 - 2 * s ^ 4) ^ 2 /
          ((4 * a * t ^ 4 + s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)),
        3 * s ^ 5 * (4 * a * t ^ 4 + s ^ 4) ^ 2 /
          (2 * t * (a * t ^ 4 - 2 * s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)),
        2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
          (3 * s ^ 3 * t * (4 * a * t ^ 4 + s ^ 4))) :=
  rfl

@[simp]
theorem eulerParamSol_fst {K : Type*} [Field K] (a s t : K) :
    (eulerParamSol a s t).1 =
      6 * a * s * t ^ 3 * (a * t ^ 4 - 2 * s ^ 4) ^ 2 /
        ((4 * a * t ^ 4 + s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)) :=
  rfl

@[simp]
theorem eulerParamSol_snd_fst {K : Type*} [Field K] (a s t : K) :
    (eulerParamSol a s t).2.1 =
      3 * s ^ 5 * (4 * a * t ^ 4 + s ^ 4) ^ 2 /
        (2 * t * (a * t ^ 4 - 2 * s ^ 4) * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)) :=
  rfl

@[simp]
theorem eulerParamSol_snd_snd {K : Type*} [Field K] (a s t : K) :
    (eulerParamSol a s t).2.2 =
      2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (3 * s ^ 3 * t * (4 * a * t ^ 4 + s ^ 4)) :=
  rfl

/-- The higher-degree parametric solution in Euler's family generated from `3P` on the elliptic
curve `E₁`. -/
def eulerThreePSol {K : Type*} [Field K] (a s t : K) : K × K × K :=
  let n₁ := -2 * s ^ 4 + a * t ^ 4
  let n₂ := -s ^ 8 + 10 * a * t ^ 4 * s ^ 4 + 2 * a ^ 2 * t ^ 8
  let n₃ := a ^ 2 * t ^ 8 - 5 * s ^ 8 + 14 * a * t ^ 4 * s ^ 4
  let d₁ := a * t ^ 4 + s ^ 4
  let d₂ := a ^ 3 * t ^ 12 + 3 * s ^ 4 * a ^ 2 * t ^ 8 + 111 * a * t ^ 4 * s ^ 8 + s ^ 12
  let d₃ := a ^ 6 * t ^ 24 + 6 * s ^ 4 * a ^ 5 * t ^ 20 - 255 * s ^ 8 * a ^ 4 * t ^ 16 -
    790 * a ^ 3 * t ^ 12 * s ^ 12 - 2253 * a ^ 2 * t ^ 8 * s ^ 16 -
    264 * s ^ 20 * a * t ^ 4 + s ^ 24
  (18 * a * s ^ 5 * t ^ 3 * n₁ ^ 2 * n₂ ^ 2 * n₃ / (d₁ * d₂ * d₃),
    -(d₁ ^ 2 * d₂ ^ 2 * n₃) / (6 * s ^ 3 * t * n₁ * n₂ * d₃),
    2 * s * d₃ / (n₃ * t * d₁ * d₂))

theorem eulerThreePSol_def {K : Type*} [Field K] (a s t : K) :
    eulerThreePSol a s t =
      (let n₁ := -2 * s ^ 4 + a * t ^ 4
      let n₂ := -s ^ 8 + 10 * a * t ^ 4 * s ^ 4 + 2 * a ^ 2 * t ^ 8
      let n₃ := a ^ 2 * t ^ 8 - 5 * s ^ 8 + 14 * a * t ^ 4 * s ^ 4
      let d₁ := a * t ^ 4 + s ^ 4
      let d₂ := a ^ 3 * t ^ 12 + 3 * s ^ 4 * a ^ 2 * t ^ 8 + 111 * a * t ^ 4 * s ^ 8 + s ^ 12
      let d₃ := a ^ 6 * t ^ 24 + 6 * s ^ 4 * a ^ 5 * t ^ 20 - 255 * s ^ 8 * a ^ 4 * t ^ 16 -
        790 * a ^ 3 * t ^ 12 * s ^ 12 - 2253 * a ^ 2 * t ^ 8 * s ^ 16 -
        264 * s ^ 20 * a * t ^ 4 + s ^ 24
      (18 * a * s ^ 5 * t ^ 3 * n₁ ^ 2 * n₂ ^ 2 * n₃ / (d₁ * d₂ * d₃),
        -(d₁ ^ 2 * d₂ ^ 2 * n₃) / (6 * s ^ 3 * t * n₁ * n₂ * d₃),
        2 * s * d₃ / (n₃ * t * d₁ * d₂))) :=
  rfl

/-- The homogeneous cubic relation `36 a s^4 t^4 A^3 + 9 s^8 B^3 + 4 C^2 A = C^2 B` governing
Euler's ansatz. -/
def EulerCubicCond {R : Type*} [CommRing R] (a s t A B C : R) : Prop :=
  36 * a * s ^ 4 * t ^ 4 * A ^ 3 + 9 * s ^ 8 * B ^ 3 + 4 * C ^ 2 * A = C ^ 2 * B

@[simp]
theorem eulerCubicCond_iff {R : Type*} [CommRing R] (a s t A B C : R) :
    EulerCubicCond a s t A B C ↔
      36 * a * s ^ 4 * t ^ 4 * A ^ 3 + 9 * s ^ 8 * B ^ 3 + 4 * C ^ 2 * A = C ^ 2 * B :=
  Iff.rfl

/-- The quartic curve `V^2 = -16 a t^4 U^4 + 4 a t^4 U^3 - 4 s^4 U + s^4` obtained by setting
`U = A / B` in Euler's cubic condition. -/
def EulerQuarticEq {R : Type*} [CommRing R] (a s t U V : R) : Prop :=
  V ^ 2 = -16 * a * t ^ 4 * U ^ 4 + 4 * a * t ^ 4 * U ^ 3 - 4 * s ^ 4 * U + s ^ 4

@[simp]
theorem eulerQuarticEq_iff {R : Type*} [CommRing R] (a s t U V : R) :
    EulerQuarticEq a s t U V ↔
      V ^ 2 = -16 * a * t ^ 4 * U ^ 4 + 4 * a * t ^ 4 * U ^ 3 - 4 * s ^ 4 * U + s ^ 4 :=
  Iff.rfl

/-- The Weierstrass elliptic curve
`E₁ : Y^2 - 4 s^2 Y X + 8 s^2 a t^4 Y = X^3 - 4 s^4 X^2 + 64 a t^4 s^4 X - 256 a t^4 s^8`
birationally equivalent to Euler's quartic curve. -/
def eulerCurve {R : Type*} [CommRing R] (a s t : R) : WeierstrassCurve R where
  a₁ := -4 * s ^ 2
  a₂ := -4 * s ^ 4
  a₃ := 8 * s ^ 2 * a * t ^ 4
  a₄ := 64 * a * t ^ 4 * s ^ 4
  a₆ := -256 * a * t ^ 4 * s ^ 8

theorem eulerCurve_def {R : Type*} [CommRing R] (a s t : R) :
    eulerCurve a s t =
      ⟨-4 * s ^ 2, -4 * s ^ 4, 8 * s ^ 2 * a * t ^ 4,
        64 * a * t ^ 4 * s ^ 4, -256 * a * t ^ 4 * s ^ 8⟩ :=
  rfl

@[simp]
theorem eulerCurve_a₁ {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).a₁ = -4 * s ^ 2 :=
  rfl

@[simp]
theorem eulerCurve_a₂ {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).a₂ = -4 * s ^ 4 :=
  rfl

@[simp]
theorem eulerCurve_a₃ {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).a₃ = 8 * s ^ 2 * a * t ^ 4 :=
  rfl

@[simp]
theorem eulerCurve_a₄ {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).a₄ = 64 * a * t ^ 4 * s ^ 4 :=
  rfl

@[simp]
theorem eulerCurve_a₆ {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).a₆ = -256 * a * t ^ 4 * s ^ 8 :=
  rfl

/-- The affine coordinates `(4 s^4, 16 s^6 - 8 s^2 a t^4)` of the rational base point `P` on
`eulerCurve a s t`. -/
def eulerCurveBaseCoords {R : Type*} [CommRing R] (a s t : R) : R × R :=
  (4 * s ^ 4, 16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4)

theorem eulerCurveBaseCoords_def {R : Type*} [CommRing R] (a s t : R) :
    eulerCurveBaseCoords a s t = (4 * s ^ 4, 16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4) :=
  rfl

@[simp]
theorem eulerCurveBaseCoords_fst {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurveBaseCoords a s t).1 = 4 * s ^ 4 :=
  rfl

@[simp]
theorem eulerCurveBaseCoords_snd {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurveBaseCoords a s t).2 = 16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4 :=
  rfl

/-- The `U`-coordinate `2 s^2 (X - 4 s^4) / Y` of the birational map from `eulerCurve a s t` to
Euler's quartic curve. -/
def eulerQuarticU {K : Type*} [Field K] (s X Y : K) : K :=
  2 * s ^ 2 * (X - 4 * s ^ 4) / Y

theorem eulerQuarticU_def {K : Type*} [Field K] (s X Y : K) :
    eulerQuarticU s X Y = 2 * s ^ 2 * (X - 4 * s ^ 4) / Y :=
  rfl

/-- The `V`-coordinate of the birational map from `eulerCurve a s t` to Euler's quartic curve. -/
def eulerQuarticV {K : Type*} [Field K] (a s t X Y : K) : K :=
  (s ^ 2 * X ^ 3 - 12 * s ^ 6 * X ^ 2 + 32 * s ^ 6 * (s ^ 4 - 2 * a * t ^ 4) * X +
      256 * a * s ^ 10 * t ^ 4 - 8 * s ^ 4 * (2 * s ^ 4 - a * t ^ 4) * Y) / Y ^ 2

theorem eulerQuarticV_def {K : Type*} [Field K] (a s t X Y : K) :
    eulerQuarticV a s t X Y =
      (s ^ 2 * X ^ 3 - 12 * s ^ 6 * X ^ 2 + 32 * s ^ 6 * (s ^ 4 - 2 * a * t ^ 4) * X +
        256 * a * s ^ 10 * t ^ 4 - 8 * s ^ 4 * (2 * s ^ 4 - a * t ^ 4) * Y) / Y ^ 2 :=
  rfl

/-- The `X`-coordinate `2 s^2 (V + s^2 (1 - 2 U)) / U^2` of the inverse birational map from
Euler's quartic curve to `eulerCurve a s t`. -/
def eulerCurveXOfQuartic {K : Type*} [Field K] (s U V : K) : K :=
  2 * s ^ 2 * (V + s ^ 2 * (1 - 2 * U)) / U ^ 2

theorem eulerCurveXOfQuartic_def {K : Type*} [Field K] (s U V : K) :
    eulerCurveXOfQuartic s U V = 2 * s ^ 2 * (V + s ^ 2 * (1 - 2 * U)) / U ^ 2 :=
  rfl

/-- The `Y`-coordinate `4 s^4 (V - s^2 (2 U^2 + 2 U - 1)) / U^3` of the inverse birational map
from Euler's quartic curve to `eulerCurve a s t`. -/
def eulerCurveYOfQuartic {K : Type*} [Field K] (s U V : K) : K :=
  4 * s ^ 4 * (V - s ^ 2 * (2 * U ^ 2 + 2 * U - 1)) / U ^ 3

theorem eulerCurveYOfQuartic_def {K : Type*} [Field K] (s U V : K) :
    eulerCurveYOfQuartic s U V = 4 * s ^ 4 * (V - s ^ 2 * (2 * U ^ 2 + 2 * U - 1)) / U ^ 3 :=
  rfl

/-- The triple `(x, y, z)` in Euler's ansatz associated to an affine point `(X, Y)` on
`eulerCurve a s t` via `(U, V)` with `A = U`, `B = 1`, `C = 3 s^2 V / (1 - 4 U)`. -/
def eulerSolOfCoords {K : Type*} [Field K] (a s t X Y : K) : K × K × K :=
  let U := eulerQuarticU s X Y
  let V := eulerQuarticV a s t X Y
  eulerAnsatz a s t U 1 (3 * s ^ 2 * V / (1 - 4 * U))

theorem eulerSolOfCoords_def {K : Type*} [Field K] (a s t X Y : K) :
    eulerSolOfCoords a s t X Y =
      let U := eulerQuarticU s X Y
      let V := eulerQuarticV a s t X Y
      eulerAnsatz a s t U 1 (3 * s ^ 2 * V / (1 - 4 * U)) :=
  rfl

/-! ### Section 3: Elkies's Family of Solutions -/

/-- Elkies's rational ansatz `(x, y, z)` parametrized by `(a, s)` and auxiliary variables
`(A, B, C)`: `x = A^2 / (2 s^3 C)`, `y = 2 a B^2 / (s^3 A C)`, `z = s C / (2 B)`. -/
def elkiesAnsatz {K : Type*} [Field K] (a s A B C : K) : K × K × K :=
  (A ^ 2 / (2 * s ^ 3 * C),
    2 * a * B ^ 2 / (s ^ 3 * A * C),
    s * C / (2 * B))

theorem elkiesAnsatz_def {K : Type*} [Field K] (a s A B C : K) :
    elkiesAnsatz a s A B C =
      (A ^ 2 / (2 * s ^ 3 * C),
        2 * a * B ^ 2 / (s ^ 3 * A * C),
        s * C / (2 * B)) :=
  rfl

@[simp]
theorem elkiesAnsatz_fst {K : Type*} [Field K] (a s A B C : K) :
    (elkiesAnsatz a s A B C).1 = A ^ 2 / (2 * s ^ 3 * C) :=
  rfl

@[simp]
theorem elkiesAnsatz_snd_fst {K : Type*} [Field K] (a s A B C : K) :
    (elkiesAnsatz a s A B C).2.1 = 2 * a * B ^ 2 / (s ^ 3 * A * C) :=
  rfl

@[simp]
theorem elkiesAnsatz_snd_snd {K : Type*} [Field K] (a s A B C : K) :
    (elkiesAnsatz a s A B C).2.2 = s * C / (2 * B) :=
  rfl

/-- A triple `(x, y, z)` belongs to Elkies's solution family for `(a, s)` if it arises from
`elkiesAnsatz` for nonzero `(A, B, C)` and solves `x * y * z * (x + y + z) = a`. -/
def InElkiesFamily {K : Type*} [Field K] (a s x y z : K) : Prop :=
  ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
    (x, y, z) = elkiesAnsatz a s A B C ∧ IsEulerThreeSol a x y z

@[simp]
theorem inElkiesFamily_iff {K : Type*} [Field K] (a s x y z : K) :
    InElkiesFamily a s x y z ↔
      ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
        (x, y, z) = elkiesAnsatz a s A B C ∧ IsEulerThreeSol a x y z :=
  Iff.rfl

/-- Elkies's explicit 2014 parametric solution `(x, y, z)` to `x * y * z * (x + y + z) = a`. -/
def elkiesParamSol {K : Type*} [Field K] (a s : K) : K × K × K :=
  ((s ^ 4 - 4 * a) ^ 2 / (2 * s ^ 3 * (s ^ 4 + 12 * a)),
    2 * a * (3 * s ^ 4 + 4 * a) ^ 2 / (s ^ 3 * (s ^ 4 - 4 * a) * (s ^ 4 + 12 * a)),
    s * (s ^ 4 + 12 * a) / (2 * (3 * s ^ 4 + 4 * a)))

theorem elkiesParamSol_def {K : Type*} [Field K] (a s : K) :
    elkiesParamSol a s =
      ((s ^ 4 - 4 * a) ^ 2 / (2 * s ^ 3 * (s ^ 4 + 12 * a)),
        2 * a * (3 * s ^ 4 + 4 * a) ^ 2 / (s ^ 3 * (s ^ 4 - 4 * a) * (s ^ 4 + 12 * a)),
        s * (s ^ 4 + 12 * a) / (2 * (3 * s ^ 4 + 4 * a))) :=
  rfl

@[simp]
theorem elkiesParamSol_fst {K : Type*} [Field K] (a s : K) :
    (elkiesParamSol a s).1 = (s ^ 4 - 4 * a) ^ 2 / (2 * s ^ 3 * (s ^ 4 + 12 * a)) :=
  rfl

@[simp]
theorem elkiesParamSol_snd_fst {K : Type*} [Field K] (a s : K) :
    (elkiesParamSol a s).2.1 =
      2 * a * (3 * s ^ 4 + 4 * a) ^ 2 / (s ^ 3 * (s ^ 4 - 4 * a) * (s ^ 4 + 12 * a)) :=
  rfl

@[simp]
theorem elkiesParamSol_snd_snd {K : Type*} [Field K] (a s : K) :
    (elkiesParamSol a s).2.2 = s * (s ^ 4 + 12 * a) / (2 * (3 * s ^ 4 + 4 * a)) :=
  rfl

/-- The higher-degree parametric solution in Elkies's family generated from `2P` on the elliptic
curve `E₂`. -/
def elkiesTwoPSol {K : Type*} [Field K] (a s : K) : K × K × K :=
  let p₁ := -4 * a + s ^ 4
  let p₂ := s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3
  let p₃ := -4 * a + 5 * s ^ 4
  let p₄ := 4 * a + 3 * s ^ 4
  let p₅ := s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2
  let p₆ := -16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8
  let p₇ := s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 + 1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4
  (-(p₁ ^ 2 * p₂ ^ 2) / (4 * s ^ 3 * (s ^ 4 + 12 * a) * p₆ * p₇),
    -(4 * (s ^ 4 + 12 * a) * s * p₃ ^ 2 * p₄ ^ 2 * p₅ ^ 2 * a) / (p₇ * p₆ * p₁ * p₂),
    -(p₆ * p₇) / (4 * s ^ 3 * p₃ * p₄ * p₅ * (s ^ 4 + 12 * a)))

theorem elkiesTwoPSol_def {K : Type*} [Field K] (a s : K) :
    elkiesTwoPSol a s =
      (let p₁ := -4 * a + s ^ 4
      let p₂ := s ^ 12 - 460 * s ^ 8 * a - 208 * a ^ 2 * s ^ 4 - 64 * a ^ 3
      let p₃ := -4 * a + 5 * s ^ 4
      let p₄ := 4 * a + 3 * s ^ 4
      let p₅ := s ^ 8 + 56 * s ^ 4 * a + 16 * a ^ 2
      let p₆ := -16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8
      let p₇ := s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
        1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4
      (-(p₁ ^ 2 * p₂ ^ 2) / (4 * s ^ 3 * (s ^ 4 + 12 * a) * p₆ * p₇),
        -(4 * (s ^ 4 + 12 * a) * s * p₃ ^ 2 * p₄ ^ 2 * p₅ ^ 2 * a) / (p₇ * p₆ * p₁ * p₂),
        -(p₆ * p₇) / (4 * s ^ 3 * p₃ * p₄ * p₅ * (s ^ 4 + 12 * a)))) :=
  rfl

/-- The equation `A^3 B + 4 a B^3 + s^4 C^2 A - 4 s^8 C^2 = 0` governing Elkies's ansatz. -/
def ElkiesEqOne {R : Type*} [CommRing R] (a s A B C : R) : Prop :=
  A ^ 3 * B + 4 * a * B ^ 3 + s ^ 4 * C ^ 2 * A - 4 * s ^ 8 * C ^ 2 = 0

@[simp]
theorem elkiesEqOne_iff {R : Type*} [CommRing R] (a s A B C : R) :
    ElkiesEqOne a s A B C ↔
      A ^ 3 * B + 4 * a * B ^ 3 + s ^ 4 * C ^ 2 * A - 4 * s ^ 8 * C ^ 2 = 0 :=
  Iff.rfl

/-- The Weierstrass elliptic curve `E₂ : V^2 = A^3 + 4 a A^2 - 32 s^4 a A + 64 a s^8` obtained by
setting `B = -A + 4 s^4` in Elkies's derivation. -/
def elkiesCurve {R : Type*} [CommRing R] (a s : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 4 * a
  a₃ := 0
  a₄ := -32 * s ^ 4 * a
  a₆ := 64 * a * s ^ 8

theorem elkiesCurve_def {R : Type*} [CommRing R] (a s : R) :
    elkiesCurve a s = ⟨0, 4 * a, 0, -32 * s ^ 4 * a, 64 * a * s ^ 8⟩ :=
  rfl

@[simp]
theorem elkiesCurve_a₁ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).a₁ = 0 :=
  rfl

@[simp]
theorem elkiesCurve_a₂ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).a₂ = 4 * a :=
  rfl

@[simp]
theorem elkiesCurve_a₃ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).a₃ = 0 :=
  rfl

@[simp]
theorem elkiesCurve_a₄ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).a₄ = -32 * s ^ 4 * a :=
  rfl

@[simp]
theorem elkiesCurve_a₆ {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurve a s).a₆ = 64 * a * s ^ 8 :=
  rfl

/-- The affine coordinates `(s^4 - 4 a, s^6 + 12 a s^2)` of the rational base point `P` on
`elkiesCurve a s`. -/
def elkiesCurveBaseCoords {R : Type*} [CommRing R] (a s : R) : R × R :=
  (s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)

theorem elkiesCurveBaseCoords_def {R : Type*} [CommRing R] (a s : R) :
    elkiesCurveBaseCoords a s = (s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2) :=
  rfl

@[simp]
theorem elkiesCurveBaseCoords_fst {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurveBaseCoords a s).1 = s ^ 4 - 4 * a :=
  rfl

@[simp]
theorem elkiesCurveBaseCoords_snd {R : Type*} [CommRing R] (a s : R) :
    (elkiesCurveBaseCoords a s).2 = s ^ 6 + 12 * a * s ^ 2 :=
  rfl

/-- The triple `(x, y, z)` in Elkies's ansatz associated to an affine point `(A, V)` on
`elkiesCurve a s` via `B = -A + 4 s^4` and `C = V / s^2`. -/
def elkiesSolOfCoords {K : Type*} [Field K] (a s A V : K) : K × K × K :=
  elkiesAnsatz a s A (-A + 4 * s ^ 4) (V / s ^ 2)

theorem elkiesSolOfCoords_def {K : Type*} [Field K] (a s A V : K) :
    elkiesSolOfCoords a s A V = elkiesAnsatz a s A (-A + 4 * s ^ 4) (V / s ^ 2) :=
  rfl

end Papers.arxiv_2209_08157
