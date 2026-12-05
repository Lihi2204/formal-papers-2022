module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Dendrification of Hom-Malcev algebras", arXiv:2205.11002,
   https://arxiv.org/abs/2205.11002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11002.HomAlternative

/-!
# Hom-Pre-Alternative Algebras and Representations

Formalization of Hom-pre-alternative algebras, their passage to Hom-alternative and Hom-pre-Malcev
algebras, their bimodule representations, split null extensions (semidirect products), regular
representations, and $\mathcal{O}$-operator / Rota-Baxter constructions from Section 5
(Definition 5.1, Proposition 5.1, Proposition 5.2, and Corollary 5.1) of Harrathi, Mabrouk, Ncib,
and Silvestrov, *Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean
axioms.

## Main declarations

- `preAltAssocRight`, `preAltAssocMid`, `preAltAssocLeft`, `HomPreAlternativeAlgebra`,
  `HomPreAlternativeAlgebra.totalMul`, `HomPreAlternativeAlgebra.toHomAlgebra`,
  `HomPreAlternativeAlgebra.isHomAlternative_toHomAlgebra`,
  `HomPreAlternativeAlgebra.dotMul`, `HomPreAlternativeAlgebra.toHomPreMalcevAlgebra`:
  Hom-pre-alternative algebras and their induced Hom-alternative and Hom-pre-Malcev algebras.
- `HomPreAlternativeRep`, `semidirectPreAltOp`, `isHomPreAlternativeRep_iff_semidirect`,
  `HomPreAlternativeRep.semidirectHomPreAlternativeAlgebra`,
  `HomPreAlternativeAlgebra.regularRep`: bimodule representations of Hom-pre-alternative
  algebras and the split-null-extension equivalence.
- `HomAlternativeOOperator.toHomPreAlternativeAlgebra`,
  `HomAlternativeOOperator.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq`,
  `HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra`,
  `HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq`:
  Hom-pre-alternative algebras induced by $\mathcal{O}$-operators and weight-zero Rota-Baxter
  operators on Hom-alternative algebras.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 5, lines 1083–1155):
  - Definition 5.1 (`\label{def:bimodhomprealt}`, `\label{pabm1}`–`\label{pabm10}`) —
    `HomPreAlternativeAlgebra`, `HomPreAlternativeRep`, `HomPreAlternativeAlgebra.regularRep`
  - Proposition 5.1 —
    `HomPreAlternativeRep.semidirectHomPreAlternativeAlgebra`,
    `isHomPreAlternativeRep_iff_semidirect`
  - Proposition 5.2 —
    `HomAlternativeOOperator.toHomPreAlternativeAlgebra`,
    `HomAlternativeOOperator.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq`
  - Corollary 5.1 —
    `HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra`,
    `HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq`

## Formalization Notes

1. **Typographical indices in Definition 5.1 and Proposition 5.1**: In `arXiv:2205.11002v1`,
   Definition 5.1 (`\label{def:bimodhomprealt}`, lines 1094–1100) prints `R_≺(α(y)) R_≻(x)` /
   `R_≻(α(y)) L_≺(x)` / `L_≺(α(x)) R(y)` / `R_≻(x * y) β` in Eq. `(5.4)`, swaps arguments in
   Eqs. `(5.5)–(5.6)`, and prints `L_≻(α(y)) R_≻(y)` in Eq. `(5.8)`; Proposition 5.1 (line 1110)
   also prints `R_≻(x) a` in `(x + a) ≫ (y + b)`. These are repaired above (verified by the iff
   Theorem `isHomPreAlternativeRep_iff_semidirect` and `HomPreAlternativeAlgebra.regularRep`) and
   disproved in `HomPreAltOOp.lean` (`printedPreAltRepEq4_false_on_regular`,
   `printedPreAltRepEq5_false_on_regular`, `printedPreAltRepEq6_false_on_regular`,
   `printedPreAltRepEq8_false_on_regular`, and `printedSemidirectSucc_not_right_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

section HomPreAlternative

section Associators

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- Right `α`-associator `(x ≺ y) ≺ α(z) - α(x) ≺ (y ≺ z + y ≻ z)` of a pair of bilinear
operations `(≺, ≻)` with twisting map `α`. -/
def preAltAssocRight (prec succ : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  prec (prec x y) (twist z) - prec (twist x) (prec y z + succ y z)

/-- Middle `α`-associator `(x ≻ y) ≺ α(z) - α(x) ≻ (y ≺ z)` of `(≺, ≻, α)`. -/
def preAltAssocMid (prec succ : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  prec (succ x y) (twist z) - succ (twist x) (prec y z)

/-- Left `α`-associator `(x ≺ y + x ≻ y) ≻ α(z) - α(x) ≻ (y ≻ z)` of `(≺, ≻, α)`. -/
def preAltAssocLeft (prec succ : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  succ (prec x y + succ x y) (twist z) - succ (twist x) (succ y z)

end Associators

/-- A *multiplicative Hom-pre-alternative algebra* `(A, ≺, ≻, α)` over a commutative ring `R`:
an `R`-module equipped with two `R`-bilinear operations `prec` (`≺`) and `succ` (`≻`) and a
multiplicative twisting endomorphism `twist` (`α`) satisfying the four linearized
Hom-pre-alternative associator identities. -/
@[ext]
structure HomPreAlternativeAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- Left-pointing bilinear product `≺ : A →ₗ[R] A →ₗ[R] A`. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- Right-pointing bilinear product `≻ : A →ₗ[R] A →ₗ[R] A`. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- Twisting linear endomorphism `α : A →ₗ[R] A`. -/
  twist : A →ₗ[R] A
  /-- Multiplicativity of `α` with respect to `≺`. -/
  map_prec' : ∀ x y : A, twist (prec x y) = prec (twist x) (twist y)
  /-- Multiplicativity of `α` with respect to `≻`. -/
  map_succ' : ∀ x y : A, twist (succ x y) = succ (twist x) (twist y)
  /-- First Hom-pre-alternative identity `as^r(x, y, z) + as^m(y, x, z) = 0`. -/
  ax1 : ∀ x y z : A, preAltAssocRight prec succ twist x y z +
    preAltAssocMid prec succ twist y x z = 0
  /-- Second Hom-pre-alternative identity `as^r(x, y, z) + as^r(x, z, y) = 0`. -/
  ax2 : ∀ x y z : A, preAltAssocRight prec succ twist x y z +
    preAltAssocRight prec succ twist x z y = 0
  /-- Third Hom-pre-alternative identity `as^ℓ(x, y, z) + as^m(x, z, y) = 0`. -/
  ax3 : ∀ x y z : A, preAltAssocLeft prec succ twist x y z +
    preAltAssocMid prec succ twist x z y = 0
  /-- Fourth Hom-pre-alternative identity `as^ℓ(x, y, z) + as^ℓ(y, x, z) = 0`. -/
  ax4 : ∀ x y z : A, preAltAssocLeft prec succ twist x y z +
    preAltAssocLeft prec succ twist y x z = 0

section AlgebraicOps

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

namespace HomPreAlternativeAlgebra

/-- Multiplicativity `α(x ≺ y) = α(x) ≺ α(y)`. -/
@[simp, grind =]
theorem map_prec (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.twist (P.prec x y) = P.prec (P.twist x) (P.twist y) := P.map_prec' x y

/-- Multiplicativity `α(x ≻ y) = α(x) ≻ α(y)`. -/
@[simp, grind =]
theorem map_succ (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.twist (P.succ x y) = P.succ (P.twist x) (P.twist y) := P.map_succ' x y

/-- Total Hom-alternative multiplication `x * y = x ≺ y + x ≻ y`. -/
def totalMul (P : HomPreAlternativeAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  P.prec + P.succ

/-- Evaluation of `totalMul`: `x * y = x ≺ y + x ≻ y`. -/
@[simp, grind =]
theorem totalMul_apply (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.totalMul x y = P.prec x y + P.succ x y := rfl

/-- Multiplicativity of `totalMul` with respect to `twist`. -/
@[grind =]
theorem map_totalMul (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.twist (P.totalMul x y) = P.totalMul (P.twist x) (P.twist y) := by
  simp only [totalMul_apply, map_add, P.map_prec, P.map_succ]

/-- Right `α`-associator `as^r(x, y, z) = (x ≺ y) ≺ α(z) - α(x) ≺ (y * z)` of `P`. -/
def assocRight (P : HomPreAlternativeAlgebra R A) (x y z : A) : A :=
  preAltAssocRight P.prec P.succ P.twist x y z

/-- Definitional unfolding of `assocRight`. -/
theorem assocRight_def (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.assocRight x y z = P.prec (P.prec x y) (P.twist z) - P.prec (P.twist x) (P.totalMul y z) :=
  rfl

/-- Middle `α`-associator `as^m(x, y, z) = (x ≻ y) ≺ α(z) - α(x) ≻ (y ≺ z)` of `P`. -/
def assocMid (P : HomPreAlternativeAlgebra R A) (x y z : A) : A :=
  preAltAssocMid P.prec P.succ P.twist x y z

/-- Definitional unfolding of `assocMid`. -/
theorem assocMid_def (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.assocMid x y z = P.prec (P.succ x y) (P.twist z) - P.succ (P.twist x) (P.prec y z) := rfl

/-- Left `α`-associator `as^ℓ(x, y, z) = (x * y) ≻ α(z) - α(x) ≻ (y ≻ z)` of `P`. -/
def assocLeft (P : HomPreAlternativeAlgebra R A) (x y z : A) : A :=
  preAltAssocLeft P.prec P.succ P.twist x y z

/-- Definitional unfolding of `assocLeft`. -/
theorem assocLeft_def (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.assocLeft x y z = P.succ (P.totalMul x y) (P.twist z) - P.succ (P.twist x) (P.succ y z) :=
  rfl

/-- Underlying total `HomAlgebra` `(A, x * y := x ≺ y + x ≻ y, α)` of `P`. -/
def toHomAlgebra (P : HomPreAlternativeAlgebra R A) : HomAlgebra R A where
  twist := P.twist
  mul := P.totalMul
  map_mul' := P.map_totalMul

/-- Multiplication of `P.toHomAlgebra` is `P.totalMul`. -/
@[simp, grind =]
theorem toHomAlgebra_mul_apply (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.toHomAlgebra.mul x y = P.prec x y + P.succ x y := rfl

/-- Twisting map of `P.toHomAlgebra` is `P.twist`. -/
@[simp, grind =]
theorem toHomAlgebra_twist (P : HomPreAlternativeAlgebra R A) :
    P.toHomAlgebra.twist = P.twist := rfl

/-- Decomposition `homAssociator = assocRight + assocMid + assocLeft` on `P.toHomAlgebra`. -/
theorem toHomAlgebra_homAssociator_eq (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.toHomAlgebra.homAssociator x y z =
      P.assocRight x y z + P.assocMid x y z + P.assocLeft x y z := by
  simp only [HomAlgebra.homAssociator_def, toHomAlgebra_mul_apply, toHomAlgebra_twist,
    assocRight_def, assocMid_def, assocLeft_def, totalMul_apply, map_add, LinearMap.add_apply]
  abel

/-- Characteristic-free linearized left Hom-alternativity of `P.toHomAlgebra`. -/
theorem toHomAlgebra_homAssociator_swap_left (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.toHomAlgebra.homAssociator x y z + P.toHomAlgebra.homAssociator y x z = 0 := by
  have h1 := P.ax1 x y z
  have h2 := P.ax1 y x z
  have h4 := P.ax4 x y z
  rw [toHomAlgebra_homAssociator_eq, toHomAlgebra_homAssociator_eq]
  have hg :
      P.assocRight x y z + P.assocMid x y z + P.assocLeft x y z +
          (P.assocRight y x z + P.assocMid y x z + P.assocLeft y x z) =
        (P.assocRight x y z + P.assocMid y x z) +
          (P.assocRight y x z + P.assocMid x y z) +
          (P.assocLeft x y z + P.assocLeft y x z) := by abel
  rw [hg]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h4).trans (by abel)

/-- Characteristic-free linearized right Hom-alternativity of `P.toHomAlgebra`. -/
theorem toHomAlgebra_homAssociator_swap_right (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.toHomAlgebra.homAssociator x y z + P.toHomAlgebra.homAssociator x z y = 0 := by
  have h2 := P.ax2 x y z
  have h3 := P.ax3 x y z
  have h3' := P.ax3 x z y
  rw [toHomAlgebra_homAssociator_eq, toHomAlgebra_homAssociator_eq]
  have hg :
      P.assocRight x y z + P.assocMid x y z + P.assocLeft x y z +
          (P.assocRight x z y + P.assocMid x z y + P.assocLeft x z y) =
        (P.assocRight x y z + P.assocRight x z y) +
          (P.assocLeft x y z + P.assocMid x z y) +
          (P.assocLeft x z y + P.assocMid x y z) := by abel
  rw [hg]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h2 h3) h3').trans (by abel)

/-- When `2` is invertible in `R`, the total multiplication `(A, ≺ + ≻, α)` of any
`HomPreAlternativeAlgebra` satisfies `HomAlgebra.IsHomAlternative`. -/
instance isHomAlternative_toHomAlgebra (P : HomPreAlternativeAlgebra R A) [Invertible (2 : R)] :
    P.toHomAlgebra.IsHomAlternative where
  left_hom_alt x y := eq_zero_of_add_self (R := R) (P.toHomAlgebra_homAssociator_swap_left x x y)
  right_hom_alt x y := eq_zero_of_add_self (R := R) (P.toHomAlgebra_homAssociator_swap_right x y y)

/-- Associated Hom-pre-Malcev product `x · y := x ≻ y - y ≺ x` of a `HomPreAlternativeAlgebra`. -/
def dotMul (P : HomPreAlternativeAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  P.succ - P.prec.flip

/-- Evaluation of `dotMul`: `x · y = x ≻ y - y ≺ x`. -/
@[simp, grind =]
theorem dotMul_apply (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.dotMul x y = P.succ x y - P.prec y x := rfl

private def preLieDef (P : HomPreAlternativeAlgebra R A) (u v w : A) : A :=
  P.dotMul (P.dotMul u v - P.dotMul v u) (P.twist w) -
    P.dotMul (P.twist u) (P.dotMul v w) + P.dotMul (P.twist v) (P.dotMul u w)

private lemma preLieDef_eq_six_assocLeft (P : HomPreAlternativeAlgebra R A) (x y z : A) :
    P.preLieDef x y z = (6 : ℕ) • P.assocLeft x y z := by
  have hdec : P.preLieDef x y z =
      P.assocLeft x y z - P.assocLeft y x z + P.assocMid y z x - P.assocMid x z y +
        P.assocRight z x y - P.assocRight z y x := by
    simp only [preLieDef, dotMul_apply, assocLeft_def, assocMid_def, assocRight_def,
      totalMul_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  have h4 : P.assocLeft y x z = -P.assocLeft x y z := eq_neg_of_add_eq_zero_right (P.ax4 x y z)
  have h3a : P.assocMid y z x = -P.assocLeft y x z := eq_neg_of_add_eq_zero_right (P.ax3 y x z)
  have h3b : P.assocMid x z y = -P.assocLeft x y z := eq_neg_of_add_eq_zero_right (P.ax3 x y z)
  have h1 : P.assocRight z x y = -P.assocMid x z y := eq_neg_of_add_eq_zero_left (P.ax1 z x y)
  have h2 : P.assocRight z y x = -P.assocRight z x y := eq_neg_of_add_eq_zero_right (P.ax2 z x y)
  rw [hdec, h2, h1, h3a, h3b, h4]
  abel

private def hpmVal1a (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  P.prec (P.succ (P.prec x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.prec y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.prec y z) (P.twist t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.prec z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.succ x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.succ y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.succ y z) (P.twist t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.succ z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist y) (P.twist z))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist y) (P.twist z))
    + P.prec (P.succ (P.twist y) (P.twist t)) (P.prec (P.twist z) (P.twist x))
    + P.prec (P.succ (P.twist y) (P.twist t)) (P.succ (P.twist z) (P.twist x))
    + P.succ (P.prec (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.prec (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    - P.succ (P.prec (P.twist x) (P.twist y)) (P.succ (P.twist z) (P.twist t))
    + P.succ (P.prec (P.twist y) (P.twist x)) (P.prec (P.twist t) (P.twist z))
    + P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.prec (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    - P.succ (P.prec (P.twist z) (P.twist x)) (P.prec (P.twist t) (P.twist y))
    + P.succ (P.succ (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.succ (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    - P.succ (P.succ (P.twist x) (P.twist y)) (P.succ (P.twist z) (P.twist t))
    + P.succ (P.succ (P.twist y) (P.twist x)) (P.prec (P.twist t) (P.twist z))
    + P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.succ (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    - P.succ (P.succ (P.twist z) (P.twist x)) (P.prec (P.twist t) (P.twist y))
    - P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.prec y z))
    - P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.succ y z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.prec z x))
    - P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.succ z x))

private def hpmVal1b (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  P.prec (P.prec (P.succ x t) (P.twist y)) (P.twist (P.twist z))
    + P.prec (P.prec (P.succ x t) (P.twist z)) (P.twist (P.twist y))
    - P.prec (P.succ (P.twist x) (P.prec t y)) (P.twist (P.twist z))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist y) (P.twist z))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist z) (P.twist y))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist y) (P.twist z))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist z) (P.twist y))
    - P.prec (P.succ (P.twist y) (P.prec t z)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x))
    + P.succ (P.prec (P.twist x) (P.twist y)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.prec (P.twist y) (P.twist x)) (P.prec (P.twist t) (P.twist z))
    + (2 : ℕ) • (P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.prec (P.twist z) (P.twist x)) (P.prec (P.twist t) (P.twist y))
    + P.succ (P.succ (P.twist x) (P.twist y)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.succ (P.twist y) (P.twist x)) (P.prec (P.twist t) (P.twist z))
    + (2 : ℕ) • (P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.succ (P.twist z) (P.twist x)) (P.prec (P.twist t) (P.twist y))
    + P.succ (P.twist (P.twist x)) (P.prec (P.prec t y) (P.twist z))
    - P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.prec (P.prec t z) (P.twist x))
    - P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.prec t z))
    - (2 : ℕ) • (P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t)))
    - P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.prec t y))

private def hpmVal1 (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  P.prec (P.prec (P.succ x t) (P.twist y)) (P.twist (P.twist z))
    + P.prec (P.prec (P.succ x t) (P.twist z)) (P.twist (P.twist y))
    + P.prec (P.succ (P.prec x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.prec y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.prec y z) (P.twist t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.prec z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.succ x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.succ y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.succ y z) (P.twist t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.succ z x) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.twist x) (P.prec t y)) (P.twist (P.twist z))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist z) (P.twist y))
    - P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist z) (P.twist y))
    - P.prec (P.succ (P.twist y) (P.prec t z)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist y) (P.twist t)) (P.prec (P.twist z) (P.twist x))
    + P.prec (P.succ (P.twist y) (P.twist t)) (P.succ (P.twist z) (P.twist x))
    + P.succ (P.prec (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.prec (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    + (3 : ℕ) • (P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    - P.succ (P.prec (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    + P.succ (P.succ (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.succ (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    + (3 : ℕ) • (P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    - P.succ (P.succ (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    + P.succ (P.twist (P.twist x)) (P.prec (P.prec t y) (P.twist z))
    - P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.prec y z))
    - P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.succ y z))
    - P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.prec (P.prec t z) (P.twist x))
    - P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x))
    - P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.prec z x))
    - P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.succ z x))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.prec t z))
    - (2 : ℕ) • (P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t)))
    - P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.prec t y))

private def hpmVal2a (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  -(P.prec (P.prec (P.succ x t) (P.twist z)) (P.twist (P.twist y)))
    + P.prec (P.prec (P.succ y t) (P.twist z)) (P.twist (P.twist x))
    - P.prec (P.succ (P.twist x) (P.succ y t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist z) (P.twist y))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist z) (P.twist y))
    + P.prec (P.succ (P.twist y) (P.succ x t)) (P.twist (P.twist z))
    - (2 : ℕ) • (P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x)))
    - P.prec (P.succ (P.twist y) (P.twist t)) (P.prec (P.twist z) (P.twist x))
    - P.prec (P.succ (P.twist y) (P.twist t)) (P.succ (P.twist z) (P.twist x))
    - P.prec (P.succ (P.twist z) (P.succ x t)) (P.twist (P.twist y))
    - (2 : ℕ) • (P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.prec (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    - (2 : ℕ) • (P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.succ (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    + P.succ (P.twist (P.twist x)) (P.prec (P.succ y t) (P.twist z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.succ x t) (P.twist z))
    + (2 : ℕ) • (P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x)))
    + (2 : ℕ) • (P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t)))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.succ x t))
    + P.succ (P.twist (P.twist z)) (P.prec (P.succ x t) (P.twist y))

private def hpmVal2b (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  -(P.prec (P.prec (P.succ y t) (P.twist z)) (P.twist (P.twist x)))
    - P.prec (P.succ (P.prec x z) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.prec y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.prec z x) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.succ x z) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.succ y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.succ z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist x) (P.succ z t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist y) (P.prec t z)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist z) (P.succ x t)) (P.twist (P.twist y))
    - P.succ (P.twist (P.twist x)) (P.prec (P.prec t y) (P.twist z))
    - P.succ (P.twist (P.twist x)) (P.prec (P.succ y t) (P.twist z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.prec y z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.succ y z))
    + P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.prec t z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.succ (P.prec x z) (P.twist t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.succ x z) (P.twist t))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.prec t x))

private def hpmVal2c (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  -(P.prec (P.prec (P.succ x t) (P.twist y)) (P.twist (P.twist z)))
    + P.prec (P.succ (P.prec y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.succ y x) (P.twist t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist x) (P.prec t y)) (P.twist (P.twist z))
    - P.prec (P.succ (P.twist y) (P.succ x t)) (P.twist (P.twist z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.prec t z) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.succ x t) (P.twist z))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.prec z x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.succ z x))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.prec t z))
    - P.succ (P.twist (P.twist z)) (P.prec (P.succ x t) (P.twist y))
    - P.succ (P.twist (P.twist z)) (P.succ (P.prec x y) (P.twist t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.succ x y) (P.twist t))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.prec t y))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.succ y t))

private def hpmVal2bc (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  -(P.prec (P.prec (P.succ x t) (P.twist y)) (P.twist (P.twist z)))
    - P.prec (P.prec (P.succ y t) (P.twist z)) (P.twist (P.twist x))
    - P.prec (P.succ (P.prec x z) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.prec y x) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.prec y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.prec z x) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.succ x z) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.succ y x) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.succ y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.succ z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist x) (P.prec t y)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist x) (P.succ z t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist y) (P.prec t z)) (P.twist (P.twist x))
    - P.prec (P.succ (P.twist y) (P.succ x t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x))
    + P.prec (P.succ (P.twist z) (P.succ x t)) (P.twist (P.twist y))
    - P.succ (P.twist (P.twist x)) (P.prec (P.prec t y) (P.twist z))
    - P.succ (P.twist (P.twist x)) (P.prec (P.succ y t) (P.twist z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.prec y z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.succ y z))
    + P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.prec t z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.prec t z) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.succ x t) (P.twist z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.prec z x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.succ z x))
    + P.succ (P.twist (P.twist y)) (P.succ (P.prec x z) (P.twist t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.succ x z) (P.twist t))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.prec t z))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.prec t x))
    - P.succ (P.twist (P.twist z)) (P.prec (P.succ x t) (P.twist y))
    - P.succ (P.twist (P.twist z)) (P.succ (P.prec x y) (P.twist t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.succ x y) (P.twist t))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.prec t y))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.succ y t))

private def hpmVal2 (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  -(P.prec (P.prec (P.succ x t) (P.twist y)) (P.twist (P.twist z)))
    - P.prec (P.prec (P.succ x t) (P.twist z)) (P.twist (P.twist y))
    - P.prec (P.succ (P.prec x z) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.prec y x) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.prec y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.prec z x) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.succ x z) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.succ y x) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.succ y z) (P.twist t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.succ z x) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist x) (P.prec t y)) (P.twist (P.twist z))
    - P.prec (P.succ (P.twist x) (P.succ y t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist x) (P.succ z t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.prec (P.twist z) (P.twist y))
    + P.prec (P.succ (P.twist x) (P.twist t)) (P.succ (P.twist z) (P.twist y))
    + P.prec (P.succ (P.twist y) (P.prec t z)) (P.twist (P.twist x))
    - P.prec (P.succ (P.twist y) (P.succ z t)) (P.twist (P.twist x))
    - P.prec (P.succ (P.twist y) (P.twist t)) (P.prec (P.twist z) (P.twist x))
    - P.prec (P.succ (P.twist y) (P.twist t)) (P.succ (P.twist z) (P.twist x))
    - (2 : ℕ) • (P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.prec (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    - (2 : ℕ) • (P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t)))
    + P.succ (P.succ (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    - P.succ (P.twist (P.twist x)) (P.prec (P.prec t y) (P.twist z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.prec y z))
    + P.succ (P.twist (P.twist x)) (P.prec (P.twist t) (P.succ y z))
    + P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.prec t z))
    - P.succ (P.twist (P.twist y)) (P.prec (P.prec t z) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.succ z t) (P.twist x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.prec z x))
    + P.succ (P.twist (P.twist y)) (P.prec (P.twist t) (P.succ z x))
    + P.succ (P.twist (P.twist y)) (P.succ (P.prec x z) (P.twist t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.succ x z) (P.twist t))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.prec t z))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.prec t x))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.succ x t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.prec x y) (P.twist t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.succ x y) (P.twist t))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.prec t y))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.succ y t))

private def hpmValTgt (P : HomPreAlternativeAlgebra R A) (x y z t : A) : A :=
  P.prec (P.succ (P.prec x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.prec x z) (P.twist t)) (P.twist (P.twist y))
    + P.prec (P.succ (P.succ x y) (P.twist t)) (P.twist (P.twist z))
    - P.prec (P.succ (P.succ x z) (P.twist t)) (P.twist (P.twist y))
    - P.prec (P.succ (P.twist x) (P.succ y t)) (P.twist (P.twist z))
    + P.prec (P.succ (P.twist x) (P.succ z t)) (P.twist (P.twist y))
    + P.succ (P.prec (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.prec (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.prec (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    + P.succ (P.prec (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.prec (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    + P.succ (P.prec (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    + P.succ (P.succ (P.prec x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.prec y x) (P.twist z)) (P.twist (P.twist t))
    + P.succ (P.succ (P.succ x y) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.succ y x) (P.twist z)) (P.twist (P.twist t))
    - P.succ (P.succ (P.twist x) (P.twist y)) (P.prec (P.twist t) (P.twist z))
    + P.succ (P.succ (P.twist y) (P.twist x)) (P.succ (P.twist z) (P.twist t))
    - P.succ (P.succ (P.twist y) (P.twist z)) (P.prec (P.twist t) (P.twist x))
    + P.succ (P.succ (P.twist y) (P.twist z)) (P.succ (P.twist x) (P.twist t))
    + P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.prec t z))
    - P.succ (P.twist (P.twist x)) (P.succ (P.twist y) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.prec x z) (P.twist t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.succ x z) (P.twist t))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist x) (P.succ z t))
    + P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.prec t x))
    - P.succ (P.twist (P.twist y)) (P.succ (P.twist z) (P.succ x t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.prec x y) (P.twist t))
    - P.succ (P.twist (P.twist z)) (P.succ (P.succ x y) (P.twist t))
    + P.succ (P.twist (P.twist z)) (P.succ (P.twist x) (P.succ y t))

private lemma hpmVal1a_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal1a x y z t = 0 := by
  let s : A :=
    (preAltAssocLeft P.prec P.succ P.twist (P.totalMul x y) (P.twist z) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.totalMul x y) (P.twist t) (P.twist z)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.totalMul y z) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist x) (P.twist t) (P.totalMul y z)) -
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.totalMul y z) (P.twist t) +
      preAltAssocLeft P.prec P.succ P.twist (P.totalMul y z) (P.twist x) (P.twist t)) -
    (preAltAssocLeft P.prec P.succ P.twist (P.totalMul y x) (P.twist z) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.totalMul y x) (P.twist t) (P.twist z)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.totalMul y z) (P.twist x) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.totalMul y z) (P.twist t) (P.twist x)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.totalMul z x) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist y) (P.twist t) (P.totalMul z x)) -
    (preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.totalMul z x) (P.twist t) +
      preAltAssocLeft P.prec P.succ P.twist (P.totalMul z x) (P.twist y) (P.twist t)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.totalMul z x) (P.twist y) (P.twist t) +
      preAltAssocMid P.prec P.succ P.twist (P.totalMul z x) (P.twist t) (P.twist y))
  have hs : s = 0 := by
    dsimp [s]
    simp only [P.ax3, P.ax4, add_zero, sub_zero]
  rw [← hs]; dsimp [s, hpmVal1a]
  simp only [preAltAssocLeft, preAltAssocMid, map_add, LinearMap.add_apply, P.map_prec,
    P.map_succ]
  abel

private lemma hpmVal1b_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal1b x y z t = 0 := by
  let s : A :=
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.twist z) (P.dotMul y t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist x) (P.dotMul y t) (P.twist z)) -
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.twist z) (P.dotMul y t) +
      preAltAssocLeft P.prec P.succ P.twist (P.twist z) (P.twist x) (P.dotMul y t)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.twist x) (P.dotMul z t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist y) (P.dotMul z t) (P.twist x)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.twist y) (P.succ z t) +
      preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.twist x) (P.succ z t)) -
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.twist z) (P.succ y t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist x) (P.succ y t) (P.twist z)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist x) (P.twist z) (P.succ y t) +
      preAltAssocLeft P.prec P.succ P.twist (P.twist z) (P.twist x) (P.succ y t)) +
    (preAltAssocRight P.prec P.succ P.twist (P.succ x t) (P.twist y) (P.twist z) +
      preAltAssocRight P.prec P.succ P.twist (P.succ x t) (P.twist z) (P.twist y))
  have hs : s = 0 := by
    dsimp [s]
    simp only [P.ax2, P.ax3, P.ax4, add_zero, sub_zero]
  rw [← hs]; dsimp [s, hpmVal1b]
  simp only [preAltAssocRight, preAltAssocMid, preAltAssocLeft, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, P.map_prec, P.map_succ]
  abel

private lemma hpmVal2a_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal2a x y z t = 0 := by
  let s : A :=
    -(preAltAssocRight P.prec P.succ P.twist (P.succ x t) (P.twist z) (P.twist y) +
      preAltAssocMid P.prec P.succ P.twist (P.twist z) (P.succ x t) (P.twist y)) -
    (2 : ℕ) • (preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.twist x) (P.succ z t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist y) (P.succ z t) (P.twist x)) +
    (preAltAssocLeft P.prec P.succ P.twist (P.twist y) (P.twist z) (P.succ x t) +
      preAltAssocMid P.prec P.succ P.twist (P.twist y) (P.succ x t) (P.twist z)) -
    (preAltAssocRight P.prec P.succ P.twist (P.succ y t) (P.twist x) (P.twist z) +
      preAltAssocMid P.prec P.succ P.twist (P.twist x) (P.succ y t) (P.twist z)) +
    (preAltAssocRight P.prec P.succ P.twist (P.succ y t) (P.twist x) (P.twist z) +
      preAltAssocRight P.prec P.succ P.twist (P.succ y t) (P.twist z) (P.twist x))
  have hs : s = 0 := by
    dsimp [s]
    simp only [P.ax1, P.ax2, P.ax3, smul_zero, neg_zero, add_zero, sub_zero]
  rw [← hs]; dsimp [s, hpmVal2a]
  simp only [preAltAssocRight, preAltAssocMid, preAltAssocLeft, map_add, LinearMap.add_apply,
    P.map_succ]
  abel

private lemma hpmVal2b_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal2b x y z t = 0 := by
  let s : A :=
    -P.prec (preAltAssocLeft P.prec P.succ P.twist y z t +
      preAltAssocMid P.prec P.succ P.twist y t z) (P.twist (P.twist x)) -
    P.succ (P.twist (P.twist x)) (preAltAssocRight P.prec P.succ P.twist t y z +
      preAltAssocMid P.prec P.succ P.twist y t z) +
    P.succ (P.twist (P.twist y)) (preAltAssocLeft P.prec P.succ P.twist x z t +
      preAltAssocLeft P.prec P.succ P.twist z x t) -
    P.prec (preAltAssocLeft P.prec P.succ P.twist x z t +
      preAltAssocLeft P.prec P.succ P.twist z x t) (P.twist (P.twist y)) -
    P.succ (P.twist (P.twist y)) (preAltAssocLeft P.prec P.succ P.twist z x t +
      preAltAssocMid P.prec P.succ P.twist z t x)
  have hs : s = 0 := by
    dsimp [s]
    simp only [P.ax1, P.ax3, P.ax4, map_zero, LinearMap.zero_apply, neg_zero, add_zero, sub_zero]
  rw [← hs]; dsimp [s, hpmVal2b]
  simp only [preAltAssocRight, preAltAssocMid, preAltAssocLeft, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma hpmVal2c_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal2c x y z t = 0 := by
  let s : A :=
    P.succ (P.twist (P.twist y)) (preAltAssocRight P.prec P.succ P.twist t x z +
      preAltAssocMid P.prec P.succ P.twist x t z) -
    P.succ (P.twist (P.twist y)) (preAltAssocRight P.prec P.succ P.twist t x z +
      preAltAssocRight P.prec P.succ P.twist t z x) -
    P.succ (P.twist (P.twist z)) (preAltAssocLeft P.prec P.succ P.twist x y t +
      preAltAssocMid P.prec P.succ P.twist x t y) -
    P.prec (preAltAssocLeft P.prec P.succ P.twist x y t +
      preAltAssocMid P.prec P.succ P.twist x t y) (P.twist (P.twist z)) +
    P.prec (preAltAssocLeft P.prec P.succ P.twist x y t +
      preAltAssocLeft P.prec P.succ P.twist y x t) (P.twist (P.twist z))
  have hs : s = 0 := by
    dsimp [s]
    simp only [P.ax1, P.ax2, P.ax3, P.ax4, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
  rw [← hs]; dsimp [s, hpmVal2c]
  simp only [preAltAssocRight, preAltAssocMid, preAltAssocLeft, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma hpmVal1_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal1 x y z t = 0 := by
  have heq : P.hpmVal1 x y z t = P.hpmVal1a x y z t + P.hpmVal1b x y z t := by
    dsimp [hpmVal1, hpmVal1a, hpmVal1b]; abel
  rw [heq, P.hpmVal1a_eq_zero, P.hpmVal1b_eq_zero, add_zero]

private lemma hpmVal2bc_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal2bc x y z t = 0 := by
  have heq : P.hpmVal2bc x y z t = P.hpmVal2b x y z t + P.hpmVal2c x y z t := by
    dsimp [hpmVal2bc, hpmVal2b, hpmVal2c]; abel
  rw [heq, P.hpmVal2b_eq_zero, P.hpmVal2c_eq_zero, add_zero]

private lemma hpmVal2_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmVal2 x y z t = 0 := by
  have heq : P.hpmVal2 x y z t = P.hpmVal2a x y z t + P.hpmVal2bc x y z t := by
    dsimp [hpmVal2, hpmVal2a, hpmVal2bc]; abel
  rw [heq, P.hpmVal2a_eq_zero, P.hpmVal2bc_eq_zero, add_zero]

private lemma hpmValTgt_eq_zero (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.hpmValTgt x y z t = 0 := by
  have heq : P.hpmValTgt x y z t = P.hpmVal1 x y z t + P.hpmVal2 x y z t := by
    dsimp [hpmValTgt, hpmVal1, hpmVal2]; abel
  rw [heq, P.hpmVal1_eq_zero, P.hpmVal2_eq_zero, add_zero]

private lemma assocLeft_hpm_core (P : HomPreAlternativeAlgebra R A) (x y z t : A) :
    P.assocLeft (P.twist y) (P.twist z) (P.dotMul x t) +
      P.assocLeft (P.dotMul x y - P.dotMul y x) (P.twist z) (P.twist t) +
      P.assocLeft (P.twist x) (P.twist y) (P.dotMul z t) -
      P.dotMul (P.twist (P.twist z)) (P.assocLeft x y t) +
      P.dotMul (P.twist (P.twist y)) (P.assocLeft x z t) = 0 := by
  have heq :
      P.assocLeft (P.twist y) (P.twist z) (P.dotMul x t) +
        P.assocLeft (P.dotMul x y - P.dotMul y x) (P.twist z) (P.twist t) +
        P.assocLeft (P.twist x) (P.twist y) (P.dotMul z t) -
        P.dotMul (P.twist (P.twist z)) (P.assocLeft x y t) +
        P.dotMul (P.twist (P.twist y)) (P.assocLeft x z t) = P.hpmValTgt x y z t := by
    dsimp [hpmValTgt]
    simp only [assocLeft_def, totalMul_apply, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, P.map_prec, P.map_succ]
    abel
  rw [heq, P.hpmValTgt_eq_zero]

/-- **Passage from Hom-pre-alternative to Hom-pre-Malcev algebras**: every multiplicative
`HomPreAlternativeAlgebra` `(A, ≺, ≻, α)` over an arbitrary commutative ring `R` induces a
multiplicative `HomPreMalcevAlgebra` `(A, x · y := x ≻ y - y ≺ x, α)`. -/
def toHomPreMalcevAlgebra (P : HomPreAlternativeAlgebra R A) : HomPreMalcevAlgebra R A where
  mul := P.dotMul
  twist := P.twist
  hom_pre_malcev x y z t := by
    have htw_dot : ∀ u v : A, P.twist (P.dotMul u v) = P.dotMul (P.twist u) (P.twist v) :=
      fun u v ↦ by simp only [dotMul_apply, map_sub, P.map_prec, P.map_succ]
    have hpl :
        P.dotMul (P.twist (P.dotMul y z - P.dotMul z y)) (P.twist (P.dotMul x t)) +
          P.dotMul (P.dotMul (P.dotMul x y - P.dotMul y x) (P.twist z) -
            P.dotMul (P.twist z) (P.dotMul x y - P.dotMul y x)) (P.twist (P.twist t)) +
          P.dotMul (P.twist (P.twist y))
            (P.dotMul (P.dotMul x z - P.dotMul z x) (P.twist t)) -
          P.dotMul (P.twist (P.twist x)) (P.dotMul (P.twist y) (P.dotMul z t)) +
          P.dotMul (P.twist (P.twist z)) (P.dotMul (P.twist x) (P.dotMul y t)) =
        P.preLieDef (P.twist y) (P.twist z) (P.dotMul x t) +
          P.preLieDef (P.dotMul x y - P.dotMul y x) (P.twist z) (P.twist t) +
          P.preLieDef (P.twist x) (P.twist y) (P.dotMul z t) -
          P.dotMul (P.twist (P.twist z)) (P.preLieDef x y t) +
          P.dotMul (P.twist (P.twist y)) (P.preLieDef x z t) := by
      dsimp only [preLieDef]
      simp only [htw_dot, map_sub, map_add, LinearMap.sub_apply]
      abel
    rw [hpl]
    simp only [preLieDef_eq_six_assocLeft, map_nsmul]
    have h6 :
        (6 : ℕ) • P.assocLeft (P.twist y) (P.twist z) (P.dotMul x t) +
          (6 : ℕ) • P.assocLeft (P.dotMul x y - P.dotMul y x) (P.twist z) (P.twist t) +
          (6 : ℕ) • P.assocLeft (P.twist x) (P.twist y) (P.dotMul z t) -
          (6 : ℕ) • P.dotMul (P.twist (P.twist z)) (P.assocLeft x y t) +
          (6 : ℕ) • P.dotMul (P.twist (P.twist y)) (P.assocLeft x z t) =
        (6 : ℕ) • (P.assocLeft (P.twist y) (P.twist z) (P.dotMul x t) +
          P.assocLeft (P.dotMul x y - P.dotMul y x) (P.twist z) (P.twist t) +
          P.assocLeft (P.twist x) (P.twist y) (P.dotMul z t) -
          P.dotMul (P.twist (P.twist z)) (P.assocLeft x y t) +
          P.dotMul (P.twist (P.twist y)) (P.assocLeft x z t)) := by abel
    rw [h6, P.assocLeft_hpm_core, smul_zero]

/-- Multiplication on `P.toHomPreMalcevAlgebra`: `x · y = x ≻ y - y ≺ x`. -/
@[simp, grind =]
theorem toHomPreMalcevAlgebra_mul_apply (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.toHomPreMalcevAlgebra.mul x y = P.succ x y - P.prec y x := rfl

/-- Twisting map on `P.toHomPreMalcevAlgebra`. -/
@[simp, grind =]
theorem toHomPreMalcevAlgebra_twist (P : HomPreAlternativeAlgebra R A) :
    P.toHomPreMalcevAlgebra.twist = P.twist := rfl

/-- Multiplicativity of `P.toHomPreMalcevAlgebra`. -/
theorem toHomPreMalcevAlgebra_isMultiplicative (P : HomPreAlternativeAlgebra R A) :
    P.toHomPreMalcevAlgebra.IsMultiplicative := fun x y ↦ by
  simp only [toHomPreMalcevAlgebra_mul_apply, toHomPreMalcevAlgebra_twist, map_sub, P.map_succ,
    P.map_prec]

/-- Commutator compatibility: `x · y - y · x = x * y - y * x` (`commutator` of `·` agrees with the
commutator of `totalMul`). -/
theorem toHomPreMalcevAlgebra_commutator_apply (P : HomPreAlternativeAlgebra R A) (x y : A) :
    P.toHomPreMalcevAlgebra.commutator x y = P.totalMul x y - P.totalMul y x := by
  simp only [HomPreMalcevAlgebra.commutator_apply, toHomPreMalcevAlgebra_mul_apply, totalMul_apply]
  abel

end HomPreAlternativeAlgebra

end AlgebraicOps

section PreAltRepDef

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- A *representation* `(V, L_≻, R_≻, L_≺, R_≺, β)` of a `HomPreAlternativeAlgebra`
`P = (A, ≺, ≻, α)` on an `R`-module `V`, satisfying twist compatibility and the ten
split-null-extension associator identities (with `L = L_≺ + L_≻`, `R = R_≺ + R_≻`, and
`x * y = x ≺ y + x ≻ y`). -/
@[ext]
structure HomPreAlternativeRep (P : HomPreAlternativeAlgebra R A) (V : Type w) [AddCommGroup V]
    [Module R V] where
  /-- Left action of `≻`: `L_succ : A →ₗ[R] Module.End R V`. -/
  L_succ : A →ₗ[R] Module.End R V
  /-- Right action of `≻`: `R_succ : A →ₗ[R] Module.End R V`. -/
  R_succ : A →ₗ[R] Module.End R V
  /-- Left action of `≺`: `L_prec : A →ₗ[R] Module.End R V`. -/
  L_prec : A →ₗ[R] Module.End R V
  /-- Right action of `≺`: `R_prec : A →ₗ[R] Module.End R V`. -/
  R_prec : A →ₗ[R] Module.End R V
  /-- Structure endomorphism `β : Module.End R V` on `V`. -/
  β : Module.End R V
  /-- Twist compatibility for `L_succ`: `β ∘ L_succ(x) = L_succ(α x) ∘ β`. -/
  comm_L_succ : ∀ x : A, β.comp (L_succ x) = (L_succ (P.twist x)).comp β
  /-- Twist compatibility for `R_succ`: `β ∘ R_succ(x) = R_succ(α x) ∘ β`. -/
  comm_R_succ : ∀ x : A, β.comp (R_succ x) = (R_succ (P.twist x)).comp β
  /-- Twist compatibility for `L_prec`: `β ∘ L_prec(x) = L_prec(α x) ∘ β`. -/
  comm_L_prec : ∀ x : A, β.comp (L_prec x) = (L_prec (P.twist x)).comp β
  /-- Twist compatibility for `R_prec`: `β ∘ R_prec(x) = R_prec(α x) ∘ β`. -/
  comm_R_prec : ∀ x : A, β.comp (R_prec x) = (R_prec (P.twist x)).comp β
  /-- First representation identity (`as^ℓ(x, y, v) + as^ℓ(y, x, v) = 0`). -/
  eq1 : ∀ x y : A,
    (L_succ (P.totalMul x y + P.totalMul y x)).comp β =
      (L_succ (P.twist x)).comp (L_succ y) + (L_succ (P.twist y)).comp (L_succ x)
  /-- Second representation identity (`as^ℓ(x, v, y) + as^ℓ(v, x, y) = 0`). -/
  eq2 : ∀ x y : A,
    (R_succ (P.twist y)).comp (L_prec x + L_succ x + (R_prec x + R_succ x)) =
      (L_succ (P.twist x)).comp (R_succ y) + (R_succ (P.succ x y)).comp β
  /-- Third representation identity (`as^r(v, x, y) + as^m(x, v, y) = 0`). -/
  eq3 : ∀ x y : A,
    (R_prec (P.twist y)).comp (L_succ x + R_prec x) =
      (L_succ (P.twist x)).comp (R_prec y) + (R_prec (P.totalMul x y)).comp β
  /-- Fourth representation identity (`as^r(x, v, y) + as^m(v, x, y) = 0`). -/
  eq4 : ∀ x y : A,
    (R_prec (P.twist y)).comp (L_prec x + R_succ x) =
      (L_prec (P.twist x)).comp (R_prec y + R_succ y) + (R_succ (P.prec x y)).comp β
  /-- Fifth representation identity (`as^r(y, x, v) + as^m(x, y, v) = 0`). -/
  eq5 : ∀ x y : A,
    (L_prec (P.prec y x + P.succ x y)).comp β =
      (L_prec (P.twist y)).comp (L_prec x + L_succ x) + (L_succ (P.twist x)).comp (L_prec y)
  /-- Sixth representation identity (`as^ℓ(y, x, v) + as^m(y, v, x) = 0`). -/
  eq6 : ∀ x y : A,
    (R_prec (P.twist x)).comp (L_succ y) + (L_succ (P.totalMul y x)).comp β =
      (L_succ (P.twist y)).comp (R_prec x) + (L_succ (P.twist y)).comp (L_succ x)
  /-- Seventh representation identity (`as^ℓ(v, x, y) + as^m(v, y, x) = 0`). -/
  eq7 : ∀ x y : A,
    (R_prec (P.twist x)).comp (R_succ y) + (R_succ (P.twist y)).comp (R_prec x + R_succ x) =
      (R_succ (P.prec y x + P.succ x y)).comp β
  /-- Eighth representation identity (`as^ℓ(y, v, x) + as^m(y, x, v) = 0`). -/
  eq8 : ∀ x y : A,
    (L_prec (P.succ y x)).comp β + (R_succ (P.twist x)).comp (L_prec y + L_succ y) =
      (L_succ (P.twist y)).comp (L_prec x) + (L_succ (P.twist y)).comp (R_succ x)
  /-- Ninth representation identity (`as^r(v, x, y) + as^r(v, y, x) = 0`). -/
  eq9 : ∀ x y : A,
    (R_prec (P.twist x)).comp (R_prec y) + (R_prec (P.twist y)).comp (R_prec x) =
      (R_prec (P.totalMul x y + P.totalMul y x)).comp β
  /-- Tenth representation identity (`as^r(x, y, v) + as^r(x, v, y) = 0`). -/
  eq10 : ∀ x y : A,
    (R_prec (P.twist y)).comp (L_prec x) + (L_prec (P.prec x y)).comp β =
      (L_prec (P.twist x)).comp (R_prec y + R_succ y + (L_prec y + L_succ y))

end PreAltRepDef

section PreAltRepOps

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

namespace HomPreAlternativeRep

variable {P : HomPreAlternativeAlgebra R A}

/-- Combined left action `L = L_prec + L_succ : A →ₗ[R] Module.End R V`. -/
def L (rep : HomPreAlternativeRep P V) : A →ₗ[R] Module.End R V :=
  rep.L_prec + rep.L_succ

/-- Combined right action `R = R_prec + R_succ : A →ₗ[R] Module.End R V`. -/
def R_act (rep : HomPreAlternativeRep P V) : A →ₗ[R] Module.End R V :=
  rep.R_prec + rep.R_succ

@[simp, grind =]
theorem comm_L_succ_apply (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.β (rep.L_succ x v) = rep.L_succ (P.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_L_succ x) v

@[simp, grind =]
theorem comm_R_succ_apply (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.β (rep.R_succ x v) = rep.R_succ (P.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_R_succ x) v

@[simp, grind =]
theorem comm_L_prec_apply (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.β (rep.L_prec x v) = rep.L_prec (P.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_L_prec x) v

@[simp, grind =]
theorem comm_R_prec_apply (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.β (rep.R_prec x v) = rep.R_prec (P.twist x) (rep.β v) :=
  LinearMap.congr_fun (rep.comm_R_prec x) v

end HomPreAlternativeRep

/-- Semidirect bilinear operation `((x, a), (y, b)) ↦ (x * y, L x b + R y a)` on `A × V`. -/
def semidirectPreAltOp (base : A →ₗ[R] A →ₗ[R] A) (L_op R_op : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun p :=
    { toFun q := (base p.1 q.1, L_op p.1 q.2 + R_op q.1 p.2)
      map_add' q₁ q₂ := by ext <;> simp [map_add]; abel
      map_smul' r q := by ext <;> simp [map_smul, smul_add] }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by ext <;> simp [map_add]; abel
  map_smul' r p := LinearMap.ext fun q ↦ by ext <;> simp [map_smul, smul_add]

@[simp, grind =]
theorem semidirectPreAltOp_fst (base : A →ₗ[R] A →ₗ[R] A) (L_op R_op : A →ₗ[R] Module.End R V)
    (p q : A × V) : (semidirectPreAltOp base L_op R_op p q).1 = base p.1 q.1 := rfl

@[simp, grind =]
theorem semidirectPreAltOp_snd (base : A →ₗ[R] A →ₗ[R] A) (L_op R_op : A →ₗ[R] Module.End R V)
    (p q : A × V) :
    (semidirectPreAltOp base L_op R_op p q).2 = L_op p.1 q.2 + R_op q.1 p.2 := rfl

private lemma semidirect_ax1_snd_decomp (P : HomPreAlternativeAlgebra R A)
    (Ls Rs Lp Rp : A →ₗ[R] Module.End R V) (β : Module.End R V) (p q r : A × V) :
    let pr := semidirectPreAltOp P.prec Lp Rp
    let su := semidirectPreAltOp P.succ Ls Rs
    let tw := P.twist.prodMap β
    (preAltAssocRight pr su tw p q r + preAltAssocMid pr su tw q p r).2 =
      (preAltAssocRight pr su tw (p.1, 0) (q.1, 0) (0, r.2) +
        preAltAssocMid pr su tw (q.1, 0) (p.1, 0) (0, r.2)).2 +
      (preAltAssocRight pr su tw (p.1, 0) (0, q.2) (r.1, 0) +
        preAltAssocMid pr su tw (0, q.2) (p.1, 0) (r.1, 0)).2 +
      (preAltAssocRight pr su tw (0, p.2) (q.1, 0) (r.1, 0) +
        preAltAssocMid pr su tw (q.1, 0) (0, p.2) (r.1, 0)).2 := by
  simp only [preAltAssocRight, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
    semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
    map_zero, LinearMap.zero_apply, map_add]
  abel

private lemma semidirect_ax2_snd_decomp (P : HomPreAlternativeAlgebra R A)
    (Ls Rs Lp Rp : A →ₗ[R] Module.End R V) (β : Module.End R V) (p q r : A × V) :
    let pr := semidirectPreAltOp P.prec Lp Rp
    let su := semidirectPreAltOp P.succ Ls Rs
    let tw := P.twist.prodMap β
    (preAltAssocRight pr su tw p q r + preAltAssocRight pr su tw p r q).2 =
      (preAltAssocRight pr su tw (p.1, 0) (q.1, 0) (0, r.2) +
        preAltAssocRight pr su tw (p.1, 0) (0, r.2) (q.1, 0)).2 +
      (preAltAssocRight pr su tw (p.1, 0) (0, q.2) (r.1, 0) +
        preAltAssocRight pr su tw (p.1, 0) (r.1, 0) (0, q.2)).2 +
      (preAltAssocRight pr su tw (0, p.2) (q.1, 0) (r.1, 0) +
        preAltAssocRight pr su tw (0, p.2) (r.1, 0) (q.1, 0)).2 := by
  simp only [preAltAssocRight, Prod.snd_add, Prod.snd_sub,
    semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
    map_zero, LinearMap.zero_apply, map_add]
  abel

private lemma semidirect_ax3_snd_decomp (P : HomPreAlternativeAlgebra R A)
    (Ls Rs Lp Rp : A →ₗ[R] Module.End R V) (β : Module.End R V) (p q r : A × V) :
    let pr := semidirectPreAltOp P.prec Lp Rp
    let su := semidirectPreAltOp P.succ Ls Rs
    let tw := P.twist.prodMap β
    (preAltAssocLeft pr su tw p q r + preAltAssocMid pr su tw p r q).2 =
      (preAltAssocLeft pr su tw (p.1, 0) (q.1, 0) (0, r.2) +
        preAltAssocMid pr su tw (p.1, 0) (0, r.2) (q.1, 0)).2 +
      (preAltAssocLeft pr su tw (p.1, 0) (0, q.2) (r.1, 0) +
        preAltAssocMid pr su tw (p.1, 0) (r.1, 0) (0, q.2)).2 +
      (preAltAssocLeft pr su tw (0, p.2) (q.1, 0) (r.1, 0) +
        preAltAssocMid pr su tw (0, p.2) (r.1, 0) (q.1, 0)).2 := by
  simp only [preAltAssocLeft, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
    semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
    map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply]
  abel

private lemma semidirect_ax4_snd_decomp (P : HomPreAlternativeAlgebra R A)
    (Ls Rs Lp Rp : A →ₗ[R] Module.End R V) (β : Module.End R V) (p q r : A × V) :
    let pr := semidirectPreAltOp P.prec Lp Rp
    let su := semidirectPreAltOp P.succ Ls Rs
    let tw := P.twist.prodMap β
    (preAltAssocLeft pr su tw p q r + preAltAssocLeft pr su tw q p r).2 =
      (preAltAssocLeft pr su tw (p.1, 0) (q.1, 0) (0, r.2) +
        preAltAssocLeft pr su tw (q.1, 0) (p.1, 0) (0, r.2)).2 +
      (preAltAssocLeft pr su tw (p.1, 0) (0, q.2) (r.1, 0) +
        preAltAssocLeft pr su tw (0, q.2) (p.1, 0) (r.1, 0)).2 +
      (preAltAssocLeft pr su tw (0, p.2) (q.1, 0) (r.1, 0) +
        preAltAssocLeft pr su tw (q.1, 0) (0, p.2) (r.1, 0)).2 := by
  simp only [preAltAssocLeft, Prod.snd_add, Prod.snd_sub,
    semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
    map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply]
  abel

/-- **Semidirect product characterization of Hom-pre-alternative representations**: for a
`HomPreAlternativeAlgebra` `P = (A, ≺, ≻, α)` and linear maps
`Ls, Rs, Lp, Rp : A →ₗ[R] Module.End R V` and `β : Module.End R V`, `(V, Ls, Rs, Lp, Rp, β)` forms
a `HomPreAlternativeRep P V` if and only if `(A × V, ≪, ≫, α × β)` (with
`(x, a) ≪ (y, b) = (x ≺ y, Lp x b + Rp y a)` and `(x, a) ≫ (y, b) = (x ≻ y, Ls x b + Rs y a)`) is
a `HomPreAlternativeAlgebra R (A × V)`. -/
theorem isHomPreAlternativeRep_iff_semidirect (P : HomPreAlternativeAlgebra R A)
    (Ls Rs Lp Rp : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    Nonempty { rep : HomPreAlternativeRep P V //
        rep.L_succ = Ls ∧ rep.R_succ = Rs ∧ rep.L_prec = Lp ∧ rep.R_prec = Rp ∧ rep.β = β } ↔
      Nonempty { E : HomPreAlternativeAlgebra R (A × V) //
        E.prec = semidirectPreAltOp P.prec Lp Rp ∧
          E.succ = semidirectPreAltOp P.succ Ls Rs ∧
          E.twist = P.twist.prodMap β } := by
  let pr := semidirectPreAltOp P.prec Lp Rp
  let su := semidirectPreAltOp P.succ Ls Rs
  let tw := P.twist.prodMap β
  have slot_ax1_yxv : ∀ x y : A, ∀ v : V,
      (preAltAssocRight pr su tw (y, 0) (x, 0) (0, v) +
        preAltAssocMid pr su tw (x, 0) (y, 0) (0, v)).2 =
      ((Lp (P.prec y x + P.succ x y)).comp β -
        ((Lp (P.twist y)).comp (Lp x + Ls x) + (Ls (P.twist x)).comp (Lp y))) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocRight, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel
  have slot_ax1_xvy : ∀ x y : A, ∀ v : V,
      (preAltAssocRight pr su tw (x, 0) (0, v) (y, 0) +
        preAltAssocMid pr su tw (0, v) (x, 0) (y, 0)).2 =
      ((Rp (P.twist y)).comp (Lp x + Rs x) -
        ((Lp (P.twist x)).comp (Rp y + Rs y) + (Rs (P.prec x y)).comp β)) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocRight, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]; abel
  have slot_ax1_vxy : ∀ x y : A, ∀ v : V,
      (preAltAssocRight pr su tw (0, v) (x, 0) (y, 0) +
        preAltAssocMid pr su tw (x, 0) (0, v) (y, 0)).2 =
      ((Rp (P.twist y)).comp (Ls x + Rp x) -
        ((Ls (P.twist x)).comp (Rp y) + (Rp (P.totalMul x y)).comp β)) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocRight, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
      HomPreAlternativeAlgebra.totalMul_apply, map_zero, LinearMap.zero_apply, map_add,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel
  have slot_ax2_xyv : ∀ x y : A, ∀ v : V,
      (preAltAssocRight pr su tw (x, 0) (y, 0) (0, v) +
        preAltAssocRight pr su tw (x, 0) (0, v) (y, 0)).2 =
      ((Rp (P.twist y)).comp (Lp x) + (Lp (P.prec x y)).comp β -
        (Lp (P.twist x)).comp (Rp y + Rs y + (Lp y + Ls y))) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocRight, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]; abel
  have slot_ax2_vxy : ∀ x y : A, ∀ v : V,
      (preAltAssocRight pr su tw (0, v) (x, 0) (y, 0) +
        preAltAssocRight pr su tw (0, v) (y, 0) (x, 0)).2 =
      ((Rp (P.twist x)).comp (Rp y) + (Rp (P.twist y)).comp (Rp x) -
        (Rp (P.totalMul x y + P.totalMul y x)).comp β) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocRight, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
      HomPreAlternativeAlgebra.totalMul_apply, map_zero, LinearMap.zero_apply, map_add,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel
  have slot_ax3_yxv : ∀ x y : A, ∀ v : V,
      (preAltAssocLeft pr su tw (y, 0) (x, 0) (0, v) +
        preAltAssocMid pr su tw (y, 0) (0, v) (x, 0)).2 =
      ((Rp (P.twist x)).comp (Ls y) + (Ls (P.totalMul y x)).comp β -
        ((Ls (P.twist y)).comp (Rp x) + (Ls (P.twist y)).comp (Ls x))) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocLeft, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
      HomPreAlternativeAlgebra.totalMul_apply, map_zero, LinearMap.zero_apply, map_add,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel
  have slot_ax3_yvx : ∀ x y : A, ∀ v : V,
      (preAltAssocLeft pr su tw (y, 0) (0, v) (x, 0) +
        preAltAssocMid pr su tw (y, 0) (x, 0) (0, v)).2 =
      ((Lp (P.succ y x)).comp β + (Rs (P.twist x)).comp (Lp y + Ls y) -
        ((Ls (P.twist y)).comp (Lp x) + (Ls (P.twist y)).comp (Rs x))) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocLeft, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]; abel
  have slot_ax3_vxy : ∀ x y : A, ∀ v : V,
      (preAltAssocLeft pr su tw (0, v) (x, 0) (y, 0) +
        preAltAssocMid pr su tw (0, v) (y, 0) (x, 0)).2 =
      ((Rp (P.twist x)).comp (Rs y) + (Rs (P.twist y)).comp (Rp x + Rs x) -
        (Rs (P.prec y x + P.succ x y)).comp β) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocLeft, preAltAssocMid, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]; abel
  have slot_ax4_xyv : ∀ x y : A, ∀ v : V,
      (preAltAssocLeft pr su tw (x, 0) (y, 0) (0, v) +
        preAltAssocLeft pr su tw (y, 0) (x, 0) (0, v)).2 =
      ((Ls (P.totalMul x y + P.totalMul y x)).comp β -
        ((Ls (P.twist x)).comp (Ls y) + (Ls (P.twist y)).comp (Ls x))) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocLeft, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply,
      HomPreAlternativeAlgebra.totalMul_apply, map_zero, map_add, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]; abel
  have slot_ax4_xvy : ∀ x y : A, ∀ v : V,
      (preAltAssocLeft pr su tw (x, 0) (0, v) (y, 0) +
        preAltAssocLeft pr su tw (0, v) (x, 0) (y, 0)).2 =
      ((Rs (P.twist y)).comp (Lp x + Ls x + (Rp x + Rs x)) -
        ((Ls (P.twist x)).comp (Rs y) + (Rs (P.succ x y)).comp β)) v := fun x y v ↦ by
    simp only [pr, su, tw, preAltAssocLeft, Prod.snd_add, Prod.snd_sub,
      semidirectPreAltOp_fst, semidirectPreAltOp_snd, LinearMap.prodMap_apply, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]; abel
  constructor
  · rintro ⟨⟨rep, rfl, rfl, rfl, rfl, rfl⟩⟩
    refine ⟨⟨{
      prec := pr
      succ := su
      twist := tw
      map_prec' := fun p q ↦ by
        ext
        · exact P.map_prec p.1 q.1
        · simp [pr, tw, map_add]
      map_succ' := fun p q ↦ by
        ext
        · exact P.map_succ p.1 q.1
        · simp [su, tw, map_add]
      ax1 := fun p q r ↦ by
        ext
        · exact P.ax1 p.1 q.1 r.1
        · rw [semidirect_ax1_snd_decomp, slot_ax1_yxv q.1 p.1 r.2, slot_ax1_xvy p.1 r.1 q.2,
            slot_ax1_vxy q.1 r.1 p.2, sub_eq_zero.mpr (rep.eq5 q.1 p.1),
            sub_eq_zero.mpr (rep.eq4 p.1 r.1), sub_eq_zero.mpr (rep.eq3 q.1 r.1)]
          simp
      ax2 := fun p q r ↦ by
        ext
        · exact P.ax2 p.1 q.1 r.1
        · have hsym : (preAltAssocRight pr su tw (p.1, 0) (0, q.2) (r.1, 0) +
              preAltAssocRight pr su tw (p.1, 0) (r.1, 0) (0, q.2)).2 =
            (preAltAssocRight pr su tw (p.1, 0) (r.1, 0) (0, q.2) +
              preAltAssocRight pr su tw (p.1, 0) (0, q.2) (r.1, 0)).2 := by
            simp only [Prod.snd_add, add_comm]
          rw [semidirect_ax2_snd_decomp, hsym, slot_ax2_xyv p.1 q.1 r.2,
            slot_ax2_xyv p.1 r.1 q.2, slot_ax2_vxy q.1 r.1 p.2,
            sub_eq_zero.mpr (rep.eq10 p.1 q.1), sub_eq_zero.mpr (rep.eq10 p.1 r.1),
            sub_eq_zero.mpr (rep.eq9 q.1 r.1)]
          simp
      ax3 := fun p q r ↦ by
        ext
        · exact P.ax3 p.1 q.1 r.1
        · rw [semidirect_ax3_snd_decomp, slot_ax3_yxv q.1 p.1 r.2, slot_ax3_yvx r.1 p.1 q.2,
            slot_ax3_vxy q.1 r.1 p.2, sub_eq_zero.mpr (rep.eq6 q.1 p.1),
            sub_eq_zero.mpr (rep.eq8 r.1 p.1), sub_eq_zero.mpr (rep.eq7 q.1 r.1)]
          simp
      ax4 := fun p q r ↦ by
        ext
        · exact P.ax4 p.1 q.1 r.1
        · have hsym : (preAltAssocLeft pr su tw (0, p.2) (q.1, 0) (r.1, 0) +
              preAltAssocLeft pr su tw (q.1, 0) (0, p.2) (r.1, 0)).2 =
            (preAltAssocLeft pr su tw (q.1, 0) (0, p.2) (r.1, 0) +
              preAltAssocLeft pr su tw (0, p.2) (q.1, 0) (r.1, 0)).2 := by
            simp only [Prod.snd_add, add_comm]
          rw [semidirect_ax4_snd_decomp, hsym, slot_ax4_xyv p.1 q.1 r.2,
            slot_ax4_xvy p.1 r.1 q.2, slot_ax4_xvy q.1 r.1 p.2,
            sub_eq_zero.mpr (rep.eq1 p.1 q.1), sub_eq_zero.mpr (rep.eq2 p.1 r.1),
            sub_eq_zero.mpr (rep.eq2 q.1 r.1)]
          simp
    }, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨E, hpr, hsu, htw⟩⟩
    have eAx1 : ∀ p q r, preAltAssocRight pr su tw p q r + preAltAssocMid pr su tw q p r = 0 := by
      intro p q r
      have h := E.ax1 p q r
      change preAltAssocRight E.prec E.succ E.twist p q r +
        preAltAssocMid E.prec E.succ E.twist q p r = 0 at h
      simpa only [hpr, hsu, htw] using h
    have eAx2 : ∀ p q r, preAltAssocRight pr su tw p q r + preAltAssocRight pr su tw p r q = 0 := by
      intro p q r
      have h := E.ax2 p q r
      change preAltAssocRight E.prec E.succ E.twist p q r +
        preAltAssocRight E.prec E.succ E.twist p r q = 0 at h
      simpa only [hpr, hsu, htw] using h
    have eAx3 : ∀ p q r, preAltAssocLeft pr su tw p q r + preAltAssocMid pr su tw p r q = 0 := by
      intro p q r
      have h := E.ax3 p q r
      change preAltAssocLeft E.prec E.succ E.twist p q r +
        preAltAssocMid E.prec E.succ E.twist p r q = 0 at h
      simpa only [hpr, hsu, htw] using h
    have eAx4 : ∀ p q r, preAltAssocLeft pr su tw p q r + preAltAssocLeft pr su tw q p r = 0 := by
      intro p q r
      have h := E.ax4 p q r
      change preAltAssocLeft E.prec E.succ E.twist p q r +
        preAltAssocLeft E.prec E.succ E.twist q p r = 0 at h
      simpa only [hpr, hsu, htw] using h
    have emp : ∀ p q, tw (pr p q) = pr (tw p) (tw q) := by
      intro p q
      have h := E.map_prec' p q
      simpa only [hpr, htw] using h
    have ems : ∀ p q, tw (su p q) = su (tw p) (tw q) := by
      intro p q
      have h := E.map_succ' p q
      simpa only [hsu, htw] using h
    refine ⟨⟨{
      L_succ := Ls, R_succ := Rs, L_prec := Lp, R_prec := Rp, β := β
      comm_L_succ := fun x ↦ LinearMap.ext fun v ↦ by
        simpa [su, tw] using congrArg Prod.snd (ems (x, 0) (0, v))
      comm_R_succ := fun x ↦ LinearMap.ext fun v ↦ by
        simpa [su, tw] using congrArg Prod.snd (ems (0, v) (x, 0))
      comm_L_prec := fun x ↦ LinearMap.ext fun v ↦ by
        simpa [pr, tw] using congrArg Prod.snd (emp (x, 0) (0, v))
      comm_R_prec := fun x ↦ LinearMap.ext fun v ↦ by
        simpa [pr, tw] using congrArg Prod.snd (emp (0, v) (x, 0))
      eq1 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax4_xyv x y v; rw [eAx4, Prod.snd_zero] at hs; exact hs.symm
      eq2 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax4_xvy x y v; rw [eAx4, Prod.snd_zero] at hs; exact hs.symm
      eq3 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax1_vxy x y v; rw [eAx1, Prod.snd_zero] at hs; exact hs.symm
      eq4 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax1_xvy x y v; rw [eAx1, Prod.snd_zero] at hs; exact hs.symm
      eq5 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax1_yxv x y v; rw [eAx1, Prod.snd_zero] at hs; exact hs.symm
      eq6 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax3_yxv x y v; rw [eAx3, Prod.snd_zero] at hs; exact hs.symm
      eq7 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax3_vxy x y v; rw [eAx3, Prod.snd_zero] at hs; exact hs.symm
      eq8 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax3_yvx x y v; rw [eAx3, Prod.snd_zero] at hs; exact hs.symm
      eq9 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax2_vxy x y v; rw [eAx2, Prod.snd_zero] at hs; exact hs.symm
      eq10 := fun x y ↦ eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.zero_apply]
        have hs := slot_ax2_xyv x y v; rw [eAx2, Prod.snd_zero] at hs; exact hs.symm
    }, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **Semidirect product Hom-pre-alternative algebra** `A ⋉ V` associated to
`rep : HomPreAlternativeRep P V`. -/
def HomPreAlternativeRep.semidirectHomPreAlternativeAlgebra {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) : HomPreAlternativeAlgebra R (A × V) where
  prec := semidirectPreAltOp P.prec rep.L_prec rep.R_prec
  succ := semidirectPreAltOp P.succ rep.L_succ rep.R_succ
  twist := P.twist.prodMap rep.β
  map_prec' p q := by
    ext
    · exact P.map_prec p.1 q.1
    · simp [map_add]
  map_succ' p q := by
    ext
    · exact P.map_succ p.1 q.1
    · simp [map_add]
  ax1 := by
    obtain ⟨⟨E, h1, h2, h3⟩⟩ := (isHomPreAlternativeRep_iff_semidirect P
      rep.L_succ rep.R_succ rep.L_prec rep.R_prec rep.β).mp ⟨⟨rep, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro x y z
    have h := E.ax1 x y z
    simpa only [h1, h2, h3] using h
  ax2 := by
    obtain ⟨⟨E, h1, h2, h3⟩⟩ := (isHomPreAlternativeRep_iff_semidirect P
      rep.L_succ rep.R_succ rep.L_prec rep.R_prec rep.β).mp ⟨⟨rep, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro x y z
    have h := E.ax2 x y z
    simpa only [h1, h2, h3] using h
  ax3 := by
    obtain ⟨⟨E, h1, h2, h3⟩⟩ := (isHomPreAlternativeRep_iff_semidirect P
      rep.L_succ rep.R_succ rep.L_prec rep.R_prec rep.β).mp ⟨⟨rep, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro x y z
    have h := E.ax3 x y z
    simpa only [h1, h2, h3] using h
  ax4 := by
    obtain ⟨⟨E, h1, h2, h3⟩⟩ := (isHomPreAlternativeRep_iff_semidirect P
      rep.L_succ rep.R_succ rep.L_prec rep.R_prec rep.β).mp ⟨⟨rep, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro x y z
    have h := E.ax4 x y z
    simpa only [h1, h2, h3] using h

/-- **Regular representation** of a `HomPreAlternativeAlgebra` `P` on its underlying module `A`,
with `L_succ x y = x ≻ y`, `R_succ x y = y ≻ x`, `L_prec x y = x ≺ y`, `R_prec x y = y ≺ x`, and
`β = P.twist`. -/
def HomPreAlternativeAlgebra.regularRep (P : HomPreAlternativeAlgebra R A) :
    HomPreAlternativeRep P A where
  L_succ := P.succ
  R_succ := P.succ.flip
  L_prec := P.prec
  R_prec := P.prec.flip
  β := P.twist
  comm_L_succ x := LinearMap.ext fun y ↦ P.map_succ x y
  comm_R_succ x := LinearMap.ext fun y ↦ P.map_succ y x
  comm_L_prec x := LinearMap.ext fun y ↦ P.map_prec x y
  comm_R_prec x := LinearMap.ext fun y ↦ P.map_prec y x
  eq1 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax4 x y z
    simp only [preAltAssocLeft, map_add, LinearMap.add_apply] at h
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.comp_apply, map_add]
    rw [← h]; abel
  eq2 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax4 x z y
    simp only [preAltAssocLeft, map_add, LinearMap.add_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq3 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax1 z x y
    simp only [preAltAssocRight, preAltAssocMid, map_add] at h
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq4 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax1 x z y
    simp only [preAltAssocRight, preAltAssocMid, map_add] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq5 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax1 y x z
    simp only [preAltAssocRight, preAltAssocMid, map_add] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_add]
    rw [← h]; abel
  eq6 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax3 y x z
    simp only [preAltAssocLeft, preAltAssocMid, map_add, LinearMap.add_apply] at h
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq7 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax3 z x y
    simp only [preAltAssocLeft, preAltAssocMid, map_add, LinearMap.add_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq8 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax3 y z x
    simp only [preAltAssocLeft, preAltAssocMid, map_add, LinearMap.add_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq9 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax2 z x y
    simp only [preAltAssocRight, map_add] at h
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_add]
    rw [← h]; abel
  eq10 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := P.ax2 x y z
    simp only [preAltAssocRight, map_add] at h
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add]
    rw [← h]; abel

/-- **Hom-pre-alternative algebra induced by an $\mathcal{O}$-operator**: given
`rep : HomAlternativeRep H V` and `T : HomAlternativeOOperator rep`, `(V, ≺, ≻, β)` with
`a ≻ b = 𝔩(T a) b` and `a ≺ b = 𝔯(T b) a` is a `HomPreAlternativeAlgebra R V`. -/
def HomAlternativeOOperator.toHomPreAlternativeAlgebra {H : HomAlgebra R A}
    {rep : HomAlternativeRep H V} (T : HomAlternativeOOperator rep) :
    HomPreAlternativeAlgebra R V where
  prec := (rep.𝔯.comp T.toLinearMap).flip
  succ := rep.𝔩.comp T.toLinearMap
  twist := rep.β
  map_prec' a b := by
    change rep.β (rep.𝔯 (T b) a) = rep.𝔯 (T (rep.β b)) (rep.β a)
    rw [rep.comm_twist_right_apply, T.twist_apply]
  map_succ' a b := by
    change rep.β (rep.𝔩 (T a) b) = rep.𝔩 (T (rep.β a)) (rep.β b)
    rw [rep.comm_twist_left_apply, T.twist_apply]
  ax1 a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.mid_right_alt (T b) (T c)) a)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    have ht : T (rep.𝔯 (T c) b + rep.𝔩 (T b) c) = H.mul (T b) (T c) := by
      rw [add_comm]; exact (T.map_mul_eq b c).symm
    change rep.𝔯 (T (rep.β c)) (rep.𝔯 (T b) a) -
        rep.𝔯 (T (rep.𝔯 (T c) b + rep.𝔩 (T b) c)) (rep.β a) +
      (rep.𝔯 (T (rep.β c)) (rep.𝔩 (T b) a) - rep.𝔩 (T (rep.β b)) (rep.𝔯 (T c) a)) = 0
    rw [← T.twist_apply b, ← T.twist_apply c, ht, ← h]; abel
  ax2 a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.right_alt (T b) (T c)) a)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    have hbc : T (rep.𝔯 (T c) b + rep.𝔩 (T b) c) = H.mul (T b) (T c) := by
      rw [add_comm]; exact (T.map_mul_eq b c).symm
    have hcb : T (rep.𝔯 (T b) c + rep.𝔩 (T c) b) = H.mul (T c) (T b) := by
      rw [add_comm]; exact (T.map_mul_eq c b).symm
    change rep.𝔯 (T (rep.β c)) (rep.𝔯 (T b) a) -
        rep.𝔯 (T (rep.𝔯 (T c) b + rep.𝔩 (T b) c)) (rep.β a) +
      (rep.𝔯 (T (rep.β b)) (rep.𝔯 (T c) a) -
        rep.𝔯 (T (rep.𝔯 (T b) c + rep.𝔩 (T c) b)) (rep.β a)) = 0
    rw [← T.twist_apply b, ← T.twist_apply c, hbc, hcb, ← h]; abel
  ax3 a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.left_mid_alt (T a) (T b)) c)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    have hab : T (rep.𝔯 (T b) a + rep.𝔩 (T a) b) = H.mul (T a) (T b) := by
      rw [add_comm]; exact (T.map_mul_eq a b).symm
    change rep.𝔩 (T (rep.𝔯 (T b) a + rep.𝔩 (T a) b)) (rep.β c) -
        rep.𝔩 (T (rep.β a)) (rep.𝔩 (T b) c) +
      (rep.𝔯 (T (rep.β b)) (rep.𝔩 (T a) c) - rep.𝔩 (T (rep.β a)) (rep.𝔯 (T b) c)) = 0
    rw [← T.twist_apply a, ← T.twist_apply b, hab, ← h]; abel
  ax4 a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.left_alt (T a) (T b)) c)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    have hab : T (rep.𝔯 (T b) a + rep.𝔩 (T a) b) = H.mul (T a) (T b) := by
      rw [add_comm]; exact (T.map_mul_eq a b).symm
    have hba : T (rep.𝔯 (T a) b + rep.𝔩 (T b) a) = H.mul (T b) (T a) := by
      rw [add_comm]; exact (T.map_mul_eq b a).symm
    change rep.𝔩 (T (rep.𝔯 (T b) a + rep.𝔩 (T a) b)) (rep.β c) -
        rep.𝔩 (T (rep.β a)) (rep.𝔩 (T b) c) +
      (rep.𝔩 (T (rep.𝔯 (T a) b + rep.𝔩 (T b) a)) (rep.β c) -
        rep.𝔩 (T (rep.β b)) (rep.𝔩 (T a) c)) = 0
    rw [← T.twist_apply a, ← T.twist_apply b, hab, hba, ← h]; abel

/-- Left-pointing product on `T.toHomPreAlternativeAlgebra`: `a ≺ b = 𝔯(T b) a`. -/
@[simp, grind =]
theorem HomAlternativeOOperator.toHomPreAlternativeAlgebra_prec_apply {H : HomAlgebra R A}
    {rep : HomAlternativeRep H V} (T : HomAlternativeOOperator rep) (a b : V) :
    T.toHomPreAlternativeAlgebra.prec a b = rep.𝔯 (T b) a := rfl

/-- Right-pointing product on `T.toHomPreAlternativeAlgebra`: `a ≻ b = 𝔩(T a) b`. -/
@[simp, grind =]
theorem HomAlternativeOOperator.toHomPreAlternativeAlgebra_succ_apply {H : HomAlgebra R A}
    {rep : HomAlternativeRep H V} (T : HomAlternativeOOperator rep) (a b : V) :
    T.toHomPreAlternativeAlgebra.succ a b = rep.𝔩 (T a) b := rfl

/-- Twisting map on `T.toHomPreAlternativeAlgebra`. -/
@[simp, grind =]
theorem HomAlternativeOOperator.toHomPreAlternativeAlgebra_twist {H : HomAlgebra R A}
    {rep : HomAlternativeRep H V} (T : HomAlternativeOOperator rep) :
    T.toHomPreAlternativeAlgebra.twist = rep.β := rfl

/-- **Compatibility of $\mathcal{O}$-operator Hom-pre-Malcev constructions**: when `H` is
Hom-alternative and `2` is invertible in `R`, the `HomPreMalcevAlgebra` `a · b = a ≻ b - b ≺ a`
associated to `T.toHomPreAlternativeAlgebra` coincides with
`T.toHomMalcevOOperator.toHomPreMalcevAlgebra`. -/
theorem HomAlternativeOOperator.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq
    {H : HomAlgebra R A} {rep : HomAlternativeRep H V} (T : HomAlternativeOOperator rep)
    [H.IsHomAlternative] [Invertible (2 : R)] :
    HomPreAlternativeAlgebra.toHomPreMalcevAlgebra T.toHomPreAlternativeAlgebra =
      T.toHomMalcevOOperator.toHomPreMalcevAlgebra := by
  ext a b <;> rfl

/-- **Hom-pre-alternative algebra induced by a weight-zero Rota-Baxter operator**: on a
Hom-alternative algebra `H = (A, *, α)`, `x ≺ y = x * R_op(y)` and `x ≻ y = R_op(x) * y` define a
`HomPreAlternativeAlgebra R A`. -/
def HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra {H : HomAlgebra R A} [H.IsHomAlternative]
    (R_op : HomAlternativeRotaBaxter H) : HomPreAlternativeAlgebra R A :=
  R_op.toHomAlternativeOOperator.toHomPreAlternativeAlgebra

/-- Left-pointing product on `R_op.toHomPreAlternativeAlgebra`: `x ≺ y = x * R_op(y)`. -/
@[simp, grind =]
theorem HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_prec_apply {H : HomAlgebra R A}
    [H.IsHomAlternative] (R_op : HomAlternativeRotaBaxter H) (x y : A) :
    R_op.toHomPreAlternativeAlgebra.prec x y = H.mul x (R_op y) := rfl

/-- Right-pointing product on `R_op.toHomPreAlternativeAlgebra`: `x ≻ y = R_op(x) * y`. -/
@[simp, grind =]
theorem HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_succ_apply {H : HomAlgebra R A}
    [H.IsHomAlternative] (R_op : HomAlternativeRotaBaxter H) (x y : A) :
    R_op.toHomPreAlternativeAlgebra.succ x y = H.mul (R_op x) y := rfl

/-- Twisting map on `R_op.toHomPreAlternativeAlgebra`. -/
@[simp, grind =]
theorem HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_twist {H : HomAlgebra R A}
    [H.IsHomAlternative] (R_op : HomAlternativeRotaBaxter H) :
    R_op.toHomPreAlternativeAlgebra.twist = H.twist := rfl

/-- **Compatibility of Rota-Baxter Hom-pre-Malcev constructions**: when `2` is invertible in `R`,
`x · y = x ≻ y - y ≺ x` on `R_op.toHomPreAlternativeAlgebra` coincides with
`R_op.toHomMalcevRotaBaxter.toHomPreMalcevAlgebra` (`x · y = [R_op x, y]`). -/
theorem HomAlternativeRotaBaxter.toHomPreAlternativeAlgebra_toHomPreMalcevAlgebra_eq
    {H : HomAlgebra R A} [H.IsHomAlternative] [Invertible (2 : R)]
    (R_op : HomAlternativeRotaBaxter H) :
    HomPreAlternativeAlgebra.toHomPreMalcevAlgebra R_op.toHomPreAlternativeAlgebra =
      R_op.toHomMalcevRotaBaxter.toHomPreMalcevAlgebra := by
  ext x y <;> rfl

end PreAltRepOps

end HomPreAlternative

end Papers.arxiv_2205_11002
