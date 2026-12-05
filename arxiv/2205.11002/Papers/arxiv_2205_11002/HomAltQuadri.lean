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

public import Papers.arxiv_2205_11002.HomPreAlt

/-!
# Hom-Alternative Quadri-Algebras, Morphisms, and Yau Twisting

Formalization of multiplicative Hom-alternative quadri-algebras, their horizontal and vertical
Hom-pre-alternative structures and total Hom-alternative structure, canonical horizontal bimodule
representations, morphisms, and endomorphism / Yau twisting from Section 5 (Definition 5.3,
Lemma 5.1, Proposition 5.3, and Remark 5.2) of Harrathi, Mabrouk, Ncib, and Silvestrov,
*Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `quadriSucc`, `quadriPrec`, `quadriVee`, `quadriWedge`, `quadriTotalMul`, `quadriAssocR`,
  `quadriAssocL`, `quadriAssocM`, `quadriAssocN`, `quadriAssocW`, `quadriAssocS`, `quadriAssocE`,
  `quadriAssocNE`, `quadriAssocSW`, `HomAlternativeQuadriAlgebra`, `HomAlternativeQuadriHom`:
  compass operations, nine $\alpha$-associators, Hom-alternative quadri-algebras, and morphisms.
- `HomAlternativeQuadriAlgebra.assocS_add_assocE`,
  `HomAlternativeQuadriAlgebra.horizontalPreAlt`, `HomAlternativeQuadriAlgebra.verticalPreAlt`,
  `HomAlternativeQuadriAlgebra.totalHomAlgebra`,
  `HomAlternativeQuadriAlgebra.isHomAlternative_totalHomAlgebra`,
  `HomAlternativeQuadriAlgebra.toHorizontalPreAltRep`: derived associator identity, horizontal and
  vertical Hom-pre-alternative structures, total Hom-alternative algebra, and canonical horizontal
  bimodule representation.
- `HomAlternativeQuadriAlgebra.twistByHom`, `HomAlternativeQuadriAlgebra.yauTwist`,
  `HomAlternativeQuadriAlgebra.yauTwistHom`: endomorphism twisting and functorial Yau twisting.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 5, lines 1151–1273):
  - Definition 5.3 and morphisms — `HomAlternativeQuadriAlgebra`,
    `HomAlternativeQuadriHom`
  - Lemma 5.1 — `HomAlternativeQuadriAlgebra.horizontalPreAlt`,
    `HomAlternativeQuadriAlgebra.verticalPreAlt`, `HomAlternativeQuadriAlgebra.totalHomAlgebra`,
    `HomAlternativeQuadriAlgebra.isHomAlternative_totalHomAlgebra`,
    `HomAlternativeQuadriAlgebra.toHorizontalPreAltRep`
  - Proposition 5.3 and Remark 5.2 — `HomAlternativeQuadriAlgebra.yauTwist`,
    `HomAlternativeQuadriAlgebra.yauTwistHom`, `HomAlternativeQuadriAlgebra.twistByHom`

## Formalization Notes

- In Lemma 5.1 (`arXiv:2205.11002v1`, line 1198), the vertical Hom-pre-alternative structure is
  denoted `(A, ∨, ∧, α)` in `(succ, prec)` order; as a `HomPreAlternativeAlgebra` `(prec, succ)`,
  `prec = ∧ = ↗ + ↖` and `succ = ∨ = ↘ + ↙` (`HomAlternativeQuadriAlgebra.verticalPreAlt`).
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

section QuadriOpsAndAssociators

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Derived east bilinear operation `x ≻ y = x ↗ y + x ↘ y` from `(↗, ↘)`. -/
def quadriSucc (ne se : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := ne + se

/-- Evaluation of `quadriSucc`: `x ≻ y = x ↗ y + x ↘ y`. -/
@[simp, grind =]
theorem quadriSucc_apply (ne se : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    quadriSucc ne se x y = ne x y + se x y := rfl

/-- Derived west bilinear operation `x ≺ y = x ↖ y + x ↙ y` from `(↖, ↙)`. -/
def quadriPrec (nw sw : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := nw + sw

/-- Evaluation of `quadriPrec`: `x ≺ y = x ↖ y + x ↙ y`. -/
@[simp, grind =]
theorem quadriPrec_apply (nw sw : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    quadriPrec nw sw x y = nw x y + sw x y := rfl

/-- Derived south bilinear operation `x ∨ y = x ↘ y + x ↙ y` from `(↘, ↙)`. -/
def quadriVee (se sw : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := se + sw

/-- Evaluation of `quadriVee`: `x ∨ y = x ↘ y + x ↙ y`. -/
@[simp, grind =]
theorem quadriVee_apply (se sw : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    quadriVee se sw x y = se x y + sw x y := rfl

/-- Derived north bilinear operation `x ∧ y = x ↗ y + x ↖ y` from `(↗, ↖)`. -/
def quadriWedge (ne nw : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := ne + nw

/-- Evaluation of `quadriWedge`: `x ∧ y = x ↗ y + x ↖ y`. -/
@[simp, grind =]
theorem quadriWedge_apply (ne nw : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    quadriWedge ne nw x y = ne x y + nw x y := rfl

/-- Total bilinear multiplication `x * y = x ↘ y + x ↗ y + x ↖ y + x ↙ y`. -/
def quadriTotalMul (nw sw ne se : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := se + ne + nw + sw

/-- Evaluation of `quadriTotalMul`: `x * y = x ↘ y + x ↗ y + x ↖ y + x ↙ y`. -/
@[simp, grind =]
theorem quadriTotalMul_apply (nw sw ne se : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    quadriTotalMul nw sw ne se x y = se x y + ne x y + nw x y + sw x y := rfl

/-- Horizontal decomposition `≻ + ≺ = *` of `quadriTotalMul`. -/
theorem quadriSucc_add_quadriPrec (nw sw ne se : A →ₗ[R] A →ₗ[R] A) :
    quadriSucc ne se + quadriPrec nw sw = quadriTotalMul nw sw ne se := by
  ext x y; simp only [LinearMap.add_apply, quadriSucc_apply, quadriPrec_apply,
    quadriTotalMul_apply]; abel

/-- Vertical decomposition `∨ + ∧ = *` of `quadriTotalMul`. -/
theorem quadriVee_add_quadriWedge (nw sw ne se : A →ₗ[R] A →ₗ[R] A) :
    quadriVee se sw + quadriWedge ne nw = quadriTotalMul nw sw ne se := by
  ext x y; simp only [LinearMap.add_apply, quadriVee_apply, quadriWedge_apply,
    quadriTotalMul_apply]; abel

/-- Right `α`-associator `(x ↖ y) ↖ α(z) - α(x) ↖ (y * z)`. -/
def quadriAssocR (nw sw ne se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  nw (nw x y) (twist z) - nw (twist x) (quadriTotalMul nw sw ne se y z)

/-- Left `α`-associator `(x * y) ↘ α(z) - α(x) ↘ (y ↘ z)`. -/
def quadriAssocL (nw sw ne se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  se (quadriTotalMul nw sw ne se x y) (twist z) - se (twist x) (se y z)

/-- Middle `α`-associator `(x ↘ y) ↖ α(z) - α(x) ↘ (y ↖ z)`. -/
def quadriAssocM (nw se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  nw (se x y) (twist z) - se (twist x) (nw y z)

/-- North `α`-associator `(x ↗ y) ↖ α(z) - α(x) ↗ (y ≺ z)`. -/
def quadriAssocN (nw sw ne : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  nw (ne x y) (twist z) - ne (twist x) (quadriPrec nw sw y z)

/-- West `α`-associator `(x ↙ y) ↖ α(z) - α(x) ↙ (y ∧ z)`. -/
def quadriAssocW (nw sw ne : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  nw (sw x y) (twist z) - sw (twist x) (quadriWedge ne nw y z)

/-- South `α`-associator `(x ≻ y) ↙ α(z) - α(x) ↘ (y ↙ z)`. -/
def quadriAssocS (sw ne se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  sw (quadriSucc ne se x y) (twist z) - se (twist x) (sw y z)

/-- East `α`-associator `(x ∨ y) ↗ α(z) - α(x) ↘ (y ↗ z)`. -/
def quadriAssocE (sw ne se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  ne (quadriVee se sw x y) (twist z) - se (twist x) (ne y z)

/-- North-east `α`-associator `(x ∧ y) ↗ α(z) - α(x) ↗ (y ≻ z)`. -/
def quadriAssocNE (nw ne se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  ne (quadriWedge ne nw x y) (twist z) - ne (twist x) (quadriSucc ne se y z)

/-- South-west `α`-associator `(x ≺ y) ↙ α(z) - α(x) ↙ (y ∨ z)`. -/
def quadriAssocSW (nw sw se : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z : A) : A :=
  sw (quadriPrec nw sw x y) (twist z) - sw (twist x) (quadriVee se sw y z)

end QuadriOpsAndAssociators

/-- A *multiplicative Hom-alternative quadri-algebra* `(A, ↖, ↙, ↗, ↘, α)` over a commutative
ring `R` satisfying multiplicativity and the nine $\alpha$-associator identities. -/
@[ext]
structure HomAlternativeQuadriAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- North-west bilinear multiplication `↖`. -/
  nw : A →ₗ[R] A →ₗ[R] A
  /-- South-west bilinear multiplication `↙`. -/
  sw : A →ₗ[R] A →ₗ[R] A
  /-- North-east bilinear multiplication `↗`. -/
  ne : A →ₗ[R] A →ₗ[R] A
  /-- South-east bilinear multiplication `↘`. -/
  se : A →ₗ[R] A →ₗ[R] A
  /-- Twisting linear endomorphism `α`. -/
  twist : A →ₗ[R] A
  /-- Multiplicativity of `α` with respect to `↖`. -/
  map_nw' : ∀ x y : A, twist (nw x y) = nw (twist x) (twist y)
  /-- Multiplicativity of `α` with respect to `↙`. -/
  map_sw' : ∀ x y : A, twist (sw x y) = sw (twist x) (twist y)
  /-- Multiplicativity of `α` with respect to `↗`. -/
  map_ne' : ∀ x y : A, twist (ne x y) = ne (twist x) (twist y)
  /-- Multiplicativity of `α` with respect to `↘`. -/
  map_se' : ∀ x y : A, twist (se x y) = se (twist x) (twist y)
  /-- Right-middle identity `(x, y, z)^r_α + (y, x, z)^m_α = 0`. -/
  ax_rm : ∀ x y z : A,
    quadriAssocR nw sw ne se twist x y z + quadriAssocM nw se twist y x z = 0
  /-- Right-right identity `(x, y, z)^r_α + (x, z, y)^r_α = 0`. -/
  ax_rr : ∀ x y z : A,
    quadriAssocR nw sw ne se twist x y z + quadriAssocR nw sw ne se twist x z y = 0
  /-- North-west identity `(x, y, z)^n_α + (y, x, z)^w_α = 0`. -/
  ax_nw : ∀ x y z : A,
    quadriAssocN nw sw ne twist x y z + quadriAssocW nw sw ne twist y x z = 0
  /-- North / north-east identity `(x, y, z)^n_α + (x, z, y)^{ne}_α = 0`. -/
  ax_nne : ∀ x y z : A,
    quadriAssocN nw sw ne twist x y z + quadriAssocNE nw ne se twist x z y = 0
  /-- North-east / east identity `(x, y, z)^{ne}_α + (y, x, z)^e_α = 0`. -/
  ax_nee : ∀ x y z : A,
    quadriAssocNE nw ne se twist x y z + quadriAssocE sw ne se twist y x z = 0
  /-- West / south-west identity `(x, y, z)^w_α + (x, z, y)^{sw}_α = 0`. -/
  ax_wsw : ∀ x y z : A,
    quadriAssocW nw sw ne twist x y z + quadriAssocSW nw sw se twist x z y = 0
  /-- South-west / south identity `(x, y, z)^{sw}_α + (y, x, z)^s_α = 0`. -/
  ax_sws : ∀ x y z : A,
    quadriAssocSW nw sw se twist x y z + quadriAssocS sw ne se twist y x z = 0
  /-- Middle-left identity `(x, y, z)^m_α + (x, z, y)^ℓ_α = 0`. -/
  ax_ml : ∀ x y z : A,
    quadriAssocM nw se twist x y z + quadriAssocL nw sw ne se twist x z y = 0
  /-- Left-left identity `(x, y, z)^ℓ_α + (y, x, z)^ℓ_α = 0`. -/
  ax_ll : ∀ x y z : A,
    quadriAssocL nw sw ne se twist x y z + quadriAssocL nw sw ne se twist y x z = 0

/-- Bundled morphism of `HomAlternativeQuadriAlgebra` structures. -/
@[ext]
structure HomAlternativeQuadriHom {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (Q₁ : HomAlternativeQuadriAlgebra R A) (Q₂ : HomAlternativeQuadriAlgebra R B) where
  /-- Underlying `R`-linear map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- Preservation of `↖`. -/
  map_nw' : ∀ x y : A, toLinearMap (Q₁.nw x y) = Q₂.nw (toLinearMap x) (toLinearMap y)
  /-- Preservation of `↙`. -/
  map_sw' : ∀ x y : A, toLinearMap (Q₁.sw x y) = Q₂.sw (toLinearMap x) (toLinearMap y)
  /-- Preservation of `↗`. -/
  map_ne' : ∀ x y : A, toLinearMap (Q₁.ne x y) = Q₂.ne (toLinearMap x) (toLinearMap y)
  /-- Preservation of `↘`. -/
  map_se' : ∀ x y : A, toLinearMap (Q₁.se x y) = Q₂.se (toLinearMap x) (toLinearMap y)
  /-- Intertwining with `twist`: `f(α₁(x)) = α₂(f(x))`. -/
  map_twist' : ∀ x : A, toLinearMap (Q₁.twist x) = Q₂.twist (toLinearMap x)

section QuadriAlgebraAPI

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

namespace HomAlternativeQuadriAlgebra

/-- Multiplicativity `α(x ↖ y) = α(x) ↖ α(y)`. -/
@[simp, grind =]
theorem map_nw (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.nw x y) = Q.nw (Q.twist x) (Q.twist y) := Q.map_nw' x y

/-- Multiplicativity `α(x ↙ y) = α(x) ↙ α(y)`. -/
@[simp, grind =]
theorem map_sw (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.sw x y) = Q.sw (Q.twist x) (Q.twist y) := Q.map_sw' x y

/-- Multiplicativity `α(x ↗ y) = α(x) ↗ α(y)`. -/
@[simp, grind =]
theorem map_ne (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.ne x y) = Q.ne (Q.twist x) (Q.twist y) := Q.map_ne' x y

/-- Multiplicativity `α(x ↘ y) = α(x) ↘ α(y)`. -/
@[simp, grind =]
theorem map_se (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.se x y) = Q.se (Q.twist x) (Q.twist y) := Q.map_se' x y

/-- East product `x ≻ y = x ↗ y + x ↘ y` of `Q`. -/
def succ (Q : HomAlternativeQuadriAlgebra R A) : A →ₗ[R] A →ₗ[R] A := quadriSucc Q.ne Q.se

/-- Evaluation of `Q.succ`: `x ≻ y = x ↗ y + x ↘ y`. -/
@[simp, grind =]
theorem succ_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.succ x y = Q.ne x y + Q.se x y := rfl

/-- West product `x ≺ y = x ↖ y + x ↙ y` of `Q`. -/
def prec (Q : HomAlternativeQuadriAlgebra R A) : A →ₗ[R] A →ₗ[R] A := quadriPrec Q.nw Q.sw

/-- Evaluation of `Q.prec`: `x ≺ y = x ↖ y + x ↙ y`. -/
@[simp, grind =]
theorem prec_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.prec x y = Q.nw x y + Q.sw x y := rfl

/-- South product `x ∨ y = x ↘ y + x ↙ y` of `Q`. -/
def vee (Q : HomAlternativeQuadriAlgebra R A) : A →ₗ[R] A →ₗ[R] A := quadriVee Q.se Q.sw

/-- Evaluation of `Q.vee`: `x ∨ y = x ↘ y + x ↙ y`. -/
@[simp, grind =]
theorem vee_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.vee x y = Q.se x y + Q.sw x y := rfl

/-- North product `x ∧ y = x ↗ y + x ↖ y` of `Q`. -/
def wedge (Q : HomAlternativeQuadriAlgebra R A) : A →ₗ[R] A →ₗ[R] A := quadriWedge Q.ne Q.nw

/-- Evaluation of `Q.wedge`: `x ∧ y = x ↗ y + x ↖ y`. -/
@[simp, grind =]
theorem wedge_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.wedge x y = Q.ne x y + Q.nw x y := rfl

/-- Total multiplication `x * y = x ↘ y + x ↗ y + x ↖ y + x ↙ y` of `Q`. -/
def totalMul (Q : HomAlternativeQuadriAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  quadriTotalMul Q.nw Q.sw Q.ne Q.se

/-- Evaluation of `Q.totalMul`: `x * y = x ↘ y + x ↗ y + x ↖ y + x ↙ y`. -/
@[simp, grind =]
theorem totalMul_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.totalMul x y = Q.se x y + Q.ne x y + Q.nw x y + Q.sw x y := rfl

/-- Horizontal decomposition `Q.succ + Q.prec = Q.totalMul`. -/
theorem succ_add_prec (Q : HomAlternativeQuadriAlgebra R A) : Q.succ + Q.prec = Q.totalMul :=
  quadriSucc_add_quadriPrec Q.nw Q.sw Q.ne Q.se

/-- Vertical decomposition `Q.vee + Q.wedge = Q.totalMul`. -/
theorem vee_add_wedge (Q : HomAlternativeQuadriAlgebra R A) : Q.vee + Q.wedge = Q.totalMul :=
  quadriVee_add_quadriWedge Q.nw Q.sw Q.ne Q.se

/-- Multiplicativity of `Q.succ` with respect to `Q.twist`. -/
@[grind =]
theorem map_succ (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.succ x y) = Q.succ (Q.twist x) (Q.twist y) := by
  simp only [succ_apply, map_add, Q.map_ne, Q.map_se]

/-- Multiplicativity of `Q.prec` with respect to `Q.twist`. -/
@[grind =]
theorem map_prec (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.prec x y) = Q.prec (Q.twist x) (Q.twist y) := by
  simp only [prec_apply, map_add, Q.map_nw, Q.map_sw]

/-- Multiplicativity of `Q.vee` with respect to `Q.twist`. -/
@[grind =]
theorem map_vee (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.vee x y) = Q.vee (Q.twist x) (Q.twist y) := by
  simp only [vee_apply, map_add, Q.map_se, Q.map_sw]

/-- Multiplicativity of `Q.wedge` with respect to `Q.twist`. -/
@[grind =]
theorem map_wedge (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.wedge x y) = Q.wedge (Q.twist x) (Q.twist y) := by
  simp only [wedge_apply, map_add, Q.map_ne, Q.map_nw]

/-- Multiplicativity of `Q.totalMul` with respect to `Q.twist`. -/
@[grind =]
theorem map_totalMul (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.twist (Q.totalMul x y) = Q.totalMul (Q.twist x) (Q.twist y) := by
  simp only [totalMul_apply, map_add, Q.map_se, Q.map_ne, Q.map_nw, Q.map_sw]

/-- Right `α`-associator of `Q`. -/
def assocR (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocR Q.nw Q.sw Q.ne Q.se Q.twist x y z
/-- Left `α`-associator of `Q`. -/
def assocL (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocL Q.nw Q.sw Q.ne Q.se Q.twist x y z
/-- Middle `α`-associator of `Q`. -/
def assocM (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocM Q.nw Q.se Q.twist x y z
/-- North `α`-associator of `Q`. -/
def assocN (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocN Q.nw Q.sw Q.ne Q.twist x y z
/-- West `α`-associator of `Q`. -/
def assocW (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocW Q.nw Q.sw Q.ne Q.twist x y z
/-- South `α`-associator of `Q`. -/
def assocS (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocS Q.sw Q.ne Q.se Q.twist x y z
/-- East `α`-associator of `Q`. -/
def assocE (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocE Q.sw Q.ne Q.se Q.twist x y z
/-- North-east `α`-associator of `Q`. -/
def assocNE (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocNE Q.nw Q.ne Q.se Q.twist x y z
/-- South-west `α`-associator of `Q`. -/
def assocSW (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) : A :=
  quadriAssocSW Q.nw Q.sw Q.se Q.twist x y z

/-- **Derived south-east associator identity**: `(y, x, z)^s_α + (y, z, x)^e_α = 0` holds
characteristic-free by telescoping `ax_sws`, `ax_wsw`, `ax_nw`, `ax_nne`, and `ax_nee`. -/
theorem assocS_add_assocE (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    Q.assocS y x z + Q.assocE y z x = 0 := by
  have h1 : Q.assocSW x y z + Q.assocS y x z = 0 := Q.ax_sws x y z
  have h2 : Q.assocW x z y + Q.assocSW x y z = 0 := Q.ax_wsw x z y
  have h3 : Q.assocN z x y + Q.assocW x z y = 0 := Q.ax_nw z x y
  have h4 : Q.assocN z x y + Q.assocNE z y x = 0 := Q.ax_nne z x y
  have h5 : Q.assocNE z y x + Q.assocE y z x = 0 := Q.ax_nee z y x
  have htel :
      Q.assocS y x z + Q.assocE y z x =
        (Q.assocSW x y z + Q.assocS y x z) - (Q.assocW x z y + Q.assocSW x y z) +
          (Q.assocN z x y + Q.assocW x z y) - (Q.assocN z x y + Q.assocNE z y x) +
          (Q.assocNE z y x + Q.assocE y z x) := by abel
  rw [htel, h1, h2, h3, h4, h5]; abel

private lemma horiz_assocRight_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocRight Q.prec Q.succ Q.twist x y z =
      Q.assocR x y z + Q.assocW x y z + Q.assocSW x y z := by
  change Q.prec (Q.prec x y) (Q.twist z) - Q.prec (Q.twist x) (Q.prec y z + Q.succ y z) =
    Q.assocR x y z + Q.assocW x y z + Q.assocSW x y z
  simp only [assocR, assocW, assocSW, quadriAssocR, quadriAssocW, quadriAssocSW, prec_apply,
    succ_apply, quadriPrec_apply, quadriWedge_apply, quadriVee_apply, quadriTotalMul_apply,
    map_add, LinearMap.add_apply]; abel

private lemma horiz_assocMid_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocMid Q.prec Q.succ Q.twist x y z =
      Q.assocM x y z + Q.assocN x y z + Q.assocS x y z := by
  change Q.prec (Q.succ x y) (Q.twist z) - Q.succ (Q.twist x) (Q.prec y z) =
    Q.assocM x y z + Q.assocN x y z + Q.assocS x y z
  simp only [assocM, assocN, assocS, quadriAssocM, quadriAssocN, quadriAssocS, prec_apply,
    succ_apply, quadriPrec_apply, quadriSucc_apply, map_add, LinearMap.add_apply]; abel

private lemma horiz_assocLeft_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocLeft Q.prec Q.succ Q.twist x y z =
      Q.assocL x y z + Q.assocE x y z + Q.assocNE x y z := by
  change Q.succ (Q.prec x y + Q.succ x y) (Q.twist z) - Q.succ (Q.twist x) (Q.succ y z) =
    Q.assocL x y z + Q.assocE x y z + Q.assocNE x y z
  simp only [assocL, assocE, assocNE, quadriAssocL, quadriAssocE, quadriAssocNE, prec_apply,
    succ_apply, quadriTotalMul_apply, quadriVee_apply, quadriWedge_apply, quadriSucc_apply,
    map_add, LinearMap.add_apply]; abel

/-- **Horizontal Hom-pre-alternative structure** `(A, ≺ = ↖ + ↙, ≻ = ↗ + ↘, α)` of `Q`. -/
def horizontalPreAlt (Q : HomAlternativeQuadriAlgebra R A) : HomPreAlternativeAlgebra R A where
  prec := Q.prec
  succ := Q.succ
  twist := Q.twist
  map_prec' := Q.map_prec
  map_succ' := Q.map_succ
  ax1 x y z := by
    have h1 : Q.assocR x y z + Q.assocM y x z = 0 := Q.ax_rm x y z
    have h2 : Q.assocN y x z + Q.assocW x y z = 0 := Q.ax_nw y x z
    have h3 : Q.assocSW x y z + Q.assocS y x z = 0 := Q.ax_sws x y z
    rw [Q.horiz_assocRight_eq, Q.horiz_assocMid_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax2 x y z := by
    have h1 : Q.assocR x y z + Q.assocR x z y = 0 := Q.ax_rr x y z
    have h2 : Q.assocW x y z + Q.assocSW x z y = 0 := Q.ax_wsw x y z
    have h3 : Q.assocW x z y + Q.assocSW x y z = 0 := Q.ax_wsw x z y
    rw [Q.horiz_assocRight_eq, Q.horiz_assocRight_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax3 x y z := by
    have h1 : Q.assocM x z y + Q.assocL x y z = 0 := Q.ax_ml x z y
    have h2 : Q.assocN x z y + Q.assocNE x y z = 0 := Q.ax_nne x z y
    have h3 : Q.assocS x z y + Q.assocE x y z = 0 := Q.assocS_add_assocE z x y
    rw [Q.horiz_assocLeft_eq, Q.horiz_assocMid_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax4 x y z := by
    have h1 : Q.assocL x y z + Q.assocL y x z = 0 := Q.ax_ll x y z
    have h2 : Q.assocNE x y z + Q.assocE y x z = 0 := Q.ax_nee x y z
    have h3 : Q.assocNE y x z + Q.assocE x y z = 0 := Q.ax_nee y x z
    rw [Q.horiz_assocLeft_eq, Q.horiz_assocLeft_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel

/-- Evaluation of `Q.horizontalPreAlt.prec`: `x ≺ y = x ↖ y + x ↙ y`. -/
@[simp, grind =]
theorem horizontalPreAlt_prec_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.horizontalPreAlt.prec x y = Q.nw x y + Q.sw x y := rfl

/-- Evaluation of `Q.horizontalPreAlt.succ`: `x ≻ y = x ↗ y + x ↘ y`. -/
@[simp, grind =]
theorem horizontalPreAlt_succ_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.horizontalPreAlt.succ x y = Q.ne x y + Q.se x y := rfl

/-- Twisting map of `Q.horizontalPreAlt`. -/
@[simp, grind =]
theorem horizontalPreAlt_twist (Q : HomAlternativeQuadriAlgebra R A) :
    Q.horizontalPreAlt.twist = Q.twist := rfl

private lemma vert_assocRight_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocRight Q.wedge Q.vee Q.twist x y z =
      Q.assocR x y z + Q.assocN x y z + Q.assocNE x y z := by
  change Q.wedge (Q.wedge x y) (Q.twist z) - Q.wedge (Q.twist x) (Q.wedge y z + Q.vee y z) =
    Q.assocR x y z + Q.assocN x y z + Q.assocNE x y z
  simp only [assocR, assocN, assocNE, quadriAssocR, quadriAssocN, quadriAssocNE, vee_apply,
    wedge_apply, quadriPrec_apply, quadriWedge_apply, quadriSucc_apply, quadriTotalMul_apply,
    map_add, LinearMap.add_apply]; abel

private lemma vert_assocMid_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocMid Q.wedge Q.vee Q.twist x y z =
      Q.assocM x y z + Q.assocW x y z + Q.assocE x y z := by
  change Q.wedge (Q.vee x y) (Q.twist z) - Q.vee (Q.twist x) (Q.wedge y z) =
    Q.assocM x y z + Q.assocW x y z + Q.assocE x y z
  simp only [assocM, assocW, assocE, quadriAssocM, quadriAssocW, quadriAssocE, vee_apply,
    wedge_apply, quadriWedge_apply, quadriVee_apply, map_add, LinearMap.add_apply]; abel

private lemma vert_assocLeft_eq (Q : HomAlternativeQuadriAlgebra R A) (x y z : A) :
    preAltAssocLeft Q.wedge Q.vee Q.twist x y z =
      Q.assocL x y z + Q.assocS x y z + Q.assocSW x y z := by
  change Q.vee (Q.wedge x y + Q.vee x y) (Q.twist z) - Q.vee (Q.twist x) (Q.vee y z) =
    Q.assocL x y z + Q.assocS x y z + Q.assocSW x y z
  simp only [assocL, assocS, assocSW, quadriAssocL, quadriAssocS, quadriAssocSW, vee_apply,
    wedge_apply, quadriTotalMul_apply, quadriSucc_apply, quadriPrec_apply, quadriVee_apply,
    map_add, LinearMap.add_apply]; abel

/-- **Vertical Hom-pre-alternative structure** `(A, prec := ∧ = ↗ + ↖, succ := ∨ = ↘ + ↙, α)`. -/
def verticalPreAlt (Q : HomAlternativeQuadriAlgebra R A) : HomPreAlternativeAlgebra R A where
  prec := Q.wedge
  succ := Q.vee
  twist := Q.twist
  map_prec' := Q.map_wedge
  map_succ' := Q.map_vee
  ax1 x y z := by
    have h1 : Q.assocR x y z + Q.assocM y x z = 0 := Q.ax_rm x y z
    have h2 : Q.assocN x y z + Q.assocW y x z = 0 := Q.ax_nw x y z
    have h3 : Q.assocNE x y z + Q.assocE y x z = 0 := Q.ax_nee x y z
    rw [Q.vert_assocRight_eq, Q.vert_assocMid_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax2 x y z := by
    have h1 : Q.assocR x y z + Q.assocR x z y = 0 := Q.ax_rr x y z
    have h2 : Q.assocN x y z + Q.assocNE x z y = 0 := Q.ax_nne x y z
    have h3 : Q.assocN x z y + Q.assocNE x y z = 0 := Q.ax_nne x z y
    rw [Q.vert_assocRight_eq, Q.vert_assocRight_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax3 x y z := by
    have h1 : Q.assocM x z y + Q.assocL x y z = 0 := Q.ax_ml x z y
    have h2 : Q.assocW x z y + Q.assocSW x y z = 0 := Q.ax_wsw x z y
    have h3 : Q.assocS x y z + Q.assocE x z y = 0 := Q.assocS_add_assocE y x z
    rw [Q.vert_assocLeft_eq, Q.vert_assocMid_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel
  ax4 x y z := by
    have h1 : Q.assocL x y z + Q.assocL y x z = 0 := Q.ax_ll x y z
    have h2 : Q.assocSW x y z + Q.assocS y x z = 0 := Q.ax_sws x y z
    have h3 : Q.assocSW y x z + Q.assocS x y z = 0 := Q.ax_sws y x z
    rw [Q.vert_assocLeft_eq, Q.vert_assocLeft_eq]
    have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    rw [add_zero, add_zero] at h; rw [← h]; abel

/-- Evaluation of `Q.verticalPreAlt.prec`: `x ∧ y = x ↗ y + x ↖ y`. -/
@[simp, grind =]
theorem verticalPreAlt_prec_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.verticalPreAlt.prec x y = Q.ne x y + Q.nw x y := rfl

/-- Evaluation of `Q.verticalPreAlt.succ`: `x ∨ y = x ↘ y + x ↙ y`. -/
@[simp, grind =]
theorem verticalPreAlt_succ_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.verticalPreAlt.succ x y = Q.se x y + Q.sw x y := rfl

/-- Twisting map of `Q.verticalPreAlt`. -/
@[simp, grind =]
theorem verticalPreAlt_twist (Q : HomAlternativeQuadriAlgebra R A) :
    Q.verticalPreAlt.twist = Q.twist := rfl

/-- **Total multiplicative `HomAlgebra`** `(A, * = ↘ + ↗ + ↖ + ↙, α)` of `Q`. -/
def totalHomAlgebra (Q : HomAlternativeQuadriAlgebra R A) : HomAlgebra R A where
  twist := Q.twist; mul := Q.totalMul; map_mul' := Q.map_totalMul

/-- Evaluation of multiplication on `Q.totalHomAlgebra`. -/
@[simp, grind =]
theorem totalHomAlgebra_mul_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.totalHomAlgebra.mul x y = Q.se x y + Q.ne x y + Q.nw x y + Q.sw x y := rfl

/-- Twisting map of `Q.totalHomAlgebra`. -/
@[simp, grind =]
theorem totalHomAlgebra_twist (Q : HomAlternativeQuadriAlgebra R A) :
    Q.totalHomAlgebra.twist = Q.twist := rfl

/-- Agreement `Q.totalHomAlgebra = Q.horizontalPreAlt.toHomAlgebra`. -/
theorem totalHomAlgebra_eq_horizontalPreAlt_toHomAlgebra (Q : HomAlternativeQuadriAlgebra R A) :
    Q.totalHomAlgebra = Q.horizontalPreAlt.toHomAlgebra := by
  refine HomAlgebra.ext rfl (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  simp only [totalHomAlgebra_mul_apply, HomPreAlternativeAlgebra.toHomAlgebra_mul_apply,
    horizontalPreAlt_prec_apply, horizontalPreAlt_succ_apply]; abel

/-- Agreement `Q.totalHomAlgebra = Q.verticalPreAlt.toHomAlgebra`. -/
theorem totalHomAlgebra_eq_verticalPreAlt_toHomAlgebra (Q : HomAlternativeQuadriAlgebra R A) :
    Q.totalHomAlgebra = Q.verticalPreAlt.toHomAlgebra := by
  refine HomAlgebra.ext rfl (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  simp only [totalHomAlgebra_mul_apply, HomPreAlternativeAlgebra.toHomAlgebra_mul_apply,
    verticalPreAlt_prec_apply, verticalPreAlt_succ_apply]; abel

/-- Characteristic-free linearized left Hom-alternativity of `Q.totalHomAlgebra`. -/
theorem totalHomAlgebra_homAssociator_swap_left (Q : HomAlternativeQuadriAlgebra R A)
    (x y z : A) :
    Q.totalHomAlgebra.homAssociator x y z + Q.totalHomAlgebra.homAssociator y x z = 0 := by
  rw [Q.totalHomAlgebra_eq_horizontalPreAlt_toHomAlgebra]
  exact Q.horizontalPreAlt.toHomAlgebra_homAssociator_swap_left x y z

/-- Characteristic-free linearized right Hom-alternativity of `Q.totalHomAlgebra`. -/
theorem totalHomAlgebra_homAssociator_swap_right (Q : HomAlternativeQuadriAlgebra R A)
    (x y z : A) :
    Q.totalHomAlgebra.homAssociator x y z + Q.totalHomAlgebra.homAssociator x z y = 0 := by
  rw [Q.totalHomAlgebra_eq_horizontalPreAlt_toHomAlgebra]
  exact Q.horizontalPreAlt.toHomAlgebra_homAssociator_swap_right x y z

/-- When `2` is invertible in `R`, `Q.totalHomAlgebra` `(A, *, α)` is Hom-alternative. -/
instance isHomAlternative_totalHomAlgebra (Q : HomAlternativeQuadriAlgebra R A)
    [Invertible (2 : R)] : Q.totalHomAlgebra.IsHomAlternative where
  left_hom_alt x y :=
    eq_zero_of_add_self (R := R) (Q.totalHomAlgebra_homAssociator_swap_left x x y)
  right_hom_alt x y :=
    eq_zero_of_add_self (R := R) (Q.totalHomAlgebra_homAssociator_swap_right x y y)

/-- **Canonical horizontal bimodule representation** `(A, L_≻, R_≻, L_≺, R_≺, α)` of
`Q.horizontalPreAlt` on `A`, with `L_≻(x) y = x ↘ y`, `R_≻(x) y = y ↗ x`,
`L_≺(x) y = x ↙ y`, `R_≺(x) y = y ↖ x`, and `β = α`. -/
def toHorizontalPreAltRep (Q : HomAlternativeQuadriAlgebra R A) :
    HomPreAlternativeRep Q.horizontalPreAlt A where
  L_succ := Q.se
  R_succ := Q.ne.flip
  L_prec := Q.sw
  R_prec := Q.nw.flip
  β := Q.twist
  comm_L_succ x := LinearMap.ext fun y ↦ Q.map_se x y
  comm_R_succ x := LinearMap.ext fun y ↦ Q.map_ne y x
  comm_L_prec x := LinearMap.ext fun y ↦ Q.map_sw x y
  comm_R_prec x := LinearMap.ext fun y ↦ Q.map_nw y x
  eq1 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_ll x y z
    simp only [quadriAssocL, quadriTotalMul_apply, HomPreAlternativeAlgebra.totalMul_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_succ_apply, horizontalPreAlt_twist,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq2 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_nee z x y
    simp only [quadriAssocNE, quadriAssocE, quadriWedge_apply, quadriSucc_apply, quadriVee_apply,
      horizontalPreAlt_succ_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq3 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_rm z x y
    simp only [quadriAssocR, quadriAssocM, quadriTotalMul_apply,
      HomPreAlternativeAlgebra.totalMul_apply, horizontalPreAlt_prec_apply,
      horizontalPreAlt_succ_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq4 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_nw z x y
    simp only [quadriAssocN, quadriAssocW, quadriPrec_apply, quadriWedge_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq5 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_sws y x z
    simp only [quadriAssocSW, quadriAssocS, quadriPrec_apply, quadriVee_apply, quadriSucc_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_succ_apply, horizontalPreAlt_twist,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq6 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_ml y z x
    simp only [quadriAssocM, quadriAssocL, quadriTotalMul_apply,
      HomPreAlternativeAlgebra.totalMul_apply, horizontalPreAlt_prec_apply,
      horizontalPreAlt_succ_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq7 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_nne z y x
    simp only [quadriAssocN, quadriAssocNE, quadriPrec_apply, quadriWedge_apply, quadriSucc_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_succ_apply, horizontalPreAlt_twist,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add] at h ⊢
    rw [← h]; abel
  eq8 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.assocS_add_assocE x y z
    simp only [assocS, assocE, quadriAssocS, quadriAssocE, quadriSucc_apply, quadriVee_apply,
      horizontalPreAlt_succ_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel
  eq9 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_rr z y x
    simp only [quadriAssocR, quadriTotalMul_apply, HomPreAlternativeAlgebra.totalMul_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_succ_apply, horizontalPreAlt_twist,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_add] at h ⊢
    rw [← h]; abel
  eq10 x y := eq_of_sub_eq_zero <| LinearMap.ext fun z ↦ by
    have h := Q.ax_wsw x z y
    simp only [quadriAssocW, quadriAssocSW, quadriWedge_apply, quadriPrec_apply, quadriVee_apply,
      horizontalPreAlt_prec_apply, horizontalPreAlt_twist, LinearMap.sub_apply,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      map_add] at h ⊢
    rw [← h]; abel

/-- Evaluation of `Q.toHorizontalPreAltRep.L_succ`: `L_≻(x) y = x ↘ y`. -/
@[simp, grind =]
theorem toHorizontalPreAltRep_L_succ_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHorizontalPreAltRep.L_succ x y = Q.se x y := rfl

/-- Evaluation of `Q.toHorizontalPreAltRep.R_succ`: `R_≻(x) y = y ↗ x`. -/
@[simp, grind =]
theorem toHorizontalPreAltRep_R_succ_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHorizontalPreAltRep.R_succ x y = Q.ne y x := rfl

/-- Evaluation of `Q.toHorizontalPreAltRep.L_prec`: `L_≺(x) y = x ↙ y`. -/
@[simp, grind =]
theorem toHorizontalPreAltRep_L_prec_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHorizontalPreAltRep.L_prec x y = Q.sw x y := rfl

/-- Evaluation of `Q.toHorizontalPreAltRep.R_prec`: `R_≺(x) y = y ↖ x`. -/
@[simp, grind =]
theorem toHorizontalPreAltRep_R_prec_apply (Q : HomAlternativeQuadriAlgebra R A) (x y : A) :
    Q.toHorizontalPreAltRep.R_prec x y = Q.nw y x := rfl

/-- Structure endomorphism `β` of `Q.toHorizontalPreAltRep`. -/
@[simp, grind =]
theorem toHorizontalPreAltRep_β (Q : HomAlternativeQuadriAlgebra R A) :
    Q.toHorizontalPreAltRep.β = Q.twist := rfl

end HomAlternativeQuadriAlgebra

namespace HomAlternativeQuadriHom

section Basic

variable {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}

/-- `FunLike` instance on `HomAlternativeQuadriHom`. -/
instance instFunLike : FunLike (HomAlternativeQuadriHom Q₁ Q₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomAlternativeQuadriHom`. -/
instance instLinearMapClass : LinearMapClass (HomAlternativeQuadriHom Q₁ Q₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Evaluation of `f.toLinearMap` coerces to `f`. -/
@[simp, grind =]
theorem toLinearMap_apply (f : HomAlternativeQuadriHom Q₁ Q₂) (x : A) :
    f.toLinearMap x = f x := rfl

/-- Preservation of `↖`: `f(x ↖ y) = f(x) ↖' f(y)`. -/
@[simp, grind =]
theorem map_nw (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.nw x y) = Q₂.nw (f x) (f y) := f.map_nw' x y

/-- Preservation of `↙`: `f(x ↙ y) = f(x) ↙' f(y)`. -/
@[simp, grind =]
theorem map_sw (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.sw x y) = Q₂.sw (f x) (f y) := f.map_sw' x y

/-- Preservation of `↗`: `f(x ↗ y) = f(x) ↗' f(y)`. -/
@[simp, grind =]
theorem map_ne (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.ne x y) = Q₂.ne (f x) (f y) := f.map_ne' x y

/-- Preservation of `↘`: `f(x ↘ y) = f(x) ↘' f(y)`. -/
@[simp, grind =]
theorem map_se (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.se x y) = Q₂.se (f x) (f y) := f.map_se' x y

/-- Intertwining with `twist`: `f(α₁(x)) = α₂(f(x))`. -/
@[simp, grind =]
theorem map_twist (f : HomAlternativeQuadriHom Q₁ Q₂) (x : A) :
    f (Q₁.twist x) = Q₂.twist (f x) := f.map_twist' x

/-- Preservation of derived `succ`. -/
@[grind =]
theorem map_succ (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.succ x y) = Q₂.succ (f x) (f y) := by
  simp only [HomAlternativeQuadriAlgebra.succ_apply, map_add, f.map_ne, f.map_se]

/-- Preservation of derived `prec`. -/
@[grind =]
theorem map_prec (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.prec x y) = Q₂.prec (f x) (f y) := by
  simp only [HomAlternativeQuadriAlgebra.prec_apply, map_add, f.map_nw, f.map_sw]

/-- Preservation of derived `vee`. -/
@[grind =]
theorem map_vee (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.vee x y) = Q₂.vee (f x) (f y) := by
  simp only [HomAlternativeQuadriAlgebra.vee_apply, map_add, f.map_se, f.map_sw]

/-- Preservation of derived `wedge`. -/
@[grind =]
theorem map_wedge (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.wedge x y) = Q₂.wedge (f x) (f y) := by
  simp only [HomAlternativeQuadriAlgebra.wedge_apply, map_add, f.map_ne, f.map_nw]

/-- Preservation of derived `totalMul`. -/
@[grind =]
theorem map_totalMul (f : HomAlternativeQuadriHom Q₁ Q₂) (x y : A) :
    f (Q₁.totalMul x y) = Q₂.totalMul (f x) (f y) := by
  simp only [HomAlternativeQuadriAlgebra.totalMul_apply, map_add, f.map_se, f.map_ne, f.map_nw,
    f.map_sw]

end Basic

/-- Identity morphism on a `HomAlternativeQuadriAlgebra`. -/
def id (Q : HomAlternativeQuadriAlgebra R A) : HomAlternativeQuadriHom Q Q where
  toLinearMap := LinearMap.id
  map_nw' _ _ := rfl; map_sw' _ _ := rfl; map_ne' _ _ := rfl; map_se' _ _ := rfl
  map_twist' _ := rfl

/-- Evaluation of `HomAlternativeQuadriHom.id`. -/
@[simp, grind =]
theorem id_apply (Q : HomAlternativeQuadriAlgebra R A) (x : A) :
    HomAlternativeQuadriHom.id Q x = x := rfl

/-- Composition of `HomAlternativeQuadriHom` morphisms. -/
def comp {C : Type*} [AddCommGroup C] [Module R C]
    {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    {Q₃ : HomAlternativeQuadriAlgebra R C}
    (g : HomAlternativeQuadriHom Q₂ Q₃) (f : HomAlternativeQuadriHom Q₁ Q₂) :
    HomAlternativeQuadriHom Q₁ Q₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_nw' x y := by simp only [LinearMap.comp_apply, toLinearMap_apply, f.map_nw, g.map_nw]
  map_sw' x y := by simp only [LinearMap.comp_apply, toLinearMap_apply, f.map_sw, g.map_sw]
  map_ne' x y := by simp only [LinearMap.comp_apply, toLinearMap_apply, f.map_ne, g.map_ne]
  map_se' x y := by simp only [LinearMap.comp_apply, toLinearMap_apply, f.map_se, g.map_se]
  map_twist' x := by simp only [LinearMap.comp_apply, toLinearMap_apply, f.map_twist, g.map_twist]

/-- Evaluation of `HomAlternativeQuadriHom.comp`. -/
@[simp, grind =]
theorem comp_apply {C : Type*} [AddCommGroup C] [Module R C]
    {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    {Q₃ : HomAlternativeQuadriAlgebra R C}
    (g : HomAlternativeQuadriHom Q₂ Q₃) (f : HomAlternativeQuadriHom Q₁ Q₂) (x : A) :
    g.comp f x = g (f x) := rfl

/-- Constructor for morphisms between untwisted alternative quadri-algebras. -/
def ofUntwisted {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    (h₁ : Q₁.twist = LinearMap.id) (h₂ : Q₂.twist = LinearMap.id) (f : A →ₗ[R] B)
    (hnw : ∀ x y : A, f (Q₁.nw x y) = Q₂.nw (f x) (f y))
    (hsw : ∀ x y : A, f (Q₁.sw x y) = Q₂.sw (f x) (f y))
    (hne : ∀ x y : A, f (Q₁.ne x y) = Q₂.ne (f x) (f y))
    (hse : ∀ x y : A, f (Q₁.se x y) = Q₂.se (f x) (f y)) :
    HomAlternativeQuadriHom Q₁ Q₂ where
  toLinearMap := f; map_nw' := hnw; map_sw' := hsw; map_ne' := hne; map_se' := hse
  map_twist' x := by rw [h₁, h₂, LinearMap.id_apply, LinearMap.id_apply]

end HomAlternativeQuadriHom

namespace HomAlternativeQuadriAlgebra

/-- **Twisting of a `HomAlternativeQuadriAlgebra` by an endomorphism**: `x •' y = γ(x) • γ(y)`
with twisting map `α ∘ γ`. -/
def twistByHom (Q : HomAlternativeQuadriAlgebra R A) (γ : HomAlternativeQuadriHom Q Q) :
    HomAlternativeQuadriAlgebra R A where
  nw := (Q.nw.comp γ.toLinearMap).compl₂ γ.toLinearMap
  sw := (Q.sw.comp γ.toLinearMap).compl₂ γ.toLinearMap
  ne := (Q.ne.comp γ.toLinearMap).compl₂ γ.toLinearMap
  se := (Q.se.comp γ.toLinearMap).compl₂ γ.toLinearMap
  twist := Q.twist.comp γ.toLinearMap
  map_nw' x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, γ.map_nw, Q.map_nw, γ.map_twist]
  map_sw' x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, γ.map_sw, Q.map_sw, γ.map_twist]
  map_ne' x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, γ.map_ne, Q.map_ne, γ.map_twist]
  map_se' x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, γ.map_se, Q.map_se, γ.map_twist]
  ax_rm x y z := by
    simpa only [quadriAssocR, quadriAssocM, quadriTotalMul_apply, LinearMap.add_apply,
      LinearMap.compl₂_apply, LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply,
      map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se, γ.map_twist] using
      Q.ax_rm (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_rr x y z := by
    simpa only [quadriAssocR, quadriTotalMul_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw,
      γ.map_sw, γ.map_ne, γ.map_se, γ.map_twist] using Q.ax_rr (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_nw x y z := by
    simpa only [quadriAssocN, quadriAssocW, quadriPrec_apply, quadriWedge_apply,
      LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw, γ.map_sw, γ.map_ne,
      γ.map_twist] using Q.ax_nw (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_nne x y z := by
    simpa only [quadriAssocN, quadriAssocNE, quadriPrec_apply, quadriWedge_apply,
      quadriSucc_apply, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se,
      γ.map_twist] using Q.ax_nne (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_nee x y z := by
    simpa only [quadriAssocNE, quadriAssocE, quadriWedge_apply, quadriSucc_apply, quadriVee_apply,
      LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se,
      γ.map_twist] using Q.ax_nee (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_wsw x y z := by
    simpa only [quadriAssocW, quadriAssocSW, quadriWedge_apply, quadriPrec_apply, quadriVee_apply,
      LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se,
      γ.map_twist] using Q.ax_wsw (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_sws x y z := by
    simpa only [quadriAssocSW, quadriAssocS, quadriPrec_apply, quadriVee_apply, quadriSucc_apply,
      LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se,
      γ.map_twist] using Q.ax_sws (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_ml x y z := by
    simpa only [quadriAssocM, quadriAssocL, quadriTotalMul_apply, LinearMap.add_apply,
      LinearMap.compl₂_apply, LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply,
      map_add, γ.map_nw, γ.map_sw, γ.map_ne, γ.map_se, γ.map_twist] using
      Q.ax_ml (γ (γ x)) (γ (γ y)) (γ (γ z))
  ax_ll x y z := by
    simpa only [quadriAssocL, quadriTotalMul_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply, map_add, γ.map_nw,
      γ.map_sw, γ.map_ne, γ.map_se, γ.map_twist] using Q.ax_ll (γ (γ x)) (γ (γ y)) (γ (γ z))

/-- Evaluation of `nw` on `Q.twistByHom γ`. -/
@[simp, grind =]
theorem twistByHom_nw_apply (Q : HomAlternativeQuadriAlgebra R A)
    (γ : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.twistByHom γ).nw x y = Q.nw (γ x) (γ y) := rfl

/-- Evaluation of `sw` on `Q.twistByHom γ`. -/
@[simp, grind =]
theorem twistByHom_sw_apply (Q : HomAlternativeQuadriAlgebra R A)
    (γ : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.twistByHom γ).sw x y = Q.sw (γ x) (γ y) := rfl

/-- Evaluation of `ne` on `Q.twistByHom γ`. -/
@[simp, grind =]
theorem twistByHom_ne_apply (Q : HomAlternativeQuadriAlgebra R A)
    (γ : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.twistByHom γ).ne x y = Q.ne (γ x) (γ y) := rfl

/-- Evaluation of `se` on `Q.twistByHom γ`. -/
@[simp, grind =]
theorem twistByHom_se_apply (Q : HomAlternativeQuadriAlgebra R A)
    (γ : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.twistByHom γ).se x y = Q.se (γ x) (γ y) := rfl

/-- Twisting endomorphism of `Q.twistByHom γ` is `Q.twist ∘ γ`. -/
@[simp, grind =]
theorem twistByHom_twist (Q : HomAlternativeQuadriAlgebra R A)
    (γ : HomAlternativeQuadriHom Q Q) :
    (Q.twistByHom γ).twist = Q.twist.comp γ.toLinearMap := rfl

/-- **Yau twist** `A_α = (A, ↖_α, ↙_α, ↗_α, ↘_α, α)` of an untwisted alternative quadri-algebra
(`hQ : Q.twist = LinearMap.id`) by an endomorphism `α : HomAlternativeQuadriHom Q Q`. -/
def yauTwist (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) : HomAlternativeQuadriAlgebra R A where
  nw := (Q.nw.comp α.toLinearMap).compl₂ α.toLinearMap
  sw := (Q.sw.comp α.toLinearMap).compl₂ α.toLinearMap
  ne := (Q.ne.comp α.toLinearMap).compl₂ α.toLinearMap
  se := (Q.se.comp α.toLinearMap).compl₂ α.toLinearMap
  twist := α.toLinearMap
  map_nw' x y := by
    have h := (Q.twistByHom α).map_nw' x y; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  map_sw' x y := by
    have h := (Q.twistByHom α).map_sw' x y; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  map_ne' x y := by
    have h := (Q.twistByHom α).map_ne' x y; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  map_se' x y := by
    have h := (Q.twistByHom α).map_se' x y; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_rm x y z := by
    have h := (Q.twistByHom α).ax_rm x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_rr x y z := by
    have h := (Q.twistByHom α).ax_rr x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_nw x y z := by
    have h := (Q.twistByHom α).ax_nw x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_nne x y z := by
    have h := (Q.twistByHom α).ax_nne x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_nee x y z := by
    have h := (Q.twistByHom α).ax_nee x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_wsw x y z := by
    have h := (Q.twistByHom α).ax_wsw x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_sws x y z := by
    have h := (Q.twistByHom α).ax_sws x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_ml x y z := by
    have h := (Q.twistByHom α).ax_ml x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h
  ax_ll x y z := by
    have h := (Q.twistByHom α).ax_ll x y z; rwa [twistByHom_twist, hQ, LinearMap.id_comp] at h

/-- Agreement `Q.yauTwist hQ α = Q.twistByHom α`. -/
theorem yauTwist_eq_twistByHom (Q : HomAlternativeQuadriAlgebra R A)
    (hQ : Q.twist = LinearMap.id) (α : HomAlternativeQuadriHom Q Q) :
    Q.yauTwist hQ α = Q.twistByHom α :=
  HomAlternativeQuadriAlgebra.ext rfl rfl rfl rfl
    (by rw [yauTwist, twistByHom_twist, hQ, LinearMap.id_comp])

/-- Evaluation of `nw` on `Q.yauTwist hQ α`. -/
@[simp, grind =]
theorem yauTwist_nw_apply (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.yauTwist hQ α).nw x y = Q.nw (α x) (α y) := rfl

/-- Evaluation of `sw` on `Q.yauTwist hQ α`. -/
@[simp, grind =]
theorem yauTwist_sw_apply (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.yauTwist hQ α).sw x y = Q.sw (α x) (α y) := rfl

/-- Evaluation of `ne` on `Q.yauTwist hQ α`. -/
@[simp, grind =]
theorem yauTwist_ne_apply (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.yauTwist hQ α).ne x y = Q.ne (α x) (α y) := rfl

/-- Evaluation of `se` on `Q.yauTwist hQ α`. -/
@[simp, grind =]
theorem yauTwist_se_apply (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) (x y : A) :
    (Q.yauTwist hQ α).se x y = Q.se (α x) (α y) := rfl

/-- Twisting map of `Q.yauTwist hQ α` is `α.toLinearMap`. -/
@[simp, grind =]
theorem yauTwist_twist (Q : HomAlternativeQuadriAlgebra R A) (hQ : Q.twist = LinearMap.id)
    (α : HomAlternativeQuadriHom Q Q) :
    (Q.yauTwist hQ α).twist = α.toLinearMap := rfl

/-- **Functoriality of Yau twisting**: `f` intertwining `α₁` and `α₂` induces a morphism
`Q₁.yauTwist h₁ α₁ → Q₂.yauTwist h₂ α₂`. -/
def yauTwistHom {Q₁ : HomAlternativeQuadriAlgebra R A} {Q₂ : HomAlternativeQuadriAlgebra R B}
    (h₁ : Q₁.twist = LinearMap.id) (h₂ : Q₂.twist = LinearMap.id)
    (α₁ : HomAlternativeQuadriHom Q₁ Q₁) (α₂ : HomAlternativeQuadriHom Q₂ Q₂)
    (f : HomAlternativeQuadriHom Q₁ Q₂)
    (hf : f.toLinearMap.comp α₁.toLinearMap = α₂.toLinearMap.comp f.toLinearMap) :
    HomAlternativeQuadriHom (Q₁.yauTwist h₁ α₁) (Q₂.yauTwist h₂ α₂) where
  toLinearMap := f.toLinearMap
  map_nw' x y := by
    have hx := LinearMap.congr_fun hf x; have hy := LinearMap.congr_fun hf y
    simp only [LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply] at hx hy
    simp only [yauTwist_nw_apply, HomAlternativeQuadriHom.toLinearMap_apply, f.map_nw, hx, hy]
  map_sw' x y := by
    have hx := LinearMap.congr_fun hf x; have hy := LinearMap.congr_fun hf y
    simp only [LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply] at hx hy
    simp only [yauTwist_sw_apply, HomAlternativeQuadriHom.toLinearMap_apply, f.map_sw, hx, hy]
  map_ne' x y := by
    have hx := LinearMap.congr_fun hf x; have hy := LinearMap.congr_fun hf y
    simp only [LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply] at hx hy
    simp only [yauTwist_ne_apply, HomAlternativeQuadriHom.toLinearMap_apply, f.map_ne, hx, hy]
  map_se' x y := by
    have hx := LinearMap.congr_fun hf x; have hy := LinearMap.congr_fun hf y
    simp only [LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply] at hx hy
    simp only [yauTwist_se_apply, HomAlternativeQuadriHom.toLinearMap_apply, f.map_se, hx, hy]
  map_twist' x := by
    simpa only [yauTwist_twist, LinearMap.comp_apply, HomAlternativeQuadriHom.toLinearMap_apply]
      using LinearMap.congr_fun hf x

/-- Evaluation of `yauTwistHom`. -/
@[simp, grind =]
theorem yauTwistHom_apply {Q₁ : HomAlternativeQuadriAlgebra R A}
    {Q₂ : HomAlternativeQuadriAlgebra R B} (h₁ : Q₁.twist = LinearMap.id)
    (h₂ : Q₂.twist = LinearMap.id) (α₁ : HomAlternativeQuadriHom Q₁ Q₁)
    (α₂ : HomAlternativeQuadriHom Q₂ Q₂) (f : HomAlternativeQuadriHom Q₁ Q₂)
    (hf : f.toLinearMap.comp α₁.toLinearMap = α₂.toLinearMap.comp f.toLinearMap) (x : A) :
    yauTwistHom h₁ h₂ α₁ α₂ f hf x = f x := rfl

end HomAlternativeQuadriAlgebra

end QuadriAlgebraAPI

end Papers.arxiv_2205_11002
