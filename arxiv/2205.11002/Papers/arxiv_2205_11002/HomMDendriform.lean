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

public import Papers.arxiv_2205_11002.PreMalcevRep

/-!
# Hom-M-Dendriform Algebras, Transpose Duality, and Representations

Formalization of Hom-M-dendriform algebras, Yau twists, horizontal and vertical Hom-pre-Malcev
algebras, transpose duality, and regular and dual Hom-pre-Malcev representations from Section 4
(Definitions 4.1–4.2, Remark 4.1–4.2, Propositions 4.1–4.3, Theorem 4.1, and Corollary 4.1) of
Harrathi, Mabrouk, Ncib, and Silvestrov, *Dendrification of Hom-Malcev algebras*
(`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `HomMDendriformAlgebra`, `HomMDendriformAlgebra.dotMul`, `HomMDendriformAlgebra.diaMul`,
  `HomMDendriformAlgebra.commutator`, `HomMDendriformAlgebra.IsMultiplicative`,
  `HomMDendriformAlgebra.IsRegular`, `RegularHomMDendriformAlgebra`, `HomMDendriformWeakHom`,
  `HomMDendriformHom`: Hom-M-dendriform algebras (with the repaired `▶` in the third defining
  identity), regular Hom-M-dendriform algebras, weak morphisms, and morphisms.
- `HomMDendriformAlgebra.yauTwistOfWeak`, `HomMDendriformAlgebra.yauTwist`: Yau twisting of
  untwisted M-dendriform algebras along weak endomorphisms and general Hom-M-dendriform algebras
  along morphisms.
- `HomMDendriformAlgebra.transpose`, `HomMDendriformAlgebra.horizontalPreMalcev`,
  `HomMDendriformAlgebra.verticalPreMalcev`, `HomMDendriformAlgebra.subAdjacent`: transpose
  Hom-M-dendriform algebras, horizontal `(A, ·, α)` and vertical `(A, ◇, α)` Hom-pre-Malcev
  algebras, and sub-adjacent Hom-Malcev algebras.
- `HomMDendriformAlgebra.toHorizontalHomPreMalcevRep`,
  `HomMDendriformAlgebra.toVerticalHomPreMalcevRep`,
  `RegularHomMDendriformAlgebra.horizontalDualRep`,
  `RegularHomMDendriformAlgebra.verticalDualRep`: regular and dual Hom-pre-Malcev
  representations for multiplicative Hom-M-dendriform algebras.
- `printedDend3Counterexample_not_homPreMalcev`, `nonMultMDendriform_fails_rep_comm_twist`:
  characteristic-zero counterexamples over `ℚ` for the printed `◀` in `(4.8)` and omitted
  multiplicativity in Proposition 4.2, Corollary 4.1, and Remark 4.1.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 4, lines 613–860):
  - Definition 4.1 (`\label{dend1}`–`\label{dend4}`), Definition 4.2, Remark 4.2 —
    `HomMDendriformAlgebra`, `RegularHomMDendriformAlgebra`, `HomMDendriformWeakHom`,
    `HomMDendriformHom`, `HomMDendriformAlgebra.SatisfiesPrintedDend3`
  - Proposition 4.1, Remark 4.1 — `HomMDendriformAlgebra.yauTwistOfWeak`,
    `HomMDendriformAlgebra.yauTwist`
  - Theorem 4.1 — `HomMDendriformAlgebra.horizontalPreMalcev`,
    `HomMDendriformAlgebra.verticalPreMalcev`, `HomMDendriformAlgebra.subAdjacent`
  - Proposition 4.2, Corollary 4.1 —
    `HomMDendriformAlgebra.toHorizontalHomPreMalcevRep`,
    `RegularHomMDendriformAlgebra.horizontalDualRep`,
    `RegularHomMDendriformAlgebra.verticalDualRep`
  - Proposition 4.3 — `HomMDendriformAlgebra.transpose`,
    `HomMDendriformAlgebra.transpose_involutive`

## Formalization Notes

1. **Operation symbol in Definition 4.1, Eq. `(4.8)`**: Line 650 prints
   `α²(z) ◀ (α(x) · (y · t))` instead of `α²(z) ▶ (α(x) · (y · t))`; Theorem 4.1 requires `▶`
   (`printedDend3Counterexample_not_homPreMalcev`).
2. **Multiplicativity in Remark 4.1, Proposition 4.2, and Corollary 4.1**: Remark 4.1 claims
   `(A, γ ▶ γ, γ ◀ γ, α ∘ γ)` is multiplicative without assuming `(A, ▶, ◀, α)` is
   multiplicative, and Proposition 4.2 / Corollary 4.1 omit multiplicativity
   (`nonMultMDendriform_fails_rep_comm_twist`).
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

/-! ### 1. Hom-M-Dendriform Algebras and Morphisms -/

section HomMDendriformDefs

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Horizontal product `x · y = x ◀ y + x ▶ y` of two bilinear operations `(◀, ▶)`. -/
def dendDotMul (lt rt : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  lt + rt

/-- Vertical product `x ◇ y = x ◀ y - y ▶ x` of two bilinear operations `(◀, ▶)`. -/
def dendDiaMul (lt rt : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  lt - rt.flip

/-- Horizontal commutator `[x, y] = (x · y) - (y · x)` of `(◀, ▶)`. -/
def dendCommutator (lt rt : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  dendDotMul lt rt - (dendDotMul lt rt).flip

/-- Definitional evaluation `(dendDotMul lt rt) x y = lt x y + rt x y`. -/
@[simp, grind =]
theorem dendDotMul_apply (lt rt : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    dendDotMul lt rt x y = lt x y + rt x y := rfl

/-- Definitional evaluation `(dendDiaMul lt rt) x y = lt x y - rt y x`. -/
@[simp, grind =]
theorem dendDiaMul_apply (lt rt : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    dendDiaMul lt rt x y = lt x y - rt y x := rfl

/-- Definitional evaluation `(dendCommutator lt rt) x y = (lt x y + rt x y) - (lt y x + rt y x)`. -/
@[simp, grind =]
theorem dendCommutator_apply (lt rt : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    dendCommutator lt rt x y = (lt x y + rt x y) - (lt y x + rt y x) := rfl

/-- First Hom-M-dendriform identity expression `(4.6)`. -/
def dend1Expr (lt rt : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y z t : A) : A :=
  let dot := dendDotMul lt rt
  let dia := dendDiaMul lt rt
  let brk := dendCommutator lt rt
  rt (dia (α z) (dia y x)) (α (α t)) - rt (α (α x)) (dot (α y) (dot z t)) +
    lt (α (α z)) (rt (α x) (dot y t)) + lt (α (brk y z)) (α (rt x t)) -
    lt (α (α y)) (rt (dia z x) (α t))

/-- Second Hom-M-dendriform identity expression `(4.7)`. -/
def dend2Expr (lt rt : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y z t : A) : A :=
  let dot := dendDotMul lt rt
  let dia := dendDiaMul lt rt
  let brk := dendCommutator lt rt
  lt (α (α z)) (lt (α x) (rt y t)) - rt (dia (α z) (dia x y)) (α (α t)) -
    lt (α (α x)) (rt (α y) (dot z t)) - rt (α (dia z y)) (α (dot x t)) +
    rt (α (α y)) (dot (brk x z) (α t))

/-- Third Hom-M-dendriform identity expression `(4.8)` (with the repaired `▶` on the first
term `α²(z) ▶ (α(x) · (y · t))`). -/
def dend3Expr (lt rt : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y z t : A) : A :=
  let dot := dendDotMul lt rt
  let dia := dendDiaMul lt rt
  let brk := dendCommutator lt rt
  rt (α (α z)) (dot (α x) (dot y t)) + rt (dia (brk x y) (α z)) (α (α t)) -
    lt (α (α x)) (lt (α y) (rt z t)) + rt (α (dia y z)) (α (dot x t)) +
    lt (α (α y)) (rt (dia x z) (α t))

/-- Fourth Hom-M-dendriform identity expression `(4.9)`. -/
def dend4Expr (lt rt : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y z t : A) : A :=
  let brk := dendCommutator lt rt
  lt (brk (brk x y) (α z)) (α (α t)) - lt (α (α x)) (lt (α y) (lt z t)) +
    lt (α (α z)) (lt (α x) (lt y t)) + lt (α (brk y z)) (α (lt x t)) +
    lt (α (α y)) (lt (brk x z) (α t))

end HomMDendriformDefs

/-- A *Hom-M-dendriform algebra* `(A, ▶, ◀, α)` over a commutative ring `R`, equipped with two
`R`-bilinear products `lt` (`◀`) and `rt` (`▶`) and an `R`-linear twisting map `twist` (`α`)
satisfying the four defining identities (with repaired `▶` in the third identity). -/
@[ext]
structure HomMDendriformAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- Left-pointing bilinear product `◀ : A →ₗ[R] A →ₗ[R] A`. -/
  lt : A →ₗ[R] A →ₗ[R] A
  /-- Right-pointing bilinear product `▶ : A →ₗ[R] A →ₗ[R] A`. -/
  rt : A →ₗ[R] A →ₗ[R] A
  /-- Twisting `R`-linear endomorphism `α : A →ₗ[R] A`. -/
  twist : A →ₗ[R] A
  /-- First Hom-M-dendriform identity. -/
  dend1 : ∀ x y z t : A, dend1Expr lt rt twist x y z t = 0
  /-- Second Hom-M-dendriform identity. -/
  dend2 : ∀ x y z t : A, dend2Expr lt rt twist x y z t = 0
  /-- Third Hom-M-dendriform identity (repaired `▶` on the first term). -/
  dend3 : ∀ x y z t : A, dend3Expr lt rt twist x y z t = 0
  /-- Fourth Hom-M-dendriform identity. -/
  dend4 : ∀ x y z t : A, dend4Expr lt rt twist x y z t = 0

namespace HomMDendriformAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
variable (D : HomMDendriformAlgebra R A)

/-- Horizontal bilinear product `x · y = x ◀ y + x ▶ y` of `D`. -/
def dotMul : A →ₗ[R] A →ₗ[R] A := dendDotMul D.lt D.rt

/-- Vertical bilinear product `x ◇ y = x ◀ y - y ▶ x` of `D`. -/
def diaMul : A →ₗ[R] A →ₗ[R] A := dendDiaMul D.lt D.rt

/-- Horizontal commutator `[x, y] = (x · y) - (y · x)` of `D`. -/
def commutator : A →ₗ[R] A →ₗ[R] A := dendCommutator D.lt D.rt

@[simp, grind =]
theorem dotMul_apply (x y : A) : D.dotMul x y = D.lt x y + D.rt x y := rfl

@[simp, grind =]
theorem diaMul_apply (x y : A) : D.diaMul x y = D.lt x y - D.rt y x := rfl

@[simp, grind =]
theorem commutator_apply (x y : A) :
    D.commutator x y = D.dotMul x y - D.dotMul y x := rfl

/-- Skew-symmetry `[x, y] = -[y, x]` for `D.commutator`. -/
theorem commutator_skew (x y : A) : D.commutator x y = -D.commutator y x := by
  simp only [commutator_apply, neg_sub]

/-- Symmetry identity `x · y - y · x = x ◇ y - y ◇ x` relating horizontal and vertical products. -/
theorem commutator_eq_diaMul_sub (x y : A) :
    D.commutator x y = D.diaMul x y - D.diaMul y x := by
  simp only [commutator_apply, dotMul_apply, diaMul_apply]; abel

/-- Predicate asserting multiplicativity of `D`: `α(x ◀ y) = α(x) ◀ α(y)` and
`α(x ▶ y) = α(x) ▶ α(y)`. -/
def IsMultiplicative : Prop :=
  (∀ x y : A, D.twist (D.lt x y) = D.lt (D.twist x) (D.twist y)) ∧
    (∀ x y : A, D.twist (D.rt x y) = D.rt (D.twist x) (D.twist y))

/-- Predicate asserting regularity of `D` (`Function.Bijective D.twist`). -/
def IsRegular : Prop := Function.Bijective D.twist

/-- Multiplicativity of `D` implies multiplicativity of `D.dotMul`, `D.diaMul`, and
`D.commutator`. -/
theorem isMultiplicative_dotMul (hm : D.IsMultiplicative) (x y : A) :
    D.twist (D.dotMul x y) = D.dotMul (D.twist x) (D.twist y) := by
  simp only [dotMul_apply, map_add, hm.1, hm.2]

theorem isMultiplicative_diaMul (hm : D.IsMultiplicative) (x y : A) :
    D.twist (D.diaMul x y) = D.diaMul (D.twist x) (D.twist y) := by
  simp only [diaMul_apply, map_sub, hm.1, hm.2]

theorem isMultiplicative_commutator (hm : D.IsMultiplicative) (x y : A) :
    D.twist (D.commutator x y) = D.commutator (D.twist x) (D.twist y) := by
  simp only [commutator_apply, map_sub, D.isMultiplicative_dotMul hm]

/-- The raw printed Eq. `(4.8)` (`\label{dend3}` in `arXiv:2205.11002v1`), which places `◀`
instead of `▶` on the first term `α²(z) ◀ (α(x) · (y · t))`. -/
def SatisfiesPrintedDend3 (lt rt : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  let dot := dendDotMul lt rt
  let dia := dendDiaMul lt rt
  let brk := dendCommutator lt rt
  ∀ x y z t : A,
    lt (α (α z)) (dot (α x) (dot y t)) + rt (dia (brk x y) (α z)) (α (α t)) -
      lt (α (α x)) (lt (α y) (rt z t)) + rt (α (dia y z)) (α (dot x t)) +
      lt (α (α y)) (rt (dia x z) (α t)) = 0

/-- Construct a `HomMDendriformAlgebra` on `B` from `D` on `A` along a surjective `R`-linear
map `f : A →ₗ[R] B` intertwining `lt`, `rt`, and `twist`. -/
def ofSurjective {B : Type w} [AddCommGroup B] [Module R B]
    (lt' rt' : B →ₗ[R] B →ₗ[R] B) (tw' : B →ₗ[R] B) (f : A →ₗ[R] B)
    (hsurj : Function.Surjective f) (hlt : ∀ x y : A, lt' (f x) (f y) = f (D.lt x y))
    (hrt : ∀ x y : A, rt' (f x) (f y) = f (D.rt x y))
    (htw : ∀ x : A, tw' (f x) = f (D.twist x)) : HomMDendriformAlgebra R B where
  lt := lt'
  rt := rt'
  twist := tw'
  dend1 x y z t := by
    obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj z; obtain ⟨d, rfl⟩ := hsurj t
    have h1 := congrArg f (D.dend1 a b c d)
    simp only [dend1Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zero,
      ← hlt, ← hrt, ← htw] at h1 ⊢
    exact h1
  dend2 x y z t := by
    obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj z; obtain ⟨d, rfl⟩ := hsurj t
    have h2 := congrArg f (D.dend2 a b c d)
    simp only [dend2Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zero,
      ← hlt, ← hrt, ← htw] at h2 ⊢
    exact h2
  dend3 x y z t := by
    obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj z; obtain ⟨d, rfl⟩ := hsurj t
    have h3 := congrArg f (D.dend3 a b c d)
    simp only [dend3Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zero,
      ← hlt, ← hrt, ← htw] at h3 ⊢
    exact h3
  dend4 x y z t := by
    obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj z; obtain ⟨d, rfl⟩ := hsurj t
    have h4 := congrArg f (D.dend4 a b c d)
    simp only [dend4Expr, dendCommutator_apply,
      map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zero,
      ← hlt, ← hrt, ← htw] at h4 ⊢
    exact h4

end HomMDendriformAlgebra

/-- A *regular Hom-M-dendriform algebra* over `R` equipped with a bundled linear equivalence
`twistEquiv : A ≃ₗ[R] A`. -/
@[ext]
structure RegularHomMDendriformAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- Left-pointing bilinear product `◀`. -/
  lt : A →ₗ[R] A →ₗ[R] A
  /-- Right-pointing bilinear product `▶`. -/
  rt : A →ₗ[R] A →ₗ[R] A
  /-- Invertible twisting linear equivalence `α : A ≃ₗ[R] A`. -/
  twistEquiv : A ≃ₗ[R] A
  /-- First Hom-M-dendriform identity `(4.6)`. -/
  dend1 : ∀ x y z t : A, dend1Expr lt rt twistEquiv.toLinearMap x y z t = 0
  /-- Second Hom-M-dendriform identity `(4.7)`. -/
  dend2 : ∀ x y z t : A, dend2Expr lt rt twistEquiv.toLinearMap x y z t = 0
  /-- Third Hom-M-dendriform identity `(4.8)`. -/
  dend3 : ∀ x y z t : A, dend3Expr lt rt twistEquiv.toLinearMap x y z t = 0
  /-- Fourth Hom-M-dendriform identity `(4.9)`. -/
  dend4 : ∀ x y z t : A, dend4Expr lt rt twistEquiv.toLinearMap x y z t = 0

namespace RegularHomMDendriformAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying `HomMDendriformAlgebra` of a `RegularHomMDendriformAlgebra`. -/
def toHomMDendriformAlgebra (D : RegularHomMDendriformAlgebra R A) : HomMDendriformAlgebra R A where
  lt := D.lt
  rt := D.rt
  twist := D.twistEquiv.toLinearMap
  dend1 := D.dend1
  dend2 := D.dend2
  dend3 := D.dend3
  dend4 := D.dend4

@[simp, grind =]
theorem toHomMDendriformAlgebra_lt (D : RegularHomMDendriformAlgebra R A) :
    D.toHomMDendriformAlgebra.lt = D.lt := rfl

@[simp, grind =]
theorem toHomMDendriformAlgebra_rt (D : RegularHomMDendriformAlgebra R A) :
    D.toHomMDendriformAlgebra.rt = D.rt := rfl

@[simp, grind =]
theorem toHomMDendriformAlgebra_twist (D : RegularHomMDendriformAlgebra R A) :
    D.toHomMDendriformAlgebra.twist = D.twistEquiv.toLinearMap := rfl

/-- Every `RegularHomMDendriformAlgebra` is regular (`Function.Bijective D.twist`). -/
theorem isRegular (D : RegularHomMDendriformAlgebra R A) :
    D.toHomMDendriformAlgebra.IsRegular :=
  D.twistEquiv.bijective

end RegularHomMDendriformAlgebra

/-- A *weak morphism* of Hom-M-dendriform algebras `f : (A, ▶, ◀, α) → (B, ▶', ◀', α')`
preserving both products (`f(x ◀ y) = f(x) ◀' f(y)`, `f(x ▶ y) = f(x) ▶' f(y)`). -/
@[ext]
structure HomMDendriformWeakHom {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (D₁ : HomMDendriformAlgebra R A) (D₂ : HomMDendriformAlgebra R B) where
  /-- Underlying `R`-linear map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- Preservation of `◀`. -/
  map_lt' : ∀ x y : A, toLinearMap (D₁.lt x y) = D₂.lt (toLinearMap x) (toLinearMap y)
  /-- Preservation of `▶`. -/
  map_rt' : ∀ x y : A, toLinearMap (D₁.rt x y) = D₂.rt (toLinearMap x) (toLinearMap y)

/-- A *morphism* of Hom-M-dendriform algebras `f : (A, ▶, ◀, α) → (B, ▶', ◀', α')` preserving
`◀`, `▶`, and intertwining the twisting maps `f ∘ α = α' ∘ f`. -/
@[ext]
structure HomMDendriformHom {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (D₁ : HomMDendriformAlgebra R A) (D₂ : HomMDendriformAlgebra R B)
    extends HomMDendriformWeakHom D₁ D₂ where
  /-- Twist intertwining `f(α(x)) = α'(f(x))`. -/
  map_twist' : ∀ x : A, toLinearMap (D₁.twist x) = D₂.twist (toLinearMap x)

namespace HomMDendriformWeakHom

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {D₁ : HomMDendriformAlgebra R A} {D₂ : HomMDendriformAlgebra R B}

/-- `FunLike` instance on `HomMDendriformWeakHom`. -/
instance instFunLike : FunLike (HomMDendriformWeakHom D₁ D₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomMDendriformWeakHom`. -/
instance instLinearMapClass : LinearMapClass (HomMDendriformWeakHom D₁ D₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem map_lt (f : HomMDendriformWeakHom D₁ D₂) (x y : A) :
    f (D₁.lt x y) = D₂.lt (f x) (f y) := f.map_lt' x y

@[simp, grind =]
theorem map_rt (f : HomMDendriformWeakHom D₁ D₂) (x y : A) :
    f (D₁.rt x y) = D₂.rt (f x) (f y) := f.map_rt' x y

/-- Preservation of `dotMul` by a weak morphism. -/
@[grind =]
theorem map_dotMul (f : HomMDendriformWeakHom D₁ D₂) (x y : A) :
    f (D₁.dotMul x y) = D₂.dotMul (f x) (f y) := by
  change f (D₁.lt x y + D₁.rt x y) = D₂.lt (f x) (f y) + D₂.rt (f x) (f y)
  rw [map_add, f.map_lt, f.map_rt]

/-- Preservation of `diaMul` by a weak morphism. -/
@[grind =]
theorem map_diaMul (f : HomMDendriformWeakHom D₁ D₂) (x y : A) :
    f (D₁.diaMul x y) = D₂.diaMul (f x) (f y) := by
  change f (D₁.lt x y - D₁.rt y x) = D₂.lt (f x) (f y) - D₂.rt (f y) (f x)
  rw [map_sub, f.map_lt, f.map_rt]

/-- Preservation of `commutator` by a weak morphism. -/
@[grind =]
theorem map_commutator (f : HomMDendriformWeakHom D₁ D₂) (x y : A) :
    f (D₁.commutator x y) = D₂.commutator (f x) (f y) := by
  change f (D₁.dotMul x y - D₁.dotMul y x) = D₂.dotMul (f x) (f y) - D₂.dotMul (f y) (f x)
  rw [map_sub, f.map_dotMul, f.map_dotMul]

end HomMDendriformWeakHom

namespace HomMDendriformHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {D₁ : HomMDendriformAlgebra R A} {D₂ : HomMDendriformAlgebra R B}
variable {D₃ : HomMDendriformAlgebra R C}

/-- `FunLike` instance on `HomMDendriformHom`. -/
instance instFunLike : FunLike (HomMDendriformHom D₁ D₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomMDendriformHom`. -/
instance instLinearMapClass : LinearMapClass (HomMDendriformHom D₁ D₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem coe_toLinearMap (f : HomMDendriformHom D₁ D₂) :
    (f.toLinearMap : A → B) = f := rfl

@[simp, grind =]
theorem map_lt (f : HomMDendriformHom D₁ D₂) (x y : A) :
    f (D₁.lt x y) = D₂.lt (f x) (f y) := f.map_lt' x y

@[simp, grind =]
theorem map_rt (f : HomMDendriformHom D₁ D₂) (x y : A) :
    f (D₁.rt x y) = D₂.rt (f x) (f y) := f.map_rt' x y

@[simp, grind =]
theorem map_twist (f : HomMDendriformHom D₁ D₂) (x : A) :
    f (D₁.twist x) = D₂.twist (f x) := f.map_twist' x

/-- Preservation of `dotMul` by a morphism. -/
@[grind =]
theorem map_dotMul (f : HomMDendriformHom D₁ D₂) (x y : A) :
    f (D₁.dotMul x y) = D₂.dotMul (f x) (f y) := f.toHomMDendriformWeakHom.map_dotMul x y

/-- Preservation of `diaMul` by a morphism. -/
@[grind =]
theorem map_diaMul (f : HomMDendriformHom D₁ D₂) (x y : A) :
    f (D₁.diaMul x y) = D₂.diaMul (f x) (f y) := f.toHomMDendriformWeakHom.map_diaMul x y

/-- Preservation of `commutator` by a morphism. -/
@[grind =]
theorem map_commutator (f : HomMDendriformHom D₁ D₂) (x y : A) :
    f (D₁.commutator x y) = D₂.commutator (f x) (f y) :=
  f.toHomMDendriformWeakHom.map_commutator x y

/-- Identity `HomMDendriformHom`. -/
def id (D : HomMDendriformAlgebra R A) : HomMDendriformHom D D where
  toLinearMap := LinearMap.id
  map_lt' _ _ := rfl
  map_rt' _ _ := rfl
  map_twist' _ := rfl

/-- Composition of `HomMDendriformHom`s. -/
def comp (g : HomMDendriformHom D₂ D₃) (f : HomMDendriformHom D₁ D₂) :
    HomMDendriformHom D₁ D₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_lt' x y := by change g (f (D₁.lt x y)) = _; rw [f.map_lt, g.map_lt]; rfl
  map_rt' x y := by change g (f (D₁.rt x y)) = _; rw [f.map_rt, g.map_rt]; rfl
  map_twist' x := by change g (f (D₁.twist x)) = _; rw [f.map_twist, g.map_twist]; rfl

end HomMDendriformHom

/-! ### 2. Yau Twisting, Transpose, and Associated Hom-Pre-Malcev Algebras -/

section YauTwistAndTranspose

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Twisting a bilinear operation `op : A →ₗ[R] A →ₗ[R] A` on both inputs by `f : A →ₗ[R] A`. -/
def twistBoth (f : A →ₗ[R] A) (op : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.compl₂ op f).comp f

@[simp, grind =]
theorem twistBoth_apply (f : A →ₗ[R] A) (op : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    twistBoth f op x y = op (f x) (f y) := rfl

/-- **Yau twisting along a morphism**: for any `M : HomMDendriformAlgebra R A` and endomorphism
`γ : HomMDendriformHom M M`, `(A, x ▶' y = γ x ▶ γ y, x ◀' y = γ x ◀ γ y, α ∘ γ)` is a
`HomMDendriformAlgebra R A`. -/
def HomMDendriformAlgebra.yauTwist (M : HomMDendriformAlgebra R A) (γ : HomMDendriformHom M M) :
    HomMDendriformAlgebra R A where
  lt := twistBoth γ.toLinearMap M.lt
  rt := twistBoth γ.toLinearMap M.rt
  twist := M.twist.comp γ.toLinearMap
  dend1 x y z t := by
    have h0 := congrArg (fun w ↦ γ (γ (γ w))) (M.dend1 x y z t)
    simp only [dend1Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      twistBoth_apply, LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, map_zero, HomMDendriformHom.coe_toLinearMap,
      γ.map_lt, γ.map_rt, γ.map_twist] at h0 ⊢
    exact h0
  dend2 x y z t := by
    have h0 := congrArg (fun w ↦ γ (γ (γ w))) (M.dend2 x y z t)
    simp only [dend2Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      twistBoth_apply, LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, map_zero, HomMDendriformHom.coe_toLinearMap,
      γ.map_lt, γ.map_rt, γ.map_twist] at h0 ⊢
    exact h0
  dend3 x y z t := by
    have h0 := congrArg (fun w ↦ γ (γ (γ w))) (M.dend3 x y z t)
    simp only [dend3Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      twistBoth_apply, LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, map_zero, HomMDendriformHom.coe_toLinearMap,
      γ.map_lt, γ.map_rt, γ.map_twist] at h0 ⊢
    exact h0
  dend4 x y z t := by
    have h0 := congrArg (fun w ↦ γ (γ (γ w))) (M.dend4 x y z t)
    simp only [dend4Expr, dendCommutator_apply, twistBoth_apply, LinearMap.comp_apply,
      map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zero,
      HomMDendriformHom.coe_toLinearMap, γ.map_lt, γ.map_rt, γ.map_twist] at h0 ⊢
    exact h0

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwist_lt_apply (M : HomMDendriformAlgebra R A)
    (γ : HomMDendriformHom M M) (x y : A) :
    (M.yauTwist γ).lt x y = M.lt (γ x) (γ y) := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwist_rt_apply (M : HomMDendriformAlgebra R A)
    (γ : HomMDendriformHom M M) (x y : A) :
    (M.yauTwist γ).rt x y = M.rt (γ x) (γ y) := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwist_twist (M : HomMDendriformAlgebra R A)
    (γ : HomMDendriformHom M M) :
    (M.yauTwist γ).twist = M.twist.comp γ.toLinearMap := rfl

/-- Multiplicativity of `M.yauTwist γ` when `M` is multiplicative. -/
theorem HomMDendriformAlgebra.yauTwist_isMultiplicative (M : HomMDendriformAlgebra R A)
    (hm : M.IsMultiplicative) (γ : HomMDendriformHom M M) :
    (M.yauTwist γ).IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · change M.twist (γ (M.lt (γ x) (γ y))) = M.lt (γ (M.twist (γ x))) (γ (M.twist (γ y)))
    rw [γ.map_lt, hm.1, γ.map_twist, γ.map_twist]
  · change M.twist (γ (M.rt (γ x) (γ y))) = M.rt (γ (M.twist (γ x))) (γ (M.twist (γ y)))
    rw [γ.map_rt, hm.2, γ.map_twist, γ.map_twist]

/-- **Yau twisting from an untwisted M-dendriform algebra**: given an untwisted
`M : HomMDendriformAlgebra R A` (`M.twist = id`) and a weak self-morphism `α`,
`(A, α ∘ ▶, α ∘ ◀, α)` is a multiplicative `HomMDendriformAlgebra R A`. -/
def HomMDendriformAlgebra.yauTwistOfWeak (M : HomMDendriformAlgebra R A)
    (hId : M.twist = LinearMap.id) (α : HomMDendriformWeakHom M M) :
    HomMDendriformAlgebra R A :=
  M.yauTwist { toHomMDendriformWeakHom := α, map_twist' x := by rw [hId]; rfl }

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwistOfWeak_lt_apply (M : HomMDendriformAlgebra R A)
    (hId : M.twist = LinearMap.id) (α : HomMDendriformWeakHom M M) (x y : A) :
    (M.yauTwistOfWeak hId α).lt x y = α (M.lt x y) := by
  change M.lt (α x) (α y) = α (M.lt x y)
  exact (α.map_lt x y).symm

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwistOfWeak_rt_apply (M : HomMDendriformAlgebra R A)
    (hId : M.twist = LinearMap.id) (α : HomMDendriformWeakHom M M) (x y : A) :
    (M.yauTwistOfWeak hId α).rt x y = α (M.rt x y) := by
  change M.rt (α x) (α y) = α (M.rt x y)
  exact (α.map_rt x y).symm

@[simp, grind =]
theorem HomMDendriformAlgebra.yauTwistOfWeak_twist (M : HomMDendriformAlgebra R A)
    (hId : M.twist = LinearMap.id) (α : HomMDendriformWeakHom M M) :
    (M.yauTwistOfWeak hId α).twist = α.toLinearMap := by
  ext x
  simp only [yauTwistOfWeak, HomMDendriformAlgebra.yauTwist_twist, LinearMap.comp_apply]
  change M.twist (α x) = α x
  rw [hId, LinearMap.id_apply]

/-- `M.yauTwistOfWeak hId α` is automatically multiplicative. -/
theorem HomMDendriformAlgebra.yauTwistOfWeak_isMultiplicative (M : HomMDendriformAlgebra R A)
    (hId : M.twist = LinearMap.id) (α : HomMDendriformWeakHom M M) :
    (M.yauTwistOfWeak hId α).IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [yauTwistOfWeak_twist, yauTwistOfWeak_lt_apply]
    exact congrArg α (α.map_lt x y)
  · simp only [yauTwistOfWeak_twist, yauTwistOfWeak_rt_apply]
    exact congrArg α (α.map_rt x y)

/-- **Transpose of a Hom-M-dendriform algebra**: `(A, ▶ᵗ, ◀ᵗ, α)` with `x ▶ᵗ y = -y ▶ x` and
`x ◀ᵗ y = x ◀ y` is a `HomMDendriformAlgebra R A`. -/
def HomMDendriformAlgebra.transpose (D : HomMDendriformAlgebra R A) :
    HomMDendriformAlgebra R A where
  lt := D.lt
  rt := -D.rt.flip
  twist := D.twist
  dend1 x y z t := by
    have hsum : dend1Expr D.lt (-D.rt.flip) D.twist x y z t =
        -(dend3Expr D.lt D.rt D.twist z y t x + dend2Expr D.lt D.rt D.twist y t z x +
          dend1Expr D.lt D.rt D.twist t y z x + dend3Expr D.lt D.rt D.twist y z t x +
          dend2Expr D.lt D.rt D.twist z t y x) := by
      simp only [dend1Expr, dend2Expr, dend3Expr, dendDotMul_apply, dendDiaMul_apply,
        dendCommutator_apply, LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.add_apply,
        LinearMap.sub_apply, map_sub, map_add, map_neg]
      abel
    rw [hsum, D.dend3 z y t x, D.dend2 y t z x, D.dend1 t y z x, D.dend3 y z t x,
      D.dend2 z t y x]
    simp
  dend2 x y z t := by
    have hsum : dend2Expr D.lt (-D.rt.flip) D.twist x y z t =
        dend3Expr D.lt D.rt D.twist z x t y := by
      simp only [dend2Expr, dend3Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
        LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map_sub, map_add, map_neg]
      abel
    rw [hsum, D.dend3]
  dend3 x y z t := by
    have hsum : dend3Expr D.lt (-D.rt.flip) D.twist x y z t =
        dend2Expr D.lt D.rt D.twist y t x z := by
      simp only [dend2Expr, dend3Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
        LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map_sub, map_add, map_neg]
      abel
    rw [hsum, D.dend2]
  dend4 x y z t := by
    have hsum : dend4Expr D.lt (-D.rt.flip) D.twist x y z t =
        dend4Expr D.lt D.rt D.twist x y z t := by
      simp only [dend4Expr, dendCommutator_apply, LinearMap.neg_apply,
        LinearMap.flip_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub, map_add, map_neg]
      abel
    rw [hsum, D.dend4]

@[simp, grind =]
theorem HomMDendriformAlgebra.transpose_lt (D : HomMDendriformAlgebra R A) (x y : A) :
    D.transpose.lt x y = D.lt x y := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.transpose_rt (D : HomMDendriformAlgebra R A) (x y : A) :
    D.transpose.rt x y = -D.rt y x := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.transpose_twist (D : HomMDendriformAlgebra R A) :
    D.transpose.twist = D.twist := rfl

/-- Horizontal product of `D.transpose` equals `D.diaMul`. -/
@[grind =]
theorem HomMDendriformAlgebra.transpose_dotMul (D : HomMDendriformAlgebra R A) (x y : A) :
    D.transpose.dotMul x y = D.diaMul x y := by
  simp only [dotMul_apply, transpose_lt, transpose_rt, diaMul_apply]
  abel

/-- Vertical product of `D.transpose` equals `D.dotMul`. -/
@[grind =]
theorem HomMDendriformAlgebra.transpose_diaMul (D : HomMDendriformAlgebra R A) (x y : A) :
    D.transpose.diaMul x y = D.dotMul x y := by
  simp only [diaMul_apply, transpose_lt, transpose_rt, dotMul_apply]
  abel

/-- Commutator invariance `D.transpose.commutator = D.commutator`. -/
@[grind =]
theorem HomMDendriformAlgebra.transpose_commutator (D : HomMDendriformAlgebra R A) (x y : A) :
    D.transpose.commutator x y = D.commutator x y := by
  simp only [commutator_apply, transpose_dotMul, ← commutator_eq_diaMul_sub]

/-- Involution property `D.transpose.transpose = D` of the Hom-M-dendriform transpose. -/
@[simp]
theorem HomMDendriformAlgebra.transpose_involutive (D : HomMDendriformAlgebra R A) :
    D.transpose.transpose = D := by
  ext x y <;> simp

/-- **Horizontal Hom-pre-Malcev algebra** `(A, ·, α)` associated to a Hom-M-dendriform algebra
`D = (A, ▶, ◀, α)`. -/
def HomMDendriformAlgebra.horizontalPreMalcev (D : HomMDendriformAlgebra R A) :
    HomPreMalcevAlgebra R A where
  mul := D.dotMul
  twist := D.twist
  hom_pre_malcev x y z t := by
    have hdot : dendDotMul D.lt D.rt = D.dotMul := rfl
    have hdia : dendDiaMul D.lt D.rt = D.diaMul := rfl
    have hbrk : dendCommutator D.lt D.rt = D.commutator := rfl
    have hsum :
        D.dotMul (D.twist (D.dotMul y z - D.dotMul z y)) (D.twist (D.dotMul x t)) +
          D.dotMul (D.dotMul (D.dotMul x y - D.dotMul y x) (D.twist z) -
            D.dotMul (D.twist z) (D.dotMul x y - D.dotMul y x)) (D.twist (D.twist t)) +
          D.dotMul (D.twist (D.twist y)) (D.dotMul (D.dotMul x z - D.dotMul z x) (D.twist t)) -
          D.dotMul (D.twist (D.twist x)) (D.dotMul (D.twist y) (D.dotMul z t)) +
          D.dotMul (D.twist (D.twist z)) (D.dotMul (D.twist x) (D.dotMul y t)) =
        dend1Expr D.lt D.rt D.twist x y z t + dend2Expr D.lt D.rt D.twist x y z t +
          dend3Expr D.lt D.rt D.twist x y z t + dend4Expr D.lt D.rt D.twist x y z t := by
      simp only [dend1Expr, dend2Expr, dend3Expr, dend4Expr, hdot, hdia, hbrk]
      simp only [D.dotMul_apply, D.diaMul_apply, D.commutator_apply, map_sub, map_add,
        LinearMap.add_apply, LinearMap.sub_apply]
      abel
    rw [hsum, D.dend1, D.dend2, D.dend3, D.dend4]; simp

/-- **Vertical Hom-pre-Malcev algebra** `(A, ◇, α)` associated to a Hom-M-dendriform algebra
`D = (A, ▶, ◀, α)`, equal to `D.transpose.horizontalPreMalcev`. -/
def HomMDendriformAlgebra.verticalPreMalcev (D : HomMDendriformAlgebra R A) :
    HomPreMalcevAlgebra R A where
  mul := D.diaMul
  twist := D.twist
  hom_pre_malcev x y z t := by
    have hdot : D.transpose.dotMul = D.diaMul := by
      ext u v; exact D.transpose_dotMul u v
    have h := D.transpose.horizontalPreMalcev.hom_pre_malcev x y z t
    simpa only [HomMDendriformAlgebra.horizontalPreMalcev, hdot,
      HomMDendriformAlgebra.transpose_twist] using h

@[simp, grind =]
theorem HomMDendriformAlgebra.horizontalPreMalcev_mul (D : HomMDendriformAlgebra R A) :
    D.horizontalPreMalcev.mul = D.dotMul := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.verticalPreMalcev_mul (D : HomMDendriformAlgebra R A) :
    D.verticalPreMalcev.mul = D.diaMul := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.horizontalPreMalcev_twist (D : HomMDendriformAlgebra R A) :
    D.horizontalPreMalcev.twist = D.twist := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.verticalPreMalcev_twist (D : HomMDendriformAlgebra R A) :
    D.verticalPreMalcev.twist = D.twist := rfl

/-- The horizontal Hom-pre-Malcev algebra of `D.transpose` equals `D.verticalPreMalcev`. -/
theorem HomMDendriformAlgebra.transpose_horizontalPreMalcev_eq (D : HomMDendriformAlgebra R A) :
    D.transpose.horizontalPreMalcev = D.verticalPreMalcev := by
  ext x y; · exact D.transpose_dotMul x y
  · rfl

/-- The vertical Hom-pre-Malcev algebra of `D.transpose` equals `D.horizontalPreMalcev`. -/
theorem HomMDendriformAlgebra.transpose_verticalPreMalcev_eq (D : HomMDendriformAlgebra R A) :
    D.transpose.verticalPreMalcev = D.horizontalPreMalcev := by
  ext x y; · exact D.transpose_diaMul x y
  · rfl

/-- Sub-adjacent Hom-Malcev algebra `(A, [-,-], α)` of `D`, shared by `D.horizontalPreMalcev`,
`D.verticalPreMalcev`, and `D.transpose`. -/
def HomMDendriformAlgebra.subAdjacent (D : HomMDendriformAlgebra R A) :
    HomMalcevAlgebra R A :=
  D.horizontalPreMalcev.subAdjacent

@[simp, grind =]
theorem HomMDendriformAlgebra.subAdjacent_bracket (D : HomMDendriformAlgebra R A) (x y : A) :
    D.subAdjacent.bracket x y = D.commutator x y := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.subAdjacent_twist (D : HomMDendriformAlgebra R A) :
    D.subAdjacent.twist = D.twist := rfl

/-- `D.verticalPreMalcev` has the same sub-adjacent Hom-Malcev algebra as `D`. -/
theorem HomMDendriformAlgebra.verticalPreMalcev_subAdjacent_eq (D : HomMDendriformAlgebra R A) :
    D.verticalPreMalcev.subAdjacent = D.subAdjacent := by
  ext x y
  · rfl
  · change D.diaMul x y - D.diaMul y x = D.commutator x y
    exact (D.commutator_eq_diaMul_sub x y).symm

/-- `D.transpose` has the same sub-adjacent Hom-Malcev algebra as `D`. -/
theorem HomMDendriformAlgebra.transpose_subAdjacent_eq (D : HomMDendriformAlgebra R A) :
    D.transpose.subAdjacent = D.subAdjacent := by
  ext x y
  · rfl
  · exact D.transpose_commutator x y

/-- Induced `HomPreMalcevHom` on horizontal Hom-pre-Malcev algebras. -/
def HomMDendriformHom.toHorizontalHomPreMalcevHom {B : Type w} [AddCommGroup B] [Module R B]
    {D₁ : HomMDendriformAlgebra R A} {D₂ : HomMDendriformAlgebra R B}
    (f : HomMDendriformHom D₁ D₂) :
    HomPreMalcevHom D₁.horizontalPreMalcev D₂.horizontalPreMalcev where
  toLinearMap := f.toLinearMap
  map_mul' := f.map_dotMul
  map_twist' := f.map_twist

/-- Induced `HomPreMalcevHom` on vertical Hom-pre-Malcev algebras. -/
def HomMDendriformHom.toVerticalHomPreMalcevHom {B : Type w} [AddCommGroup B] [Module R B]
    {D₁ : HomMDendriformAlgebra R A} {D₂ : HomMDendriformAlgebra R B}
    (f : HomMDendriformHom D₁ D₂) :
    HomPreMalcevHom D₁.verticalPreMalcev D₂.verticalPreMalcev where
  toLinearMap := f.toLinearMap
  map_mul' := f.map_diaMul
  map_twist' := f.map_twist

/-- Induced `HomMalcevHom` on sub-adjacent Hom-Malcev algebras. -/
def HomMDendriformHom.toSubAdjacentHom {B : Type w} [AddCommGroup B] [Module R B]
    {D₁ : HomMDendriformAlgebra R A} {D₂ : HomMDendriformAlgebra R B}
    (f : HomMDendriformHom D₁ D₂) :
    HomMalcevHom D₁.subAdjacent D₂.subAdjacent :=
  f.toHorizontalHomPreMalcevHom.toSubAdjacentHom

end YauTwistAndTranspose

/-! ### 3. Regular and Dual Representations of Hom-M-Dendriform Algebras -/

section DendriformReps

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Bimodule representation induced by a multiplicative Hom-M-dendriform algebra**:
`(A, L_◀, R_▶, α)` is a `HomPreMalcevRep` of `D.horizontalPreMalcev`. -/
def HomMDendriformAlgebra.toHorizontalHomPreMalcevRep (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) : HomPreMalcevRep D.horizontalPreMalcev A where
  ℓ := D.lt
  r := D.rt.flip
  β := D.twist
  comm_twist_left x := LinearMap.ext fun y ↦ (hm.1 x y).symm
  map_bracket_left x y z := LinearMap.ext fun t ↦ by
    have h4 := D.dend4 x y z t
    have hbrk : dendCommutator D.lt D.rt = D.commutator := rfl
    have hc : ∀ u v, D.horizontalPreMalcev.subAdjacent.bracket u v = D.commutator u v :=
      fun _ _ ↦ rfl
    simp only [dend4Expr, hbrk] at h4
    simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, hc, HomMDendriformAlgebra.horizontalPreMalcev_twist]
    rw [← hm.1 x t, D.commutator_skew z x, map_neg, LinearMap.neg_apply, map_neg]
    exact eq_of_sub_eq_zero (by rw [← h4]; abel)
  comm_twist_right x := LinearMap.ext fun y ↦ hm.2 y x
  rep2 x y z := LinearMap.ext fun t ↦ by
    have h1 := D.dend1 t z y x
    have hdot : dendDotMul D.lt D.rt = D.dotMul := rfl
    have hdia : dendDiaMul D.lt D.rt = D.diaMul := rfl
    have hbrk : dendCommutator D.lt D.rt = D.commutator := rfl
    simp only [dend1Expr, hdot, hdia, hbrk] at h1
    have hdia_sub : ∀ u v, D.lt u v - D.rt v u = D.diaMul u v := fun _ _ ↦ rfl
    have hcom : ∀ u v, D.dotMul u v - D.dotMul v u = D.commutator u v := fun _ _ ↦ rfl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.zero_apply, sq, mul_apply_eq_comp,
      HomMDendriformAlgebra.horizontalPreMalcev_mul,
      HomMDendriformAlgebra.horizontalPreMalcev_twist,
      HomPreMalcevAlgebra.commutator_apply, hdia_sub, hcom]
    rw [← hm.2 t x, D.commutator_skew y z, map_neg, map_neg, LinearMap.neg_apply, ← h1]; abel
  rep3 x y z := LinearMap.ext fun t ↦ by
    have h2 := D.dend2 z t y x
    have hdot : dendDotMul D.lt D.rt = D.dotMul := rfl
    have hdia : dendDiaMul D.lt D.rt = D.diaMul := rfl
    have hbrk : dendCommutator D.lt D.rt = D.commutator := rfl
    simp only [dend2Expr, hdot, hdia, hbrk] at h2
    have hdia_sub : ∀ u v, D.lt u v - D.rt v u = D.diaMul u v := fun _ _ ↦ rfl
    have hcom : ∀ u v, D.dotMul u v - D.dotMul v u = D.commutator u v := fun _ _ ↦ rfl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.zero_apply, sq, mul_apply_eq_comp,
      HomMDendriformAlgebra.horizontalPreMalcev_mul,
      HomMDendriformAlgebra.horizontalPreMalcev_twist,
      HomPreMalcevAlgebra.commutator_apply, hdia_sub, hcom]
    rw [← D.isMultiplicative_diaMul hm y t, ← h2]
  rep4 x y z := LinearMap.ext fun t ↦ by
    have h3 := D.dend3 y z t x
    have hdot : dendDotMul D.lt D.rt = D.dotMul := rfl
    have hdia : dendDiaMul D.lt D.rt = D.diaMul := rfl
    have hbrk : dendCommutator D.lt D.rt = D.commutator := rfl
    simp only [dend3Expr, hdot, hdia, hbrk] at h3
    have hdia_sub : ∀ u v, D.lt u v - D.rt v u = D.diaMul u v := fun _ _ ↦ rfl
    have hcom : ∀ u v, D.dotMul u v - D.dotMul v u = D.commutator u v := fun _ _ ↦ rfl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.zero_apply, sq, mul_apply_eq_comp,
      HomMDendriformAlgebra.horizontalPreMalcev_mul,
      HomMDendriformAlgebra.horizontalPreMalcev_twist,
      HomPreMalcevAlgebra.commutator_apply, hdia_sub, hcom]
    rw [← D.isMultiplicative_diaMul hm z t, ← h3]

@[simp, grind =]
theorem HomMDendriformAlgebra.toHorizontalHomPreMalcevRep_ℓ (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.toHorizontalHomPreMalcevRep hm).ℓ x y = D.lt x y := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.toHorizontalHomPreMalcevRep_r (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.toHorizontalHomPreMalcevRep hm).r x y = D.rt y x := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.toHorizontalHomPreMalcevRep_β (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) :
    (D.toHorizontalHomPreMalcevRep hm).β = D.twist := rfl

/-- **Vertical representation** `(A, L_◀, -R_▶^op, α)` of `D.verticalPreMalcev` induced by
`D.transpose` when `D` is multiplicative. -/
def HomMDendriformAlgebra.toVerticalHomPreMalcevRep (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) : HomPreMalcevRep D.verticalPreMalcev A :=
  (D.transpose.toHorizontalHomPreMalcevRep
    ⟨hm.1, fun x y ↦ by simp only [transpose_rt, transpose_twist, map_neg, hm.2 y x]⟩).compHom
    ⟨LinearMap.id, fun x y ↦ (D.transpose_dotMul x y).symm, fun _ ↦ rfl⟩

@[simp, grind =]
theorem HomMDendriformAlgebra.toVerticalHomPreMalcevRep_ℓ (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.toVerticalHomPreMalcevRep hm).ℓ x y = D.lt x y := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.toVerticalHomPreMalcevRep_r (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) (x y : A) :
    (D.toVerticalHomPreMalcevRep hm).r x y = -D.rt x y := rfl

@[simp, grind =]
theorem HomMDendriformAlgebra.toVerticalHomPreMalcevRep_β (D : HomMDendriformAlgebra R A)
    (hm : D.IsMultiplicative) :
    (D.toVerticalHomPreMalcevRep hm).β = D.twist := rfl

/-- **Horizontal dual representation** `(A*, (L_◀ - R_▶)^⋆, -R_▶^⋆, (α⁻¹)^*)` for a
multiplicative `RegularHomMDendriformAlgebra`. -/
def RegularHomMDendriformAlgebra.horizontalDualRep (D : RegularHomMDendriformAlgebra R A)
    (hm : D.toHomMDendriformAlgebra.IsMultiplicative) :
    HomPreMalcevRep D.toHomMDendriformAlgebra.horizontalPreMalcev (Module.Dual R A) :=
  (D.toHomMDendriformAlgebra.toHorizontalHomPreMalcevRep hm).dual D.twistEquiv rfl

/-- Left action evaluation `(D.horizontalDualRep hm).ℓ x = L_◀^⋆(x) - R_▶^⋆(x)`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.horizontalDualRep_ℓ_apply
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative)
    (x : A) :
    (D.horizontalDualRep hm).ℓ x =
      dualStarMap D.toHomMDendriformAlgebra.twist D.lt D.twistEquiv x -
        dualStarMap D.toHomMDendriformAlgebra.twist D.rt.flip D.twistEquiv x := by
  exact HomPreMalcevRep.dual_ℓ_apply
    (D.toHomMDendriformAlgebra.toHorizontalHomPreMalcevRep hm) D.twistEquiv rfl x

/-- Right action evaluation `(D.horizontalDualRep hm).r x = -R_▶^⋆(x)`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.horizontalDualRep_r_apply
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative)
    (x : A) :
    (D.horizontalDualRep hm).r x =
      -dualStarMap D.toHomMDendriformAlgebra.twist D.rt.flip D.twistEquiv x := by
  exact HomPreMalcevRep.dual_r_apply
    (D.toHomMDendriformAlgebra.toHorizontalHomPreMalcevRep hm) D.twistEquiv rfl x

/-- Twist projection `(D.horizontalDualRep hm).β = (α⁻¹)^*`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.horizontalDualRep_β
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative) :
    (D.horizontalDualRep hm).β =
      Module.Dual.transpose (R := R) D.twistEquiv.symm.toLinearMap := rfl

/-- **Vertical dual representation** `(A*, L_◀^⋆ + L_▶^⋆, L_▶^⋆, (α⁻¹)^*)` on `Module.Dual R A`
for a multiplicative `RegularHomMDendriformAlgebra` (with right action `L_▶^⋆`, repairing the
printed `L_◀^⋆` typo). -/
def RegularHomMDendriformAlgebra.verticalDualRep (D : RegularHomMDendriformAlgebra R A)
    (hm : D.toHomMDendriformAlgebra.IsMultiplicative) :
    HomPreMalcevRep D.toHomMDendriformAlgebra.verticalPreMalcev (Module.Dual R A) :=
  (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm).dual D.twistEquiv
    (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep_β hm)

/-- Left action evaluation `(D.verticalDualRep hm).ℓ x = L_◀^⋆(x) + L_▶^⋆(x)`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.verticalDualRep_ℓ_apply
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative)
    (x : A) :
    (D.verticalDualRep hm).ℓ x =
      dualStarMap D.toHomMDendriformAlgebra.twist D.lt D.twistEquiv x +
        dualStarMap D.toHomMDendriformAlgebra.twist D.rt D.twistEquiv x := by
  have h := HomPreMalcevRep.dual_ℓ_apply
    (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm) D.twistEquiv
    (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep_β hm) x
  have hℓ : (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm).ℓ = D.lt :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ rfl
  have hr : (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm).r = -D.rt :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ rfl
  rw [hℓ, hr] at h
  ext ξ a
  simp only [verticalDualRep, h, LinearMap.add_apply, dualStarMap_apply,
    LinearMap.neg_apply, map_neg, neg_neg, HomMDendriformAlgebra.verticalPreMalcev_twist,
    sub_eq_add_neg]

/-- Right action evaluation `(D.verticalDualRep hm).r x = L_▶^⋆(x)`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.verticalDualRep_r_apply
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative)
    (x : A) :
    (D.verticalDualRep hm).r x =
      dualStarMap D.toHomMDendriformAlgebra.twist D.rt D.twistEquiv x := by
  have h := HomPreMalcevRep.dual_r_apply
    (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm) D.twistEquiv
    (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep_β hm) x
  have hr : (D.toHomMDendriformAlgebra.toVerticalHomPreMalcevRep hm).r = -D.rt :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ rfl
  rw [hr] at h
  ext ξ a
  simp only [verticalDualRep, h, LinearMap.neg_apply, dualStarMap_apply, map_neg, neg_neg,
    HomMDendriformAlgebra.verticalPreMalcev_twist]

/-- Twist projection `(D.verticalDualRep hm).β = (α⁻¹)^*`. -/
@[simp, grind =]
theorem RegularHomMDendriformAlgebra.verticalDualRep_β
    (D : RegularHomMDendriformAlgebra R A) (hm : D.toHomMDendriformAlgebra.IsMultiplicative) :
    (D.verticalDualRep hm).β =
      Module.Dual.transpose (R := R) D.twistEquiv.symm.toLinearMap := rfl

end DendriformReps

/-! ### 4. Characteristic-Zero Counterexamples Over `ℚ` for Source Discrepancies -/

section Counterexamples

/-- Left-pointing product `◀` of the 10-dimensional counterexample over `ℚ` separating the
printed third Hom-M-dendriform identity from the repaired third identity. -/
def printedDend3CounterLt : (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) where
  toFun u :=
    { toFun v i := match i with
        | 2 => u 1 * v 0
        | 3 => u 0 * v 0
        | 4 => u 0 * v 1
        | 5 => u 0 * v 2
        | 7 => u 1 * v 3
        | 8 => u 4 * v 0
        | 9 => -(u 0 * v 6) + u 0 * v 7 + u 8 * v 0
        | _ => 0
      map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext v i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext v i; fin_cases i <;> simp <;> ring

/-- Right-pointing product `▶` of the 10-dimensional counterexample over `ℚ` separating the
printed third Hom-M-dendriform identity from the repaired third identity. -/
def printedDend3CounterRt : (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) where
  toFun u :=
    { toFun v i := match i with
        | 6 => u 2 * v 0
        | 9 => u 0 * v 5
        | _ => 0
      map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext v i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext v i; fin_cases i <;> simp <;> ring

private lemma pd3_lt_0 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 0 = 0 := rfl
private lemma pd3_lt_1 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 1 = 0 := rfl
private lemma pd3_lt_2 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 2 = u 1 * v 0 := rfl
private lemma pd3_lt_3 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 3 = u 0 * v 0 := rfl
private lemma pd3_lt_4 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 4 = u 0 * v 1 := rfl
private lemma pd3_lt_5 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 5 = u 0 * v 2 := rfl
private lemma pd3_lt_6 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 6 = 0 := rfl
private lemma pd3_lt_7 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 7 = u 1 * v 3 := rfl
private lemma pd3_lt_8 (u v : Fin 10 → ℚ) : printedDend3CounterLt u v 8 = u 4 * v 0 := rfl
private lemma pd3_lt_9 (u v : Fin 10 → ℚ) :
    printedDend3CounterLt u v 9 = -(u 0 * v 6) + u 0 * v 7 + u 8 * v 0 := rfl

private lemma pd3_rt_0 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 0 = 0 := rfl
private lemma pd3_rt_1 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 1 = 0 := rfl
private lemma pd3_rt_2 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 2 = 0 := rfl
private lemma pd3_rt_3 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 3 = 0 := rfl
private lemma pd3_rt_4 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 4 = 0 := rfl
private lemma pd3_rt_5 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 5 = 0 := rfl
private lemma pd3_rt_6 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 6 = u 2 * v 0 := rfl
private lemma pd3_rt_7 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 7 = 0 := rfl
private lemma pd3_rt_8 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 8 = 0 := rfl
private lemma pd3_rt_9 (u v : Fin 10 → ℚ) : printedDend3CounterRt u v 9 = u 0 * v 5 := rfl

/-- Over `ℚ`, there exists a 10-dimensional untwisted algebra `(Fin 10 → ℚ, ▶, ◀, id)`
satisfying `dend1Expr = 0`, `dend2Expr = 0`, `SatisfiesPrintedDend3`, and `dend4Expr = 0` whose
horizontal product `x · y = x ◀ y + x ▶ y` fails the Hom-pre-Malcev identity (`hom_pre_malcev`). -/
theorem printedDend3Counterexample_not_homPreMalcev :
    let lt := printedDend3CounterLt
    let rt := printedDend3CounterRt
    let tw : (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) := LinearMap.id
    (∀ x y z t, dend1Expr lt rt tw x y z t = 0) ∧
      (∀ x y z t, dend2Expr lt rt tw x y z t = 0) ∧
      HomMDendriformAlgebra.SatisfiesPrintedDend3 lt rt tw ∧
      (∀ x y z t, dend4Expr lt rt tw x y z t = 0) ∧
      ¬ (∀ x y z t : Fin 10 → ℚ,
        let m := dendDotMul lt rt
        m (tw (m y z - m z y)) (tw (m x t)) +
          m (m (m x y - m y x) (tw z) - m (tw z) (m x y - m y x)) (tw (tw t)) +
          m (tw (tw y)) (m (m x z - m z x) (tw t)) -
          m (tw (tw x)) (m (tw y) (m z t)) +
          m (tw (tw z)) (m (tw x) (m y t)) = 0) := by
  refine ⟨fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun hhpm ↦ ?_⟩
  · ext i
    dsimp only [dend1Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      LinearMap.id_apply]
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, pd3_lt_0, pd3_lt_1,
        pd3_lt_2, pd3_lt_3,
        pd3_lt_4, pd3_lt_5, pd3_lt_6, pd3_lt_7, pd3_lt_8, pd3_lt_9, pd3_rt_0, pd3_rt_1, pd3_rt_2,
        pd3_rt_3, pd3_rt_4, pd3_rt_5, pd3_rt_6, pd3_rt_7, pd3_rt_8, pd3_rt_9] <;> ring
  · ext i
    dsimp only [dend2Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      LinearMap.id_apply]
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, pd3_lt_0, pd3_lt_1,
        pd3_lt_2, pd3_lt_3,
        pd3_lt_4, pd3_lt_5, pd3_lt_6, pd3_lt_7, pd3_lt_8, pd3_lt_9, pd3_rt_0, pd3_rt_1, pd3_rt_2,
        pd3_rt_3, pd3_rt_4, pd3_rt_5, pd3_rt_6, pd3_rt_7, pd3_rt_8, pd3_rt_9] <;> ring
  · ext i
    dsimp only [HomMDendriformAlgebra.SatisfiesPrintedDend3, dendDotMul_apply, dendDiaMul_apply,
      dendCommutator_apply, LinearMap.id_apply]
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, pd3_lt_0, pd3_lt_1,
        pd3_lt_2, pd3_lt_3,
        pd3_lt_4, pd3_lt_5, pd3_lt_6, pd3_lt_7, pd3_lt_8, pd3_lt_9, pd3_rt_0, pd3_rt_1, pd3_rt_2,
        pd3_rt_3, pd3_rt_4, pd3_rt_5, pd3_rt_6, pd3_rt_7, pd3_rt_8, pd3_rt_9] <;> ring
  · ext i
    dsimp only [dend4Expr, dendCommutator_apply, LinearMap.id_apply]
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, pd3_lt_0, pd3_lt_1,
        pd3_lt_2, pd3_lt_3, pd3_lt_4, pd3_lt_5, pd3_lt_6, pd3_lt_7, pd3_lt_8, pd3_lt_9,
        pd3_rt_0, pd3_rt_1, pd3_rt_4, pd3_rt_8] <;> ring
  · let e₀ : Fin 10 → ℚ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 10 → ℚ := fun i ↦ if i = 1 then 1 else 0
    have h9 := congrFun (hhpm e₀ e₁ e₀ e₀) 9
    simp only [LinearMap.id_apply, dendDotMul_apply, Pi.zero_apply, Pi.add_apply, Pi.sub_apply,
      pd3_lt_0, pd3_lt_1, pd3_lt_2, pd3_lt_3, pd3_lt_4, pd3_lt_5, pd3_lt_6, pd3_lt_7, pd3_lt_8,
      pd3_lt_9, pd3_rt_0, pd3_rt_1, pd3_rt_2, pd3_rt_3, pd3_rt_4, pd3_rt_5, pd3_rt_6, pd3_rt_7,
      pd3_rt_8, pd3_rt_9] at h9
    norm_num [e₀, e₁] at h9

/-- Left-pointing product `e₀ ◀ e₀ = e₁` on `Fin 2 → ℚ` for `nonMultMDendriform`. -/
def nonMultMDendLt : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun u :=
    { toFun v := ![0, u 0 * v 0]
      map_add' _ _ := by ext i; (fin_cases i <;> simp); ring
      map_smul' _ _ := by ext i; (fin_cases i <;> simp); ring }
  map_add' _ _ := by ext v i; (fin_cases i <;> simp); ring
  map_smul' _ _ := by ext v i; (fin_cases i <;> simp); ring

/-- Invertible diagonal twist `α(x₀, x₁) = (2 x₀, 7 x₁)` on `Fin 2 → ℚ` for `nonMultMDendriform`. -/
def nonMultMDendTwist : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![2 * x 0, 7 * x 1]
  invFun x := ![(1 / 2 : ℚ) * x 0, (1 / 7 : ℚ) * x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Two-dimensional regular non-multiplicative `RegularHomMDendriformAlgebra` over `ℚ` with
`e₀ ◀ e₀ = e₁`, `▶ = 0`, and `α(x₀, x₁) = (2 x₀, 7 x₁)`. -/
def nonMultMDendriform : RegularHomMDendriformAlgebra ℚ (Fin 2 → ℚ) where
  lt := nonMultMDendLt
  rt := 0
  twistEquiv := nonMultMDendTwist
  dend1 x y z t := by ext i; fin_cases i <;> simp [dend1Expr, nonMultMDendLt, nonMultMDendTwist]
  dend2 x y z t := by ext i; fin_cases i <;> simp [dend2Expr, nonMultMDendLt, nonMultMDendTwist]
  dend3 x y z t := by ext i; fin_cases i <;> simp [dend3Expr, nonMultMDendLt, nonMultMDendTwist]
  dend4 x y z t := by ext i; fin_cases i <;> simp [dend4Expr, nonMultMDendLt, nonMultMDendTwist]

/-- Without multiplicativity, `nonMultMDendriform` is not multiplicative (`yauTwist` along `id`
is not multiplicative) and `(A, L_◀, R_▶, α)` violates representation twist-commutation over `ℚ`
(`α(e₀ ◀ e₀) = 7 e₁ ≠ 4 e₁ = α(e₀) ◀ α(e₀)`). -/
theorem nonMultMDendriform_fails_rep_comm_twist :
    ¬ nonMultMDendriform.toHomMDendriformAlgebra.IsMultiplicative ∧
      ¬ (∀ x : Fin 2 → ℚ,
        (nonMultMDendriform.lt (nonMultMDendriform.twistEquiv x)).comp
          nonMultMDendriform.twistEquiv.toLinearMap =
        nonMultMDendriform.twistEquiv.toLinearMap.comp (nonMultMDendriform.lt x)) := by
  have hc : ¬ (∀ x : Fin 2 → ℚ,
      (nonMultMDendriform.lt (nonMultMDendriform.twistEquiv x)).comp
        nonMultMDendriform.twistEquiv.toLinearMap =
      nonMultMDendriform.twistEquiv.toLinearMap.comp (nonMultMDendriform.lt x)) := by
    intro h
    have h1 := congrFun (LinearMap.congr_fun (h ![1, 0]) ![1, 0]) 1
    simp only [LinearMap.comp_apply, nonMultMDendriform, nonMultMDendLt, nonMultMDendTwist] at h1
    norm_num at h1
  refine ⟨fun hm ↦ hc fun x ↦ LinearMap.ext fun y ↦ (hm.1 x y).symm, hc⟩

/-- Over `ℚ`, Yau twisting the non-multiplicative regular Hom-M-dendriform algebra
`nonMultMDendriform` along the identity morphism `γ = id` is not multiplicative, showing that
Remark 4.1 (`main.tex:711–721`) requires `M.IsMultiplicative` to produce a multiplicative
Hom-M-dendriform algebra. -/
theorem nonMultMDendriform_yauTwist_id_not_isMultiplicative :
    let M := nonMultMDendriform.toHomMDendriformAlgebra
    ¬ (M.yauTwist (HomMDendriformHom.id M)).IsMultiplicative := by
  intro M hm
  exact nonMultMDendriform_fails_rep_comm_twist.1 ⟨fun x y ↦ hm.1 x y, fun x y ↦ hm.2 x y⟩

/-- One-dimensional multiplicative regular `RegularHomMDendriformAlgebra` over `ℚ` with
`x ◀ y = x * y`, `x ▶ y = 0`, and `twist = id`. -/
def ratLtOnlyMDendriform : RegularHomMDendriformAlgebra ℚ ℚ where
  lt := LinearMap.mul ℚ ℚ
  rt := 0
  twistEquiv := LinearEquiv.refl ℚ ℚ
  dend1 x y z t := by
    simp only [dend1Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.mul_apply',
      LinearMap.zero_apply]; ring
  dend2 x y z t := by
    simp only [dend2Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.mul_apply',
      LinearMap.zero_apply]; ring
  dend3 x y z t := by
    simp only [dend3Expr, dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply,
      LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.mul_apply',
      LinearMap.zero_apply]; ring
  dend4 x y z t := by
    simp only [dend4Expr, dendCommutator_apply, LinearEquiv.refl_toLinearMap,
      LinearMap.id_apply, LinearMap.mul_apply', LinearMap.zero_apply]; ring

/-- Over `ℚ`, on the 1-dimensional multiplicative regular Hom-M-dendriform algebra
`ratLtOnlyMDendriform` (`◀ = *`, `▶ = 0`, `α = id`), the printed vertical dual representation
`(A*, L_▶^⋆ + L_◀^⋆, L_◀^⋆, (α⁻¹)^*)` of Corollary 4.1 (`main.tex:814`) is not a
`HomPreMalcevRep` of `verticalPreMalcev` (`rep2` evaluates to `2 ≠ 0` at `1, 1, 1`), confirming
that the right action must be `L_▶^⋆` as in `RegularHomMDendriformAlgebra.verticalDualRep`. -/
theorem printedVerticalDualRep_not_homPreMalcevRep :
    let D := ratLtOnlyMDendriform
    let ℓ' := dualStarMap D.toHomMDendriformAlgebra.twist D.rt D.twistEquiv +
      dualStarMap D.toHomMDendriformAlgebra.twist D.lt D.twistEquiv
    let r' := dualStarMap D.toHomMDendriformAlgebra.twist D.lt D.twistEquiv
    let β' := Module.Dual.transpose (R := ℚ) D.twistEquiv.symm.toLinearMap
    D.toHomMDendriformAlgebra.IsMultiplicative ∧
      ¬ ∃ rep : HomPreMalcevRep D.toHomMDendriformAlgebra.verticalPreMalcev (Module.Dual ℚ ℚ),
        rep.ℓ = ℓ' ∧ rep.r = r' ∧ rep.β = β' := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨rep, hℓ, hr, hβ⟩
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun (rep.rep2 1 1 1) LinearMap.id) 1
  rw [hℓ, hr, hβ] at h2
  simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    sq, mul_apply_eq_comp, dualStarMap_apply, Module.Dual.transpose_apply,
    HomMDendriformAlgebra.verticalPreMalcev_mul, HomMDendriformAlgebra.verticalPreMalcev_twist,
    HomPreMalcevAlgebra.commutator_apply, HomMDendriformAlgebra.diaMul_apply,
    ratLtOnlyMDendriform, RegularHomMDendriformAlgebra.toHomMDendriformAlgebra,
    LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_apply,
    LinearMap.id_apply, LinearMap.mul_apply'] at h2
  norm_num at h2

end Counterexamples

end Papers.arxiv_2205_11002
