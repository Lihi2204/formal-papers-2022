module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03762.PreAlternative
public import Papers.arxiv_2205_03762.Representations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hom-Malcev Admissibility, Compatible Splittings, Symplectic Forms, and Hom-Alternative Bridges

Hom-Malcev admissibility of multiplicative Hom-pre-Malcev algebras, the `n`-th derived
Hom-Malcev tower, Kupershmidt- and Rota–Baxter-induced Hom-pre-Malcev and Hom-Malcev structures,
Yau twisting of Rota–Baxter operators, characterization of compatible multiplicative
Hom-pre-Malcev structures via invertible Kupershmidt operators, symplectic Hom-Malcev splittings,
and compatibility with Hom-alternative bimodules and Hom-pre-alternative algebras for Section 3.1
of Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2205.03762v1`), proved on
`_root_.HomBracketAlgebra` and `_root_.HomBracketHom` under standard Lean axioms.

Finite-dimensional Malcev/Hom-Malcev/Hom-pre-Malcev examples and sharpness counterexamples live in
`Papers/arxiv_2205_03762/HomPreMalcevExamples.lean`.

## Main declarations

* **Hom-Malcev admissibility & derived tower (`HomPreMalcev`)**:
  `hpmDefect_cyclic_sum_eq_commutator_sagle`, `HomPreMalcevAlgebra.satisfiesSagleHom_commutator`,
  `HomPreMalcevAlgebra.isHomMalcevAdmissible`, `HomPreMalcevAlgebra.toHomBracketAlgebra`,
  `HomPreMalcevAlgebra.toHomBracketAlgebra_isHomMalcev`,
  `HomPreMalcevAlgebra.toHomBracketAlgebra_isMultiplicative`, `IsCompatible`,
  `HomPreMalcevAlgebra.derivedHomBracket`, `HomPreMalcevAlgebra.derivedHomBracket_isHomMalcev`.
* **Kupershmidt & Rota–Baxter splittings (`HomPreMalcev`, `HomMalcev`)**:
  `kupershmidtAssociatedHomBracket`, `kupershmidtAssociatedHomBracket_isHomMalcev`,
  `kupershmidtToHomBracketHom`, `kupershmidtRangeHomPreMalcev_toHomBracketAlgebra_eq`,
  `rotaBaxterHomPreMalcevOfSagleHom`, `rotaBaxterHomPreMalcev`,
  `rotaBaxterHomPreMalcevOfInvertibleTwo`, `rotaBaxterToHomBracketHom`,
  `HomMalcev.isRotaBaxter_twistBy_iff_commute`.
* **Invertible Kupershmidt characterization & symplectic structures**:
  `HomMalcev.IsKupershmidt.isMultiplicative_of_surjective`, `compatibleHomPreMalcevOfEquiv`,
  `HomPreMalcevAlgebra.isRepresentation_leftMul`, `HomPreMalcevAlgebra.isKupershmidt_id`,
  `exists_isMultiplicative_isCompatible_iff_exists_invertible_kupershmidt`,
  `not_isKupershmidt_adjoint_id_of_bracket_ne_zero`, `HomMalcev.twistEquiv`,
  `HomMalcev.symplecticEquiv`, `symplecticHomPreMalcevOfSagleHom`, `symplecticHomPreMalcev`,
  `symplecticHomPreMalcevOfInvertibleTwo`.
* **Hom-alternative bimodules & Hom-pre-alternative compatibility**:
  `HomAlternative.IsMultiplicativeBimodule.isRepresentation_sub`,
  `HomAlternative.IsKupershmidt.toHomMalcev`, `HomAlternative.IsRotaBaxter.toHomMalcev`,
  `HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebra`,
  `HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebraOfInvertibleTwo`,
  `HomPreAlternative.HomPreAlternativeAlgebra.printedSubAdjacentFormula`.

## Source correspondence

* `main.tex` (`arXiv:2205.03762v1`), Section 3.1:
  `\label{prop:HompreMalcevHomMalcevadmis}` (Proposition 3.2),
  Corollary 3.1, `\label{hommalcev==>hompremalcev}`
  (Proposition 3.3), Corollary 3.2, `\label{pro:nsc}` (Proposition 3.4), `\label{eq:2-cocycle}`
  (Corollary 3.3), Proposition 3.6, `\label{Hom-pre-altToHom-Pre-Malcev}` (Theorem 3.2),
  `\label{homalt==>homprealt}` (Corollary 3.4), `\label{Diagramme1}`.

## Formalization Notes

* Rota–Baxter-induced Hom-pre-Malcev structures (Corollary 3.2), invertible Kupershmidt
  characterizations of compatible Hom-pre-Malcev structures (`\label{pro:nsc}`, Proposition 3.4),
  and symplectic Hom-pre-Malcev splittings (Corollary 3.3) require multiplicativity of the twisting
  map; in the converse of `\label{pro:nsc}`, `LinearMap.id` is Kupershmidt for `leftMul` rather
  than `adjoint` (`not_isKupershmidt_adjoint_id_of_bracket_ne_zero`).
* Descending from a Hom-alternative bimodule `(V, l, r, β)` to the Hom-Malcev representation
  `(V, l - r, β)` (Proposition 3.6) requires bimodule multiplicativity, and the top arrow of
  `\label{Diagramme1}` uses `x ≻ y - y ≺ x` rather than `x ≺ y - x ≻ y` (explicit
  counterexamples in `HomPreMalcevExamples.lean`).
-/

public section

namespace Papers.arxiv_2205_03762

namespace HomPreMalcev

/-! ### 1. Hom-Malcev Admissibility of Multiplicative Hom-Pre-Malcev Algebras -/

section Admissibility
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- In any multiplicative Hom-algebra, the four-variable Sagle defect of the commutator equals the
cyclic sum `HPM(x, t, y, z) + HPM(y, x, z, t) + HPM(z, y, t, x) + HPM(t, z, x, y)`. -/
theorem hpmDefect_cyclic_sum_eq_commutator_sagle {H : HomAlgebra R M}
    (hMult : H.IsMultiplicative) (x y z t : M) :
    H.commutator (H.twist (H.commutator x z)) (H.twist (H.commutator y t)) -
      (H.commutator (H.commutator (H.commutator x y) (H.twist z)) (H.twist (H.twist t)) +
        H.commutator (H.commutator (H.commutator y z) (H.twist t)) (H.twist (H.twist x)) +
        H.commutator (H.commutator (H.commutator z t) (H.twist x)) (H.twist (H.twist y)) +
        H.commutator (H.commutator (H.commutator t x) (H.twist y)) (H.twist (H.twist z))) =
      hpmDefect H x t y z + hpmDefect H y x z t +
        hpmDefect H z y t x + hpmDefect H t z x y := by
  have hm := HomAlgebra.isMultiplicative_iff.mp hMult
  simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hm]
  abel

/-- For any multiplicative Hom-pre-Malcev algebra `A`, the commutator Hom-algebra satisfies
`SatisfiesSagleHom` over any commutative ring `R`. -/
theorem HomPreMalcevAlgebra.satisfiesSagleHom_commutator (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : A.toHomAlgebra.commutatorHomAlgebra.SatisfiesSagleHom := by
  rw [HomAlgebra.satisfiesSagleHom_iff]; intro x y z t
  simp only [HomAlgebra.commutatorHomAlgebra_mul, HomAlgebra.commutatorHomAlgebra_twist]
  refine sub_eq_zero.mp ?_
  rw [hpmDefect_cyclic_sum_eq_commutator_sagle hMult x y z t, A.hpmDefect_eq_zero,
    A.hpmDefect_eq_zero, A.hpmDefect_eq_zero, A.hpmDefect_eq_zero, add_zero, add_zero, add_zero]

/-- Every multiplicative Hom-pre-Malcev algebra is Hom-Malcev admissible (characteristic-free). -/
theorem HomPreMalcevAlgebra.isHomMalcevAdmissible (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : A.toHomAlgebra.IsHomMalcevAdmissible :=
  HomAlgebra.isHomMalcevAdmissible_of_satisfiesSagleHom hMult (A.satisfiesSagleHom_commutator hMult)

/-- Associated `_root_.HomBracketAlgebra` `(M, commutator, twist)` of a Hom-pre-Malcev algebra. -/
def HomPreMalcevAlgebra.toHomBracketAlgebra (A : HomPreMalcevAlgebra R M) :
    _root_.HomBracketAlgebra R M :=
  A.toHomAlgebra.commutatorHomBracket

theorem HomPreMalcevAlgebra.toHomBracketAlgebra_def (A : HomPreMalcevAlgebra R M) :
    A.toHomBracketAlgebra = A.toHomAlgebra.commutatorHomBracket := by rfl

@[grind =] theorem HomPreMalcevAlgebra.toHomBracketAlgebra_toHomModule
    (A : HomPreMalcevAlgebra R M) :
    A.toHomBracketAlgebra.toHomModule = A.toHomModule := by rfl

@[simp, grind =] theorem HomPreMalcevAlgebra.toHomBracketAlgebra_bracket
    (A : HomPreMalcevAlgebra R M) :
    A.toHomBracketAlgebra.bracket = A.toHomAlgebra.commutator := by rfl

@[simp, grind =] theorem HomPreMalcevAlgebra.toHomBracketAlgebra_twist
    (A : HomPreMalcevAlgebra R M) :
    A.toHomBracketAlgebra.twist = A.twist := by rfl

/-- `A.toHomBracketAlgebra` is a Hom-Malcev algebra when `A` is multiplicative. -/
theorem HomPreMalcevAlgebra.toHomBracketAlgebra_isHomMalcev (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : A.toHomBracketAlgebra.IsHomMalcev :=
  HomAlgebra.commutatorHomBracket_isHomMalcev_of_admissible (A.isHomMalcevAdmissible hMult)

/-- The associated `_root_.HomBracketAlgebra` of a multiplicative Hom-pre-Malcev algebra is
multiplicative. -/
theorem HomPreMalcevAlgebra.toHomBracketAlgebra_isMultiplicative (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : A.toHomBracketAlgebra.IsMultiplicative :=
  HomAlgebra.IsMultiplicative.commutatorHomBracket hMult

/-- The associated `_root_.HomBracketAlgebra` of a multiplicative Hom-pre-Malcev algebra satisfies
the four-variable Sagle-type Hom identity over any commutative ring `R`. -/
theorem HomPreMalcevAlgebra.toHomBracketAlgebra_satisfiesSagleHom (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : HomMalcev.SatisfiesSagleHom A.toHomBracketAlgebra := by
  rw [HomMalcev.satisfiesSagleHom_iff]; intro x y z t
  simpa only [toHomBracketAlgebra_bracket, toHomBracketAlgebra_twist,
    HomAlgebra.commutatorHomAlgebra_mul, HomAlgebra.commutatorHomAlgebra_twist] using
    (HomAlgebra.satisfiesSagleHom_iff.mp (A.satisfiesSagleHom_commutator hMult)) x y z t

/-- A Hom-pre-Malcev algebra `P` is *compatible* with a `_root_.HomBracketAlgebra A` on the same
module if its commutator coincides with `A.bracket` and `P.twist = A.twist`. -/
def IsCompatible (P : HomPreMalcevAlgebra R M) (A : _root_.HomBracketAlgebra R M) : Prop :=
  P.toHomAlgebra.commutator = A.bracket ∧ P.twist = A.twist

theorem isCompatible_def (P : HomPreMalcevAlgebra R M) (A : _root_.HomBracketAlgebra R M) :
    IsCompatible P A = (P.toHomAlgebra.commutator = A.bracket ∧ P.twist = A.twist) := by rfl

@[simp, grind =] theorem isCompatible_iff {P : HomPreMalcevAlgebra R M}
    {A : _root_.HomBracketAlgebra R M} :
    IsCompatible P A ↔ P.toHomAlgebra.commutator = A.bracket ∧ P.twist = A.twist := Iff.rfl

/-- Every Hom-pre-Malcev algebra is compatible with its associated `_root_.HomBracketAlgebra`. -/
theorem HomPreMalcevAlgebra.isCompatible_toHomBracketAlgebra (P : HomPreMalcevAlgebra R M) :
    IsCompatible P P.toHomBracketAlgebra := ⟨rfl, rfl⟩

end Admissibility

/-! ### 2. `n`-th Derived Multiplicative Hom-Malcev Tower -/

namespace HomPreMalcevAlgebra
section DerivedHomBracket
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `n`-th derived multiplicative `_root_.HomBracketAlgebra` `(M, [-, -]^(n), α^(2^n))`
associated to a multiplicative Hom-pre-Malcev algebra `A`. -/
def derivedHomBracket (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) (n : ℕ) :
    _root_.HomBracketAlgebra R M :=
  (A.derived hMult n).toHomBracketAlgebra

theorem derivedHomBracket_def (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) (n : ℕ) :
    A.derivedHomBracket hMult n = (A.derived hMult n).toHomBracketAlgebra := by rfl

@[simp, grind =] theorem derivedHomBracket_bracket_apply (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) (n : ℕ) (x y : M) :
    (A.derivedHomBracket hMult n).bracket x y =
      (A.twist ^ (2 ^ n - 1)) (A.mul x y - A.mul y x) := by
  rw [derivedHomBracket_def, toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    derived_mul_apply, derived_mul_apply, ← map_sub]

@[simp, grind =] theorem derivedHomBracket_twist (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) (n : ℕ) :
    (A.derivedHomBracket hMult n).twist = A.twist ^ (2 ^ n) := by
  rw [derivedHomBracket_def, toHomBracketAlgebra_twist, derived_twist]

/-- Every `n`-th derived Hom-bracket algebra of a multiplicative Hom-pre-Malcev algebra is
Hom-Malcev. -/
theorem derivedHomBracket_isHomMalcev (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) (n : ℕ) : (A.derivedHomBracket hMult n).IsHomMalcev :=
  (A.derived hMult n).toHomBracketAlgebra_isHomMalcev (A.derived_isMultiplicative hMult n)

/-- Every `n`-th derived Hom-bracket algebra of a multiplicative Hom-pre-Malcev algebra is
multiplicative. -/
theorem derivedHomBracket_isMultiplicative (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) (n : ℕ) : (A.derivedHomBracket hMult n).IsMultiplicative :=
  (A.derived hMult n).toHomBracketAlgebra_isMultiplicative (A.derived_isMultiplicative hMult n)

/-- The `0`-th derived Hom-bracket algebra coincides with `A.toHomBracketAlgebra`. -/
@[simp] theorem derivedHomBracket_zero (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : A.derivedHomBracket hMult 0 = A.toHomBracketAlgebra :=
  _root_.HomBracketAlgebra.ext (by simp)
    (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [HomAlgebra.commutator_apply])

end DerivedHomBracket
end HomPreMalcevAlgebra

/-! ### 3. Kupershmidt-Induced Hom-Bracket Algebra and Morphism -/

section KupershmidtHomBracket
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T : V →ₗ[R] M}

/-- Associated multiplicative `_root_.HomBracketAlgebra` on `V` with `[a, b]_T = ϱ (T a) b -
ϱ (T b) a` and twisting map `β`, constructed without requiring `A` to be multiplicative. -/
def kupershmidtAssociatedHomBracket (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) : _root_.HomBracketAlgebra R V :=
  (kupershmidtHomPreMalcev hRep hKup).toHomBracketAlgebra

theorem kupershmidtAssociatedHomBracket_def (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) : kupershmidtAssociatedHomBracket hRep hKup =
      (kupershmidtHomPreMalcev hRep hKup).toHomBracketAlgebra := by rfl

@[simp, grind =] theorem kupershmidtAssociatedHomBracket_bracket_apply
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) (a b : V) :
    (kupershmidtAssociatedHomBracket hRep hKup).bracket a b = ϱ (T a) b - ϱ (T b) a := by
  simp [kupershmidtAssociatedHomBracket_def, HomAlgebra.commutator_apply]

@[simp, grind =] theorem kupershmidtAssociatedHomBracket_twist
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtAssociatedHomBracket hRep hKup).twist = β := by
  simp [kupershmidtAssociatedHomBracket_def]

/-- `kupershmidtAssociatedHomBracket hRep hKup` is Hom-Malcev even when `A` is not. -/
theorem kupershmidtAssociatedHomBracket_isHomMalcev (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtAssociatedHomBracket hRep hKup).IsHomMalcev :=
  (kupershmidtHomPreMalcev hRep hKup).toHomBracketAlgebra_isHomMalcev
    (kupershmidtHomPreMalcev_isMultiplicative hRep hKup)

/-- `kupershmidtAssociatedHomBracket hRep hKup` is multiplicative even when `A` is not. -/
theorem kupershmidtAssociatedHomBracket_isMultiplicative (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtAssociatedHomBracket hRep hKup).IsMultiplicative :=
  (kupershmidtHomPreMalcev hRep hKup).toHomBracketAlgebra_isMultiplicative
    (kupershmidtHomPreMalcev_isMultiplicative hRep hKup)

/-- Every Kupershmidt operator `T : V →ₗ[R] M` is a `_root_.HomBracketHom` from
`kupershmidtAssociatedHomBracket hRep hKup` to `A`. -/
def kupershmidtToHomBracketHom (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    _root_.HomBracketHom (kupershmidtAssociatedHomBracket hRep hKup) A where
  toLinearMap := T
  map_twist' a := by
    simp only [kupershmidtAssociatedHomBracket_twist]
    exact (LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 a).symm
  map_bracket' a b := by
    simp only [kupershmidtAssociatedHomBracket_bracket_apply]
    exact ((HomMalcev.isKupershmidt_iff.mp hKup).2 a b).symm

@[simp, grind =] theorem kupershmidtToHomBracketHom_apply
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) (a : V) :
    kupershmidtToHomBracketHom hRep hKup a = T a := by rfl

@[simp, grind =] theorem kupershmidtToHomBracketHom_toLinearMap
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtToHomBracketHom hRep hKup).toLinearMap = T := by rfl

/-- The associated `_root_.HomBracketAlgebra` of the image Hom-pre-Malcev algebra
`LinearMap.range T` coincides with `kupershmidtRangeHomBracket hKup`. -/
theorem kupershmidtRangeHomPreMalcev_toHomBracketAlgebra_eq
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T) :
    (kupershmidtRangeHomPreMalcev hRep hKup).toHomBracketAlgebra =
      kupershmidtRangeHomBracket hKup :=
  _root_.HomBracketAlgebra.ext
    (by simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist,
          kupershmidtRangeHomPreMalcev_twist, kupershmidtRangeHomBracket_twist])
    (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
      kupershmidtRangeHomPreMalcev_commutator_eq_bracket hRep hKup x y)

end KupershmidtHomBracket

/-! ### 4. Rota–Baxter-Induced Hom-Pre-Malcev Algebras and Yau Twisting -/

section RotaBaxterInduced
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A : _root_.HomBracketAlgebra R M} {R_op : Module.End R M}

/-- Characteristic-free Hom-pre-Malcev algebra `(M, x · y = [R_op x, y], α)` induced by a
Rota–Baxter operator of weight `0` on a multiplicative Hom-bracket algebra satisfying Sagle's Hom
identity. -/
def rotaBaxterHomPreMalcevOfSagleHom (hsagle : HomMalcev.SatisfiesSagleHom A)
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) : HomPreMalcevAlgebra R M :=
  kupershmidtHomPreMalcev (HomMalcev.adjoint_isRepresentation_of_satisfiesSagleHom A hmul hsagle)
    ((HomMalcev.isKupershmidt_adjoint_iff_isRotaBaxter A R_op).mpr hRB)

theorem rotaBaxterHomPreMalcevOfSagleHom_def (hsagle : HomMalcev.SatisfiesSagleHom A)
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB =
      kupershmidtHomPreMalcev
        (HomMalcev.adjoint_isRepresentation_of_satisfiesSagleHom A hmul hsagle)
        ((HomMalcev.isKupershmidt_adjoint_iff_isRotaBaxter A R_op).mpr hRB) := by rfl

@[simp, grind =] theorem rotaBaxterHomPreMalcevOfSagleHom_mul_apply
    (hsagle : HomMalcev.SatisfiesSagleHom A) (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) (x y : M) :
    (rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB).mul x y = A.bracket (R_op x) y := by
  simp [rotaBaxterHomPreMalcevOfSagleHom_def]

@[simp, grind =] theorem rotaBaxterHomPreMalcevOfSagleHom_twist
    (hsagle : HomMalcev.SatisfiesSagleHom A) (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB).twist = A.twist := by
  simp [rotaBaxterHomPreMalcevOfSagleHom_def]

/-- `rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB` is multiplicative. -/
theorem rotaBaxterHomPreMalcevOfSagleHom_isMultiplicative (hsagle : HomMalcev.SatisfiesSagleHom A)
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB).IsMultiplicative :=
  kupershmidtHomPreMalcev_isMultiplicative
    (HomMalcev.adjoint_isRepresentation_of_satisfiesSagleHom A hmul hsagle)
    ((HomMalcev.isKupershmidt_adjoint_iff_isRotaBaxter A R_op).mpr hRB)

/-- `R_op` is a `_root_.HomBracketHom` from
`(rotaBaxterHomPreMalcevOfSagleHom ...).toHomBracketAlgebra` to `A`. -/
def rotaBaxterToHomBracketHomOfSagleHom (hsagle : HomMalcev.SatisfiesSagleHom A)
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    _root_.HomBracketHom
      (rotaBaxterHomPreMalcevOfSagleHom hsagle hmul hRB).toHomBracketAlgebra A :=
  kupershmidtToHomBracketHom (HomMalcev.adjoint_isRepresentation_of_satisfiesSagleHom A hmul hsagle)
    ((HomMalcev.isKupershmidt_adjoint_iff_isRotaBaxter A R_op).mpr hRB)

@[simp, grind =] theorem rotaBaxterToHomBracketHomOfSagleHom_apply
    (hsagle : HomMalcev.SatisfiesSagleHom A) (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) (x : M) :
    rotaBaxterToHomBracketHomOfSagleHom hsagle hmul hRB x = R_op x := by rfl

@[simp, grind =] theorem rotaBaxterToHomBracketHomOfSagleHom_toLinearMap
    (hsagle : HomMalcev.SatisfiesSagleHom A) (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterToHomBracketHomOfSagleHom hsagle hmul hRB).toLinearMap = R_op := by rfl

/-- Over an additive-torsion-free module `M`, a Rota–Baxter operator of weight `0` on a
multiplicative Hom-Malcev algebra `A` induces a multiplicative Hom-pre-Malcev algebra with
`x · y = [R_op x, y]`. -/
def rotaBaxterHomPreMalcev [IsAddTorsionFree M] [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) : HomPreMalcevAlgebra R M :=
  rotaBaxterHomPreMalcevOfSagleHom (HomMalcev.satisfiesSagleHom_of_isMultiplicative hmul) hmul hRB

theorem rotaBaxterHomPreMalcev_def [IsAddTorsionFree M] [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) : rotaBaxterHomPreMalcev hmul hRB =
      rotaBaxterHomPreMalcevOfSagleHom
        (HomMalcev.satisfiesSagleHom_of_isMultiplicative hmul) hmul hRB := by rfl

@[simp, grind =] theorem rotaBaxterHomPreMalcev_mul_apply [IsAddTorsionFree M] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) (x y : M) :
    (rotaBaxterHomPreMalcev hmul hRB).mul x y = A.bracket (R_op x) y := by
  simp [rotaBaxterHomPreMalcev_def]

@[simp, grind =] theorem rotaBaxterHomPreMalcev_twist [IsAddTorsionFree M] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcev hmul hRB).twist = A.twist := by
  simp [rotaBaxterHomPreMalcev_def]

/-- `rotaBaxterHomPreMalcev hmul hRB` is multiplicative. -/
theorem rotaBaxterHomPreMalcev_isMultiplicative [IsAddTorsionFree M] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcev hmul hRB).IsMultiplicative :=
  rotaBaxterHomPreMalcevOfSagleHom_isMultiplicative
    (HomMalcev.satisfiesSagleHom_of_isMultiplicative hmul) hmul hRB

/-- `R_op` is a `_root_.HomBracketHom` from `(rotaBaxterHomPreMalcev hmul hRB).toHomBracketAlgebra`
to `A`. -/
def rotaBaxterToHomBracketHom [IsAddTorsionFree M] [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    (hRB : HomMalcev.IsRotaBaxter A R_op) :
    _root_.HomBracketHom (rotaBaxterHomPreMalcev hmul hRB).toHomBracketAlgebra A :=
  rotaBaxterToHomBracketHomOfSagleHom
    (HomMalcev.satisfiesSagleHom_of_isMultiplicative hmul) hmul hRB

@[simp, grind =] theorem rotaBaxterToHomBracketHom_apply [IsAddTorsionFree M] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) (x : M) :
    rotaBaxterToHomBracketHom hmul hRB x = R_op x := by rfl

@[simp, grind =] theorem rotaBaxterToHomBracketHom_toLinearMap [IsAddTorsionFree M]
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterToHomBracketHom hmul hRB).toLinearMap = R_op := by rfl

/-- When `(2 : R)` is invertible, a Rota–Baxter operator of weight `0` on a multiplicative
Hom-Malcev algebra `A` induces a multiplicative Hom-pre-Malcev algebra with
`x · y = [R_op x, y]`. -/
def rotaBaxterHomPreMalcevOfInvertibleTwo [Invertible (2 : R)] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) : HomPreMalcevAlgebra R M :=
  rotaBaxterHomPreMalcevOfSagleHom (HomMalcev.satisfiesSagleHom_of_invertible_two hmul) hmul hRB

theorem rotaBaxterHomPreMalcevOfInvertibleTwo_def [Invertible (2 : R)] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    rotaBaxterHomPreMalcevOfInvertibleTwo hmul hRB =
      rotaBaxterHomPreMalcevOfSagleHom
        (HomMalcev.satisfiesSagleHom_of_invertible_two hmul) hmul hRB := by rfl

@[simp, grind =] theorem rotaBaxterHomPreMalcevOfInvertibleTwo_mul_apply [Invertible (2 : R)]
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) (x y : M) :
    (rotaBaxterHomPreMalcevOfInvertibleTwo hmul hRB).mul x y = A.bracket (R_op x) y := by
  simp [rotaBaxterHomPreMalcevOfInvertibleTwo_def]

@[simp, grind =] theorem rotaBaxterHomPreMalcevOfInvertibleTwo_twist [Invertible (2 : R)]
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcevOfInvertibleTwo hmul hRB).twist = A.twist := by
  simp [rotaBaxterHomPreMalcevOfInvertibleTwo_def]

/-- `rotaBaxterHomPreMalcevOfInvertibleTwo hmul hRB` is multiplicative. -/
theorem rotaBaxterHomPreMalcevOfInvertibleTwo_isMultiplicative [Invertible (2 : R)] [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (hRB : HomMalcev.IsRotaBaxter A R_op) :
    (rotaBaxterHomPreMalcevOfInvertibleTwo hmul hRB).IsMultiplicative :=
  rotaBaxterHomPreMalcevOfSagleHom_isMultiplicative
    (HomMalcev.satisfiesSagleHom_of_invertible_two hmul) hmul hRB

end RotaBaxterInduced

end HomPreMalcev

/-- A Rota–Baxter operator of weight `0` on an untwisted Malcev algebra `M` lifts to the
Yau-twisted Hom-Malcev algebra `(_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy α` iff
`R_op` commutes with `α`. -/
theorem HomMalcev.isRotaBaxter_twistBy_iff_commute {R M : Type*} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (α : MalcevHom R M M) {R_op : Module.End R M}
    (hRB : HomMalcev.IsRotaBaxter (_root_.HomBracketAlgebra.ofMalcevAlgebra R M) R_op) :
    HomMalcev.IsRotaBaxter
        ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M)) R_op ↔
      R_op ∘ₗ α.toLinearMap = α.toLinearMap ∘ₗ R_op := by
  have hRB2 := (HomMalcev.isRotaBaxter_iff.mp hRB).2
  have htw :
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M)).twist =
        α.toLinearMap := LinearMap.ext fun x ↦ by
    simp only [_root_.HomBracketAlgebra.twistBy_twist,
      _root_.HomBracketAlgebra.ofMalcevAlgebra_twist, MalcevHom.coe_toLinearMap]
  simp only [_root_.HomBracketAlgebra.ofMalcevAlgebra_bracket] at hRB2
  rw [HomMalcev.isRotaBaxter_iff, htw]
  refine ⟨And.left, fun hcomm ↦ ⟨hcomm, fun x y ↦ ?_⟩⟩
  have hc (u : M) : α (R_op u) = R_op (α u) := (LinearMap.congr_fun hcomm u).symm
  simp only [_root_.HomBracketAlgebra.twistBy_bracket,
    _root_.HomBracketAlgebra.ofMalcevAlgebra_bracket, MalcevHom.coe_toLinearMap, hRB2 x y, hc,
    map_add]

/-! ### 5. Characterization of Compatible Multiplicative HPM Algebras via Kupershmidt Operators -/

/-- Any surjective Kupershmidt operator on a Hom-Malcev representation `(V, ϱ, β)` forces the
target `_root_.HomBracketAlgebra A` to be multiplicative. -/
theorem HomMalcev.IsKupershmidt.isMultiplicative_of_surjective {R M V : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M}
    (hKup : HomMalcev.IsKupershmidt A ϱ β T) (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hSurj : Function.Surjective T) : A.IsMultiplicative := by
  rw [_root_.HomBracketAlgebra.isMultiplicative_iff]
  intro x y
  rcases hSurj x with ⟨a, rfl⟩
  rcases hSurj y with ⟨b, rfl⟩
  let f := HomPreMalcev.kupershmidtToHomBracketHom hRep hKup
  have hMultV := (_root_.HomBracketAlgebra.isMultiplicative_iff
    (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup)).mp
    (HomPreMalcev.kupershmidtAssociatedHomBracket_isMultiplicative hRep hKup) a b
  calc A.twist (A.bracket (T a) (T b))
      = A.twist (f ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).bracket a b)) := by
        rw [f.map_bracket]; rfl
    _ = f ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).twist
          ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).bracket a b)) :=
        (f.map_twist _).symm
    _ = f ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).bracket
          ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).twist a)
          ((HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).twist b)) := by rw [hMultV]
    _ = A.bracket (A.twist (T a)) (A.twist (T b)) := by
        rw [f.map_bracket, f.map_twist, f.map_twist]; rfl

namespace HomPreMalcev

section InvertibleKupershmidt
universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

section EquivConstruction
variable {V : Type*} [AddCommGroup V] [Module R V] {A : _root_.HomBracketAlgebra R M}
  {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] M}

/-- Bilinear product `x · y = T (ϱ x (T⁻¹ y))` transported along `T : V ≃ₗ[R] M`. -/
def compatibleEquivMul (ϱ : M →ₗ[R] Module.End R V) (T : V ≃ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ T (ϱ x (T.symm y)))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ ↦ by simp only [map_add])
    (fun r x y ↦ by simp only [map_smul])

theorem compatibleEquivMul_def (ϱ : M →ₗ[R] Module.End R V) (T : V ≃ₗ[R] M) :
    compatibleEquivMul ϱ T = LinearMap.mk₂ R (fun x y ↦ T (ϱ x (T.symm y)))
      (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply])
      (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun x y₁ y₂ ↦ by simp only [map_add])
      (fun r x y ↦ by simp only [map_smul]) := by rfl

@[simp, grind =] theorem compatibleEquivMul_apply (ϱ : M →ₗ[R] Module.End R V) (T : V ≃ₗ[R] M)
    (x y : M) : compatibleEquivMul ϱ T x y = T (ϱ x (T.symm y)) := by rfl

/-- Compatible multiplicative Hom-pre-Malcev algebra `(M, x · y = T (ϱ x (T⁻¹ y)), α)` induced by
an invertible Kupershmidt operator `T : V ≃ₗ[R] M` on `(A, ϱ, β)`. -/
def compatibleHomPreMalcevOfEquiv (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T.toLinearMap) : HomPreMalcevAlgebra R M where
  mul := compatibleEquivMul ϱ T
  twist := A.twist
  hom_pre_malcev x y z t := by
    let H : HomAlgebra R M := { mul := compatibleEquivMul ϱ T, twist := A.twist }
    let KV : HomAlgebra R V := (kupershmidtHomPreMalcev hRep hKup).toHomAlgebra
    have hTβ : ∀ v : V, A.twist (T v) = T (β v) := fun v ↦
      LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 v
    have hsymm_twist : ∀ u : M, T.symm (H.twist u) = KV.twist (T.symm u) := fun u ↦
      T.injective (by simp only [H, KV, kupershmidtHomPreMalcev_twist, T.apply_symm_apply, ← hTβ])
    have hsymm_mul : ∀ u w : M, T.symm (H.mul u w) = KV.mul (T.symm u) (T.symm w) := fun u w ↦ by
      simp only [H, KV, compatibleEquivMul_apply, kupershmidtHomPreMalcev_mul, kupershmidtMul_apply,
        LinearEquiv.coe_coe, T.symm_apply_apply, T.apply_symm_apply]
    have hsymm_comm : ∀ u w : M,
        T.symm (H.commutator u w) = KV.commutator (T.symm u) (T.symm w) := fun u w ↦ by
      simp only [HomAlgebra.commutator_apply, map_sub, hsymm_mul]
    apply T.symm.injective
    change T.symm (hpmDefect H x y z t) = T.symm 0
    simp only [hpmDefect_apply, map_add, map_sub, map_zero, hsymm_mul, hsymm_comm, hsymm_twist]
    exact (kupershmidtHomPreMalcev hRep hKup).hom_pre_malcev
      (T.symm x) (T.symm y) (T.symm z) (T.symm t)

@[simp, grind =] theorem compatibleHomPreMalcevOfEquiv_mul_apply
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T.toLinearMap)
    (x y : M) : (compatibleHomPreMalcevOfEquiv hRep hKup).mul x y = T (ϱ x (T.symm y)) := by rfl

@[simp, grind =] theorem compatibleHomPreMalcevOfEquiv_twist
    (hRep : HomMalcev.IsRepresentation A ϱ β) (hKup : HomMalcev.IsKupershmidt A ϱ β T.toLinearMap) :
    (compatibleHomPreMalcevOfEquiv hRep hKup).twist = A.twist := by rfl

/-- `compatibleHomPreMalcevOfEquiv hRep hKup` is multiplicative. -/
theorem compatibleHomPreMalcevOfEquiv_isMultiplicative (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T.toLinearMap) :
    (compatibleHomPreMalcevOfEquiv hRep hKup).IsMultiplicative := by
  have hTβ : ∀ v : V, A.twist (T v) = T (β v) := fun v ↦
    LinearMap.congr_fun (HomMalcev.isKupershmidt_iff.mp hKup).1 v
  have hsymm : ∀ u : M, T.symm (A.twist u) = β (T.symm u) := fun u ↦
    T.injective (by rw [T.apply_symm_apply, ← hTβ, T.apply_symm_apply])
  rw [HomPreMalcevAlgebra.isMultiplicative_iff]; intro x y
  simp only [compatibleHomPreMalcevOfEquiv_mul_apply, compatibleHomPreMalcevOfEquiv_twist, hTβ,
    hsymm, ← hRep.twist_apply]

/-- `compatibleHomPreMalcevOfEquiv hRep hKup` is compatible with `A`. -/
theorem compatibleHomPreMalcevOfEquiv_isCompatible (hRep : HomMalcev.IsRepresentation A ϱ β)
    (hKup : HomMalcev.IsKupershmidt A ϱ β T.toLinearMap) :
    IsCompatible (compatibleHomPreMalcevOfEquiv hRep hKup) A := by
  refine isCompatible_iff.mpr ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_, rfl⟩
  simp only [HomAlgebra.commutator_apply, compatibleHomPreMalcevOfEquiv_mul_apply, ← map_sub]
  have hbr := (HomMalcev.isKupershmidt_iff.mp hKup).2 (T.symm x) (T.symm y)
  simpa only [LinearEquiv.coe_coe, T.apply_symm_apply] using hbr.symm

end EquivConstruction

/-- Left multiplication of a compatible multiplicative Hom-pre-Malcev algebra `P` defines a
representation `(M, P.toHomAlgebra.leftMul, A.twist)` of `A`. -/
theorem HomPreMalcevAlgebra.isRepresentation_leftMul (P : HomPreMalcevAlgebra R M)
    {A : _root_.HomBracketAlgebra R M} (hMult : P.IsMultiplicative) (hComp : IsCompatible P A) :
    HomMalcev.IsRepresentation A P.toHomAlgebra.leftMul A.twist := by
  obtain ⟨hbr, htw⟩ := isCompatible_iff.mp hComp
  have hm := HomPreMalcevAlgebra.isMultiplicative_iff.mp hMult
  refine HomMalcev.isRepresentation_iff.mpr ⟨fun x ↦ LinearMap.ext fun a ↦ ?_,
    fun x y z ↦ LinearMap.ext fun t ↦ ?_⟩
  · simp only [LinearMap.comp_apply, HomAlgebra.leftMul_apply, ← htw, hm]
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      HomAlgebra.leftMul_apply, ← hbr, ← htw]
    have hp := P.hom_pre_malcev x y z t
    simp only [hpmDefect_apply, ← HomAlgebra.IsMultiplicative.twist_commutator hMult y z,
      hm x t] at hp
    rw [HomAlgebra.commutator_skew P.toHomAlgebra z x]
    simp only [map_neg, LinearMap.neg_apply]
    rw [← sub_eq_zero, ← hp]
    abel

/-- For any compatible Hom-pre-Malcev algebra `P` on `A`, `LinearMap.id` is a Kupershmidt operator
on `(A, P.toHomAlgebra.leftMul, A.twist)`. -/
theorem HomPreMalcevAlgebra.isKupershmidt_id (P : HomPreMalcevAlgebra R M)
    {A : _root_.HomBracketAlgebra R M} (hComp : IsCompatible P A) :
    HomMalcev.IsKupershmidt A P.toHomAlgebra.leftMul A.twist
      (LinearEquiv.refl R M).toLinearMap := by
  obtain ⟨hbr, _⟩ := isCompatible_iff.mp hComp
  refine HomMalcev.isKupershmidt_iff.mpr ⟨rfl, fun x y ↦ ?_⟩
  simpa only [LinearEquiv.refl_toLinearMap, LinearMap.id_coe, id_eq, HomAlgebra.leftMul_apply,
    HomAlgebra.commutator_apply] using (LinearMap.congr_fun (LinearMap.congr_fun hbr x) y).symm

/-- A `_root_.HomBracketAlgebra A` on `M` admits a compatible multiplicative Hom-pre-Malcev algebra
structure if and only if it admits an invertible Kupershmidt operator on some representation. -/
theorem exists_isMultiplicative_isCompatible_iff_exists_invertible_kupershmidt
    (A : _root_.HomBracketAlgebra R M) :
    (∃ P : HomPreMalcevAlgebra R M, P.IsMultiplicative ∧ IsCompatible P A) ↔
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module R V) (ϱ : M →ₗ[R] Module.End R V)
        (β : Module.End R V) (T : V ≃ₗ[R] M),
        HomMalcev.IsRepresentation A ϱ β ∧ HomMalcev.IsKupershmidt A ϱ β T.toLinearMap :=
  ⟨fun ⟨P, hMult, hComp⟩ ↦ ⟨M, inferInstance, inferInstance, P.toHomAlgebra.leftMul, A.twist,
      LinearEquiv.refl R M, P.isRepresentation_leftMul hMult hComp, P.isKupershmidt_id hComp⟩,
    fun ⟨_, _, _, _, _, _, hRep, hKup⟩ ↦ ⟨compatibleHomPreMalcevOfEquiv hRep hKup,
      compatibleHomPreMalcevOfEquiv_isMultiplicative hRep hKup,
      compatibleHomPreMalcevOfEquiv_isCompatible hRep hKup⟩⟩

/-- `LinearMap.id` is never a Kupershmidt operator for `HomMalcev.adjoint A` when `A.bracket ≠ 0`
(since `IsKupershmidt` forces `[x, y] = [x, y] - [y, x]`, hence `[y, x] = 0`). -/
theorem not_isKupershmidt_adjoint_id_of_bracket_ne_zero {A : _root_.HomBracketAlgebra R M}
    (hbr : A.bracket ≠ 0) :
    ¬ HomMalcev.IsKupershmidt A (HomMalcev.adjoint A) A.twist LinearMap.id := by
  intro hKup
  refine hbr (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  have hxy := (HomMalcev.isKupershmidt_iff.mp hKup).2 y x
  simp only [LinearMap.id_coe, id_eq, HomMalcev.adjoint_apply] at hxy
  exact sub_eq_self.mp hxy.symm

end InvertibleKupershmidt

end HomPreMalcev

/-! ### 6. Symplectic Hom-Malcev Algebras and Compatible Hom-Pre-Malcev Splittings -/

namespace HomMalcev
section SymplecticEquivs
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Polarized skew-symmetry `ω x y = -ω y x` of any symplectic form on a Hom-bracket algebra. -/
theorem IsSymplecticForm.skew {A : _root_.HomBracketAlgebra R M} {ω : M →ₗ[R] M →ₗ[R] R}
    (hSymp : IsSymplecticForm A ω) (x y : M) : ω x y = -ω y x := by
  have h0 := (isSymplecticForm_iff.mp hSymp).1
  refine eq_neg_of_add_eq_zero_left ?_
  have hxy := h0 (x + y)
  simp only [map_add, LinearMap.add_apply, h0, zero_add, add_zero] at hxy
  rwa [add_comm] at hxy

/-- Linear equivalence `M ≃ₗ[R] M` induced by `A.twist` when `A` is regular. -/
noncomputable def twistEquiv (A : _root_.HomBracketAlgebra R M) (hReg : IsRegular A) :
    M ≃ₗ[R] M :=
  LinearEquiv.ofBijective A.twist (isRegular_iff.mp hReg)

@[simp, grind =] theorem twistEquiv_apply (A : _root_.HomBracketAlgebra R M)
    (hReg : IsRegular A) (x : M) : twistEquiv A hReg x = A.twist x := by rfl

@[simp] theorem twistEquiv_toLinearMap (A : _root_.HomBracketAlgebra R M)
    (hReg : IsRegular A) : (twistEquiv A hReg).toLinearMap = A.twist := by rfl

@[simp, grind =] theorem twist_twistEquiv_symm (A : _root_.HomBracketAlgebra R M)
    (hReg : IsRegular A) (x : M) : A.twist ((twistEquiv A hReg).symm x) = x :=
  (twistEquiv A hReg).apply_symm_apply x

@[simp, grind =] theorem twistEquiv_symm_twist (A : _root_.HomBracketAlgebra R M)
    (hReg : IsRegular A) (x : M) : (twistEquiv A hReg).symm (A.twist x) = x :=
  (twistEquiv A hReg).symm_apply_apply x

/-- Linear equivalence `M ≃ₗ[R] Module.Dual R M` induced by a symplectic form `ω` on `A`. -/
noncomputable def symplecticEquiv {A : _root_.HomBracketAlgebra R M} {ω : M →ₗ[R] M →ₗ[R] R}
    (hSymp : IsSymplecticForm A ω) : M ≃ₗ[R] Module.Dual R M :=
  LinearEquiv.ofBijective ω (isSymplecticForm_iff.mp hSymp).2.1

@[simp, grind =] theorem symplecticEquiv_apply {A : _root_.HomBracketAlgebra R M}
    {ω : M →ₗ[R] M →ₗ[R] R} (hSymp : IsSymplecticForm A ω) (x : M) :
    symplecticEquiv hSymp x = ω x := by rfl

@[simp, grind =] theorem omega_symplecticEquiv_symm {A : _root_.HomBracketAlgebra R M}
    {ω : M →ₗ[R] M →ₗ[R] R} (hSymp : IsSymplecticForm A ω) (ξ : Module.Dual R M) :
    ω ((symplecticEquiv hSymp).symm ξ) = ξ :=
  (symplecticEquiv hSymp).apply_symm_apply ξ

@[simp, grind =] theorem symplecticEquiv_symm_omega {A : _root_.HomBracketAlgebra R M}
    {ω : M →ₗ[R] M →ₗ[R] R} (hSymp : IsSymplecticForm A ω) (x : M) :
    (symplecticEquiv hSymp).symm (ω x) = x :=
  (symplecticEquiv hSymp).symm_apply_apply x

/-- Characteristic-free coadjoint representation of a regular multiplicative Hom-bracket algebra
satisfying Sagle's Hom identity. -/
theorem coadjointRep_isRepresentation_of_satisfiesSagleHom {A : _root_.HomBracketAlgebra R M}
    (hReg : IsRegular A) (hMult : A.IsMultiplicative) (hSagle : SatisfiesSagleHom A) :
    IsRepresentation A (coadjointRep A (twistEquiv A hReg))
      (dualInvEnd (twistEquiv A hReg)).toLinearMap := by
  rw [coadjointRep_def]
  exact dualRep_isRepresentation
    ((twistEquiv_toLinearMap A hReg).symm ▸
      adjoint_isRepresentation_of_satisfiesSagleHom A hMult hSagle)

end SymplecticEquivs
end HomMalcev

namespace HomPreMalcev

section Symplectic
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A : _root_.HomBracketAlgebra R M} {ω : M →ₗ[R] M →ₗ[R] R}

/-- Twisting intertwining `A.twist ∘ₗ eω.symm = eω.symm ∘ₗ dualInvEnd eα` holds for any regular
symplectic Hom-bracket algebra without requiring multiplicativity. -/
theorem symplecticEquiv_symm_intertwine (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) :
    A.twist ∘ₗ (HomMalcev.symplecticEquiv hSymp).symm.toLinearMap =
      (HomMalcev.symplecticEquiv hSymp).symm.toLinearMap ∘ₗ
        (HomMalcev.dualInvEnd (HomMalcev.twistEquiv A hReg)).toLinearMap := by
  have hωα := (HomMalcev.isSymplecticForm_iff.mp hSymp).2.2.1
  ext ξ
  apply (HomMalcev.symplecticEquiv hSymp).injective
  ext z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, HomMalcev.symplecticEquiv_apply,
    HomMalcev.omega_symplecticEquiv_symm, HomMalcev.dualInvEnd_apply]
  conv_lhs => rw [← HomMalcev.twist_twistEquiv_symm A hReg z, hωα,
    HomMalcev.omega_symplecticEquiv_symm]

private lemma coadjointRep_omega_twist_eq (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative) (x y z : M) :
    HomMalcev.coadjointRep A (HomMalcev.twistEquiv A hReg) x (ω y) (A.twist z) =
      ω (A.twist y) (A.bracket z x) := by
  have hωα := (HomMalcev.isSymplecticForm_iff.mp hSymp).2.2.1
  have hm := (_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hMult x z
  rw [HomMalcev.coadjointRep_eval, ← hm, HomMalcev.twistEquiv_symm_twist A hReg,
    ← hωα y ((HomMalcev.twistEquiv A hReg).symm (A.bracket x z)),
    HomMalcev.twist_twistEquiv_symm A hReg, A.bracket_skew z x, map_neg]

/-- For any regular multiplicative symplectic Hom-bracket algebra `A`,
`(symplecticEquiv hSymp).symm` is an invertible Kupershmidt operator on
`(A, coadjointRep A (twistEquiv A hReg), dualInvEnd (twistEquiv A hReg))` without requiring
`SatisfiesSagleHom` or torsion-freeness. -/
theorem symplecticEquiv_symm_isKupershmidt (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative) :
    HomMalcev.IsKupershmidt A (HomMalcev.coadjointRep A (HomMalcev.twistEquiv A hReg))
      (HomMalcev.dualInvEnd (HomMalcev.twistEquiv A hReg)).toLinearMap
      (HomMalcev.symplecticEquiv hSymp).symm.toLinearMap := by
  have hcocycle := (HomMalcev.isSymplecticForm_iff.mp hSymp).2.2.2
  refine HomMalcev.isKupershmidt_iff.mpr ⟨symplecticEquiv_symm_intertwine hReg hSymp, fun ξ η ↦ ?_⟩
  set x : M := (HomMalcev.symplecticEquiv hSymp).symm ξ
  set y : M := (HomMalcev.symplecticEquiv hSymp).symm η
  have hx : ω x = ξ := HomMalcev.omega_symplecticEquiv_symm hSymp ξ
  have hy : ω y = η := HomMalcev.omega_symplecticEquiv_symm hSymp η
  apply (HomMalcev.symplecticEquiv hSymp).injective
  ext u
  rw [← HomMalcev.twist_twistEquiv_symm A hReg u]
  set z : M := (HomMalcev.twistEquiv A hReg).symm u
  simp only [LinearEquiv.coe_coe, HomMalcev.symplecticEquiv_apply,
    HomMalcev.omega_symplecticEquiv_symm, LinearMap.sub_apply, ← hx, ← hy,
    HomMalcev.symplecticEquiv_symm_omega]
  rw [coadjointRep_omega_twist_eq hReg hSymp hMult x y z,
    coadjointRep_omega_twist_eq hReg hSymp hMult y x z,
    hSymp.skew (A.twist y) (A.bracket z x), hSymp.skew (A.twist x) (A.bracket z y),
    A.bracket_skew z y, map_neg, LinearMap.neg_apply, neg_neg]
  have hc := hcocycle x y z
  rw [← sub_eq_zero, ← hc]
  abel

/-- Characteristic-free compatible multiplicative Hom-pre-Malcev algebra induced by a symplectic
form `ω` on a regular multiplicative Hom-bracket algebra satisfying `SatisfiesSagleHom`. -/
noncomputable def symplecticHomPreMalcevOfSagleHom (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative)
    (hSagle : HomMalcev.SatisfiesSagleHom A) : HomPreMalcevAlgebra R M :=
  compatibleHomPreMalcevOfEquiv
    (HomMalcev.coadjointRep_isRepresentation_of_satisfiesSagleHom hReg hMult hSagle)
    (symplecticEquiv_symm_isKupershmidt hReg hSymp hMult)

@[simp, grind =] theorem symplecticHomPreMalcevOfSagleHom_mul_apply
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) (hSagle : HomMalcev.SatisfiesSagleHom A) (x y : M) :
    (symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle).mul x y =
      (HomMalcev.symplecticEquiv hSymp).symm
        (HomMalcev.coadjointRep A (HomMalcev.twistEquiv A hReg) x (ω y)) := by rfl

@[simp, grind =] theorem symplecticHomPreMalcevOfSagleHom_twist
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) (hSagle : HomMalcev.SatisfiesSagleHom A) :
    (symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle).twist = A.twist := by rfl

/-- `symplecticHomPreMalcevOfSagleHom` is multiplicative. -/
theorem symplecticHomPreMalcevOfSagleHom_isMultiplicative (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative)
    (hSagle : HomMalcev.SatisfiesSagleHom A) :
    (symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle).IsMultiplicative :=
  compatibleHomPreMalcevOfEquiv_isMultiplicative _ _

/-- `symplecticHomPreMalcevOfSagleHom` is compatible with `A`. -/
theorem symplecticHomPreMalcevOfSagleHom_isCompatible (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative)
    (hSagle : HomMalcev.SatisfiesSagleHom A) :
    IsCompatible (symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle) A :=
  compatibleHomPreMalcevOfEquiv_isCompatible _ _

/-- Defining identity `ω (x · y) (α z) = ω (α y) [z, x]` of `symplecticHomPreMalcevOfSagleHom`. -/
theorem symplecticHomPreMalcevOfSagleHom_spec (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative)
    (hSagle : HomMalcev.SatisfiesSagleHom A) (x y z : M) :
    ω ((symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle).mul x y) (A.twist z) =
      ω (A.twist y) (A.bracket z x) := by
  rw [symplecticHomPreMalcevOfSagleHom_mul_apply, HomMalcev.omega_symplecticEquiv_symm,
    coadjointRep_omega_twist_eq hReg hSymp hMult]

/-- Uniqueness of the bilinear product satisfying `ω (mul' x y) (α z) = ω (α y) [z, x]`. -/
theorem symplecticHomPreMalcevOfSagleHom_unique (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative)
    (hSagle : HomMalcev.SatisfiesSagleHom A) {mul' : M →ₗ[R] M →ₗ[R] M}
    (hmul' : ∀ x y z : M, ω (mul' x y) (A.twist z) = ω (A.twist y) (A.bracket z x)) :
    mul' = (symplecticHomPreMalcevOfSagleHom hReg hSymp hMult hSagle).mul := by
  ext x y
  apply (HomMalcev.symplecticEquiv hSymp).injective
  ext u
  rw [← HomMalcev.twist_twistEquiv_symm A hReg u, HomMalcev.symplecticEquiv_apply,
    HomMalcev.symplecticEquiv_apply, hmul', symplecticHomPreMalcevOfSagleHom_spec]

/-- Compatible multiplicative Hom-pre-Malcev algebra induced by a symplectic form `ω` on a regular
multiplicative Hom-Malcev algebra over an additive-torsion-free module `M`. -/
noncomputable def symplecticHomPreMalcev [IsAddTorsionFree M] [A.IsHomMalcev]
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) : HomPreMalcevAlgebra R M :=
  symplecticHomPreMalcevOfSagleHom hReg hSymp hMult
    (HomMalcev.satisfiesSagleHom_of_isMultiplicative hMult)

@[simp, grind =] theorem symplecticHomPreMalcev_twist [IsAddTorsionFree M] [A.IsHomMalcev]
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) :
    (symplecticHomPreMalcev hReg hSymp hMult).twist = A.twist := by rfl

/-- `symplecticHomPreMalcev hReg hSymp hMult` is multiplicative and compatible with `A`. -/
theorem symplecticHomPreMalcev_isMultiplicative_and_isCompatible [IsAddTorsionFree M]
    [A.IsHomMalcev] (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) :
    (symplecticHomPreMalcev hReg hSymp hMult).IsMultiplicative ∧
      IsCompatible (symplecticHomPreMalcev hReg hSymp hMult) A :=
  ⟨symplecticHomPreMalcevOfSagleHom_isMultiplicative _ _ _ _,
    symplecticHomPreMalcevOfSagleHom_isCompatible _ _ _ _⟩

/-- Defining identity and uniqueness of `symplecticHomPreMalcev` on torsion-free `M`. -/
theorem symplecticHomPreMalcev_spec_and_unique [IsAddTorsionFree M] [A.IsHomMalcev]
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) :
    (∀ x y z : M, ω ((symplecticHomPreMalcev hReg hSymp hMult).mul x y) (A.twist z) =
      ω (A.twist y) (A.bracket z x)) ∧
    ∀ mul' : M →ₗ[R] M →ₗ[R] M,
      (∀ x y z : M, ω (mul' x y) (A.twist z) = ω (A.twist y) (A.bracket z x)) →
        mul' = (symplecticHomPreMalcev hReg hSymp hMult).mul :=
  ⟨symplecticHomPreMalcevOfSagleHom_spec _ _ _ _,
    fun _ h ↦ symplecticHomPreMalcevOfSagleHom_unique _ _ _ _ h⟩

/-- Compatible multiplicative Hom-pre-Malcev algebra induced by a symplectic form `ω` on a regular
multiplicative Hom-Malcev algebra when `(2 : R)` is invertible. -/
noncomputable def symplecticHomPreMalcevOfInvertibleTwo [Invertible (2 : R)] [A.IsHomMalcev]
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) : HomPreMalcevAlgebra R M :=
  symplecticHomPreMalcevOfSagleHom hReg hSymp hMult
    (HomMalcev.satisfiesSagleHom_of_invertible_two hMult)

@[simp, grind =] theorem symplecticHomPreMalcevOfInvertibleTwo_twist [Invertible (2 : R)]
    [A.IsHomMalcev] (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) :
    (symplecticHomPreMalcevOfInvertibleTwo hReg hSymp hMult).twist = A.twist := by rfl

/-- `symplecticHomPreMalcevOfInvertibleTwo` is multiplicative and compatible with `A`. -/
theorem symplecticHomPreMalcevOfInvertibleTwo_isMultiplicative_and_isCompatible
    [Invertible (2 : R)] [A.IsHomMalcev] (hReg : HomMalcev.IsRegular A)
    (hSymp : HomMalcev.IsSymplecticForm A ω) (hMult : A.IsMultiplicative) :
    (symplecticHomPreMalcevOfInvertibleTwo hReg hSymp hMult).IsMultiplicative ∧
      IsCompatible (symplecticHomPreMalcevOfInvertibleTwo hReg hSymp hMult) A :=
  ⟨symplecticHomPreMalcevOfSagleHom_isMultiplicative _ _ _ _,
    symplecticHomPreMalcevOfSagleHom_isCompatible _ _ _ _⟩

/-- Defining identity and uniqueness of `symplecticHomPreMalcevOfInvertibleTwo`. -/
theorem symplecticHomPreMalcevOfInvertibleTwo_spec_and_unique [Invertible (2 : R)] [A.IsHomMalcev]
    (hReg : HomMalcev.IsRegular A) (hSymp : HomMalcev.IsSymplecticForm A ω)
    (hMult : A.IsMultiplicative) :
    (∀ x y z : M,
      ω ((symplecticHomPreMalcevOfInvertibleTwo hReg hSymp hMult).mul x y) (A.twist z) =
        ω (A.twist y) (A.bracket z x)) ∧
    ∀ mul' : M →ₗ[R] M →ₗ[R] M,
      (∀ x y z : M, ω (mul' x y) (A.twist z) = ω (A.twist y) (A.bracket z x)) →
        mul' = (symplecticHomPreMalcevOfInvertibleTwo hReg hSymp hMult).mul :=
  ⟨symplecticHomPreMalcevOfSagleHom_spec _ _ _ _,
    fun _ h ↦ symplecticHomPreMalcevOfSagleHom_unique _ _ _ _ h⟩

end Symplectic

end HomPreMalcev

/-! ### 7. Hom-Alternative Bimodules, Kupershmidt Operators, and Hom-Pre-Alternative Bridges -/

namespace HomAlternative

section BimoduleToRepresentation
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Every multiplicative bimodule `(V, l, r, β)` over a multiplicative Hom-alternative algebra `A`
induces a representation `(V, l - r, β)` of `A.toHomBracketAlgebra` over any commutative ring
`R`. -/
theorem IsMultiplicativeBimodule.isRepresentation_sub {A : HomAlternativeAlgebra R M}
    (hMultA : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hMultBim : IsMultiplicativeBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra (l - r) β := by
  obtain ⟨hBim, hβl, hβr⟩ := isMultiplicativeBimodule_iff.mp hMultBim
  have hβl_app : ∀ (u : M) (b : V), β (l u b) = l (A.twist u) (β b) := fun u b ↦
    LinearMap.congr_fun (hβl u) b
  have hβr_app : ∀ (u : M) (b : V), β (r u b) = r (A.twist u) (β b) := fun u b ↦
    LinearMap.congr_fun (hβr u) b
  have hinter : ∀ x : M, (l - r) (A.toHomBracketAlgebra.twist x) ∘ₗ β =
      β ∘ₗ (l - r) x := fun x ↦ LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      HomAlternativeAlgebra.toHomBracketAlgebra_twist, map_sub, hβl_app, hβr_app]
  refine HomMalcev.isRepresentation_iff.mpr ⟨hinter, fun x y z ↦ LinearMap.ext fun a ↦ ?_⟩
  let S := semidirect A hBim
  have hMultS : S.IsMultiplicative := HomAlgebra.isMultiplicative_iff.mpr fun p q ↦ by
    simp only [S, semidirect_mul, semidirect_twist]
    simpa only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist] using
      HomAlgebra.isMultiplicative_iff.mp
        ((isMultiplicativeBimodule_iff_semidirect hMultA l r β).mp hMultBim).2 p q
  have hsagle := congrArg Prod.snd ((HomAlgebra.satisfiesSagleHom_iff.mp
    (S.satisfiesSagleHom_commutator hMultS)) (y, 0) (x, 0) (z, 0) (0, a))
  simp only [HomAlgebra.commutatorHomAlgebra_mul, HomAlgebra.commutatorHomAlgebra_twist,
    HomAlgebra.commutator_apply, S, semidirect_mul, semidirect_twist, semidirectMul_apply,
    semidirectHom_apply, Prod.snd_sub, Prod.snd_add, map_zero, LinearMap.zero_apply,
    add_zero, zero_add, map_sub, LinearMap.sub_apply, hβl_app, hβr_app] at hsagle
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    HomAlternativeAlgebra.toHomBracketAlgebra_bracket,
    HomAlternativeAlgebra.toHomBracketAlgebra_twist, HomAlgebra.commutator_apply, map_sub]
  rw [← sub_eq_zero] at hsagle ⊢
  rw [← hsagle]
  abel

/-- Every Kupershmidt operator on a Hom-alternative algebra `A` with respect to `(V, l, r, β)` is
a Kupershmidt operator on `A.toHomBracketAlgebra` with respect to `(V, l - r, β)`. -/
theorem IsKupershmidt.toHomMalcev {A : HomAlternativeAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    HomMalcev.IsKupershmidt A.toHomBracketAlgebra (l - r) β T := by
  obtain ⟨h1, h2⟩ := isKupershmidt_iff.mp hKup
  refine HomMalcev.isKupershmidt_iff.mpr
    ⟨by simpa only [HomAlternativeAlgebra.toHomBracketAlgebra_twist] using h1, fun a b ↦ ?_⟩
  simp only [HomAlternativeAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    h2 a b, h2 b a, LinearMap.sub_apply, ← map_sub]
  congr 1; abel

/-- Every Rota–Baxter operator of weight `0` on a Hom-alternative algebra `A` is a Rota–Baxter
operator of weight `0` on `A.toHomBracketAlgebra`. -/
theorem IsRotaBaxter.toHomMalcev {A : HomAlternativeAlgebra R M} {R_op : Module.End R M}
    (hRB : IsRotaBaxter A R_op) : HomMalcev.IsRotaBaxter A.toHomBracketAlgebra R_op := by
  obtain ⟨h1, h2⟩ := isRotaBaxter_iff.mp hRB
  refine HomMalcev.isRotaBaxter_iff.mpr
    ⟨by simpa only [HomAlternativeAlgebra.toHomBracketAlgebra_twist] using h1, fun x y ↦ ?_⟩
  simp only [HomAlternativeAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    h2 x y, h2 y x, map_add, map_sub]
  abel

/-- The Hom-pre-Malcev product induced via `kupershmidtHomPreMalcev` on `(V, l - r, β)` agrees with
`a ≻ b - b ≺ a` on `kupershmidtHomPreAlternative`. -/
theorem kupershmidtHomPreMalcev_mul_eq_subAdjacent {A : HomAlternativeAlgebra R M}
    (hMultA : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    {T : V →ₗ[R] M} (hMultBim : IsMultiplicativeBimodule A l r β) (hKup : IsKupershmidt A l r β T) :
    (HomPreMalcev.kupershmidtHomPreMalcev (hMultBim.isRepresentation_sub hMultA)
        hKup.toHomMalcev).mul =
      (kupershmidtHomPreAlternative (isMultiplicativeBimodule_iff.mp hMultBim).1
        hKup).subAdjacentPreMalcevMul := by
  rw [HomPreMalcev.kupershmidtHomPreMalcev_mul,
    kupershmidtHomPreAlternative_subAdjacentPreMalcevMul]

/-- Multiplicative Hom-alternative commutator algebras satisfy `SatisfiesSagleHom`. -/
theorem HomAlternativeAlgebra.toHomBracketAlgebra_satisfiesSagleHom
    (A : HomAlternativeAlgebra R M) (hMultA : A.IsMultiplicative) :
    HomMalcev.SatisfiesSagleHom A.toHomBracketAlgebra := by
  rw [HomMalcev.satisfiesSagleHom_iff]; intro x y z t
  simpa only [HomAlternativeAlgebra.toHomBracketAlgebra_bracket,
    HomAlternativeAlgebra.toHomBracketAlgebra_twist, HomAlgebra.commutatorHomAlgebra_mul,
    HomAlgebra.commutatorHomAlgebra_twist] using
    (HomAlgebra.satisfiesSagleHom_iff.mp (A.satisfiesSagleHom_commutator hMultA)) x y z t

/-- For a Rota–Baxter operator of weight `0` on a multiplicative Hom-alternative algebra `A`, the
induced Hom-pre-Malcev product on `A.toHomBracketAlgebra` equals `x ≻ y - y ≺ x`. -/
theorem rotaBaxterHomPreMalcev_mul_eq_subAdjacent {A : HomAlternativeAlgebra R M}
    (hMultA : A.IsMultiplicative) {R_op : Module.End R M} (hRB : IsRotaBaxter A R_op) (x y : M) :
    (HomPreMalcev.rotaBaxterHomPreMalcevOfSagleHom
        (A.toHomBracketAlgebra_satisfiesSagleHom hMultA)
        (A.toHomBracketAlgebra_isMultiplicative hMultA) hRB.toHomMalcev).mul x y =
      (rotaBaxterHomPreAlternative hRB).subAdjacentPreMalcevMul x y := by
  simp only [HomPreMalcev.rotaBaxterHomPreMalcevOfSagleHom_mul_apply,
    HomAlternativeAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    rotaBaxterHomPreAlternative_subAdjacentPreMalcevMul_apply]

end BimoduleToRepresentation

end HomAlternative

namespace HomPreAlternative

namespace HomPreAlternativeAlgebra
section SubAdjacentHomPreMalcev
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over an additive-torsion-free module `M`, every multiplicative Hom-pre-alternative algebra
`(M, ≺, ≻, α)` induces a multiplicative Hom-pre-Malcev algebra `(M, x ≻ y - y ≺ x, α)`. -/
def toHomPreMalcevAlgebra [IsAddTorsionFree M] (A : HomPreAlternativeAlgebra R M)
    (hMult : A.IsMultiplicative) : HomPreMalcev.HomPreMalcevAlgebra R M :=
  HomPreMalcev.kupershmidtHomPreMalcev
    ((A.isMultiplicativeBimodule_succ_prec hMult).isRepresentation_sub
      hMult.toHomAlternativeAlgebra)
    A.isKupershmidt_id.toHomMalcev

theorem toHomPreMalcevAlgebra_def [IsAddTorsionFree M] (A : HomPreAlternativeAlgebra R M)
    (hMult : A.IsMultiplicative) : A.toHomPreMalcevAlgebra hMult =
      HomPreMalcev.kupershmidtHomPreMalcev
        ((A.isMultiplicativeBimodule_succ_prec hMult).isRepresentation_sub
          hMult.toHomAlternativeAlgebra)
        A.isKupershmidt_id.toHomMalcev := by rfl

@[simp, grind =] theorem toHomPreMalcevAlgebra_mul [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebra hMult).mul = A.subAdjacentPreMalcevMul := by
  ext x y
  simp only [toHomPreMalcevAlgebra_def, HomPreMalcev.kupershmidtHomPreMalcev_mul,
    HomPreMalcev.kupershmidtMul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.id_coe, id_eq, subAdjacentPreMalcevMul_apply]

@[simp, grind =] theorem toHomPreMalcevAlgebra_twist [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebra hMult).twist = A.twist := by
  simp only [toHomPreMalcevAlgebra_def, HomPreMalcev.kupershmidtHomPreMalcev_twist]

/-- `A.toHomPreMalcevAlgebra hMult` is multiplicative. -/
theorem toHomPreMalcevAlgebra_isMultiplicative [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebra hMult).IsMultiplicative :=
  HomPreMalcev.kupershmidtHomPreMalcev_isMultiplicative _ _

/-- Commutativity of the Hom-pre-alternative/Hom-pre-Malcev admissibility square on
additive-torsion-free `M`: passing to `(M, x ≻ y - y ≺ x, α)` and taking commutators agrees with
totalizing `(M, x ≺ y + x ≻ y, α)` and taking commutators. -/
theorem toHomPreMalcevAlgebra_toHomBracketAlgebra_eq [IsAddTorsionFree M]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebra hMult).toHomBracketAlgebra =
      A.toHomAlternativeAlgebra.toHomBracketAlgebra := by
  refine _root_.HomBracketAlgebra.ext (by simp) (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  simp only [HomPreMalcev.HomPreMalcevAlgebra.toHomBracketAlgebra_bracket,
    HomAlternative.HomAlternativeAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    toHomPreMalcevAlgebra_mul, subAdjacentPreMalcevMul_apply, toHomAlternativeAlgebra_mul,
    totalMul_apply]
  abel

private lemma eq_of_add_sub_twice_invTwo [Invertible (2 : R)] {u v : M}
    (h : u - v + u - v = 0) : u = v := by
  have h2 : (2 : R) • (u - v) = 0 := by
    rw [show (2 : R) = 1 + 1 by ring, add_smul, one_smul, ← h]; abel
  exact sub_eq_zero.mp (by rw [← one_smul R (u - v), ← invOf_mul_self (2 : R), mul_smul, h2,
    smul_zero])

/-- When `(2 : R)` is invertible, `(M, succ, prec.flip, twist)` is a multiplicative bimodule over
`A.toHomAlternativeAlgebraOfInvertibleTwo`. -/
theorem isMultiplicativeBimodule_succ_prec_of_invertible_two [Invertible (2 : R)]
    {A : HomPreAlternativeAlgebra R M} (hMult : A.IsMultiplicative) :
    HomAlternative.IsMultiplicativeBimodule A.toHomAlternativeAlgebraOfInvertibleTwo
      A.succ A.prec.flip A.twist := by
  obtain ⟨hprec, hsucc⟩ := isMultiplicative_iff.mp hMult
  refine HomAlternative.isMultiplicativeBimodule_iff.mpr ⟨HomAlternative.isBimodule_iff.mpr
    ⟨fun x ↦ LinearMap.ext fun z ↦ ?_, fun x ↦ LinearMap.ext fun z ↦ ?_,
      fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩,
    fun x ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, toHomAlternativeAlgebraOfInvertibleTwo_twist]
      exact hsucc x z,
    fun x ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply,
        toHomAlternativeAlgebraOfInvertibleTwo_twist]
      exact hprec z x⟩
  · simp only [LinearMap.comp_apply, toHomAlternativeAlgebraOfInvertibleTwo_mul,
      toHomAlternativeAlgebraOfInvertibleTwo_twist, totalMul_def]
    exact eq_of_add_sub_twice_invTwo (R := R) (A.hom_pre_alt₃ x x z)
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply,
      toHomAlternativeAlgebraOfInvertibleTwo_mul, toHomAlternativeAlgebraOfInvertibleTwo_twist,
      totalMul_def]
    exact (eq_of_add_sub_twice_invTwo (R := R) (A.hom_pre_alt₄ z x x)).symm
  · have h := A.hom_pre_alt₁ x z y
    simp only [LinearMap.add_apply, map_add] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      toHomAlternativeAlgebraOfInvertibleTwo_mul, toHomAlternativeAlgebraOfInvertibleTwo_twist,
      totalMul_apply, map_add]
    rw [← sub_eq_zero, ← h]
    abel
  · have h := A.hom_pre_alt₂ y z x
    simp only [LinearMap.add_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      toHomAlternativeAlgebraOfInvertibleTwo_mul, toHomAlternativeAlgebraOfInvertibleTwo_twist,
      totalMul_apply]
    rw [← sub_eq_zero, ← h]
    abel

/-- When `(2 : R)` is invertible, `LinearMap.id` is a Kupershmidt operator on
`A.toHomAlternativeAlgebraOfInvertibleTwo`. -/
theorem isKupershmidt_id_of_invertible_two [Invertible (2 : R)] (A : HomPreAlternativeAlgebra R M) :
    HomAlternative.IsKupershmidt A.toHomAlternativeAlgebraOfInvertibleTwo
      A.succ A.prec.flip A.twist LinearMap.id := by
  rw [HomAlternative.isKupershmidt_iff]
  refine ⟨LinearMap.ext fun x ↦ by simp, fun a b ↦ ?_⟩
  simp only [toHomAlternativeAlgebraOfInvertibleTwo_mul, totalMul_apply, LinearMap.id_coe, id_eq,
    LinearMap.flip_apply, add_comm]

/-- When `(2 : R)` is invertible, every multiplicative Hom-pre-alternative algebra `(M, ≺, ≻, α)`
induces a multiplicative Hom-pre-Malcev algebra `(M, x ≻ y - y ≺ x, α)`. -/
def toHomPreMalcevAlgebraOfInvertibleTwo [Invertible (2 : R)] (A : HomPreAlternativeAlgebra R M)
    (hMult : A.IsMultiplicative) : HomPreMalcev.HomPreMalcevAlgebra R M :=
  HomPreMalcev.kupershmidtHomPreMalcev
    ((isMultiplicativeBimodule_succ_prec_of_invertible_two hMult).isRepresentation_sub
      hMult.toHomAlternativeAlgebraOfInvertibleTwo)
    (isKupershmidt_id_of_invertible_two A).toHomMalcev

theorem toHomPreMalcevAlgebraOfInvertibleTwo_def [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    A.toHomPreMalcevAlgebraOfInvertibleTwo hMult =
      HomPreMalcev.kupershmidtHomPreMalcev
        ((isMultiplicativeBimodule_succ_prec_of_invertible_two hMult).isRepresentation_sub
          hMult.toHomAlternativeAlgebraOfInvertibleTwo)
        (isKupershmidt_id_of_invertible_two A).toHomMalcev := by rfl

@[simp, grind =] theorem toHomPreMalcevAlgebraOfInvertibleTwo_mul [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebraOfInvertibleTwo hMult).mul = A.subAdjacentPreMalcevMul := by
  ext x y
  simp only [toHomPreMalcevAlgebraOfInvertibleTwo_def, HomPreMalcev.kupershmidtHomPreMalcev_mul,
    HomPreMalcev.kupershmidtMul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.id_coe, id_eq, subAdjacentPreMalcevMul_apply]

@[simp, grind =] theorem toHomPreMalcevAlgebraOfInvertibleTwo_twist [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebraOfInvertibleTwo hMult).twist = A.twist := by
  simp only [toHomPreMalcevAlgebraOfInvertibleTwo_def,
    HomPreMalcev.kupershmidtHomPreMalcev_twist]

/-- `A.toHomPreMalcevAlgebraOfInvertibleTwo hMult` is multiplicative. -/
theorem toHomPreMalcevAlgebraOfInvertibleTwo_isMultiplicative [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebraOfInvertibleTwo hMult).IsMultiplicative :=
  HomPreMalcev.kupershmidtHomPreMalcev_isMultiplicative _ _

/-- Commutativity of the Hom-pre-alternative/Hom-pre-Malcev admissibility square when `(2 : R)` is
invertible. -/
theorem toHomPreMalcevAlgebraOfInvertibleTwo_toHomBracketAlgebra_eq [Invertible (2 : R)]
    (A : HomPreAlternativeAlgebra R M) (hMult : A.IsMultiplicative) :
    (A.toHomPreMalcevAlgebraOfInvertibleTwo hMult).toHomBracketAlgebra =
      A.toHomAlternativeAlgebraOfInvertibleTwo.toHomBracketAlgebra := by
  refine _root_.HomBracketAlgebra.ext (by simp) (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  simp only [HomPreMalcev.HomPreMalcevAlgebra.toHomBracketAlgebra_bracket,
    HomAlternative.HomAlternativeAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    toHomPreMalcevAlgebraOfInvertibleTwo_mul, subAdjacentPreMalcevMul_apply,
    toHomAlternativeAlgebraOfInvertibleTwo_mul, totalMul_apply]
  abel

/-- Verbatim printed difference `x ≺ y - x ≻ y` on a Hom-pre-alternative algebra. -/
def printedSubAdjacentFormula (A : HomPreAlternativeAlgebra R M) : M →ₗ[R] M →ₗ[R] M :=
  A.prec - A.succ

theorem printedSubAdjacentFormula_def (A : HomPreAlternativeAlgebra R M) :
    A.printedSubAdjacentFormula = A.prec - A.succ := by rfl

@[simp, grind =] theorem printedSubAdjacentFormula_apply (A : HomPreAlternativeAlgebra R M)
    (x y : M) : A.printedSubAdjacentFormula x y = A.prec x y - A.succ x y := by rfl

end SubAdjacentHomPreMalcev
end HomPreAlternativeAlgebra

end HomPreAlternative

end Papers.arxiv_2205_03762

end
