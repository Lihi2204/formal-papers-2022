module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2205_03762.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hom-Malcev Admissibility, Representations, Duals, and Kupershmidt Operators

Hom-Malcev identities, Hom-alternative admissibility, representations, semidirect products, Yau
twisting, contragredient/coadjoint representations, and Kupershmidt operators for Section 2 of
Harrathi–Mabrouk–Ncib–Silvestrov (`arXiv:2205.03762v1`), proved on `_root_.HomBracketAlgebra` and
`_root_.HomBracketHom` from `PaperLib.Algebra.HomAlgebra.Malcev`.

## Main declarations
* `HomAlgebra`: `homMalcevOfSagleHom`, `homMalcevOfSagleHom_isHomMalcev`,
  `isHomMalcevAdmissible_of_satisfiesSagleHom`, `nonEmptyHomMalcev_iff_satisfiesSagleHom`.
* `HomAlternative`: `HomAlternativeAlgebra.satisfiesSagleHom_commutator`, `isHomMalcevAdmissible`,
  `toHomBracketAlgebra`, `toHomBracketAlgebra_isHomMalcev`, `toHomBracketAlgebra_isMultiplicative`,
  `nonMultHomAltCounterexample_not_isHomMalcevAdmissible`.
* `HomMalcev`: `sagleHomDefect`, `two_nsmul_sagleHomDefect_eq_zero`,
  `satisfiesSagleHom_of_isMultiplicative`, `satisfiesSagleHom_of_invertible_two`,
  `so3ScaledHomMalcev`, `semidirectHomBracket`, `isRepresentation_iff_exists_semidirectHomBracket`,
  `semidirectPrintedFormula_not_additive`, `not_isRepresentation_nonMultSemidirect`,
  `adjoint_isRepresentation`, `alphaTwistedRep_isRepresentation`, `twistByMalcevHom`,
  `twistRep_isRepresentation`, `dualRep_isRepresentation`, `dualAction_not_isRepresentation`,
  `dualRep_dualRep_eval`, `dualRep_dualRep_equiv`, `coadjointRep_isRepresentation`,
  `coadjointSemidirectHomBracket`, `isKupershmidt_adjoint_iff_isRotaBaxter`, `twistKupershmidt`,
  `isKupershmidt_iff_kupershmidtGraph_closed`, `kupershmidtGraphHomBracket`,
  `kupershmidtGraphSubtypeHom`, `isKupershmidt_iff_isNijenhuis_kupershmidtNijenhuisMatrix`.

## Source correspondence
* `main.tex` (`arXiv:2205.03762v1`), Section 2: `\label{homalt}`, `\label{Char2: eq2}`.

## Formalization Notes
* Sagle equivalence, Hom-alternative admissibility, and adjoint/coadjoint representations require
  multiplicativity of `α` (`so3ScaledHomMalcev`, `nonMultHomAltCounterexample`).
* `\label{semidirectprduct HomMalcev}` prints `\varrho(x)a - \varrho(y)b` (non-additive when
  `\varrho \neq 0`, `semidirectPrintedFormula_not_additive`), and recovering intertwining from
  `M × V` requires multiplicativity (`not_isRepresentation_nonMultSemidirect`).
-/

public section

namespace Papers.arxiv_2205_03762

/-! ### 1. Equivalence of Hom-Malcev and Sagle-type Hom identities -/
namespace HomAlgebra
section SagleToMalcev
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
private lemma mul_skew_of_self (H : HomAlgebra R M) (hself : ∀ x : M, H.mul x x = 0) (x y : M) :
    H.mul x y = -H.mul y x := by
  refine eq_neg_of_add_eq_zero_left ?_; have h := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h; rwa [add_comm] at h
/-- Packages an alternating `HomAlgebra` `(M, mul, twist)` as a `_root_.HomBracketAlgebra`. -/
def homMalcevOfSagleHom (H : HomAlgebra R M) (hself : ∀ x : M, H.mul x x = 0) :
    _root_.HomBracketAlgebra R M where
  toHomModule := H.toHomModule
  bracket := H.mul
  bracket_self := hself
@[grind =] theorem homMalcevOfSagleHom_toHomModule (H : HomAlgebra R M)
    (hself : ∀ x : M, H.mul x x = 0) :
    (H.homMalcevOfSagleHom hself).toHomModule = H.toHomModule := by rfl
@[simp, grind =] theorem homMalcevOfSagleHom_bracket (H : HomAlgebra R M)
    (hself : ∀ x : M, H.mul x x = 0) : (H.homMalcevOfSagleHom hself).bracket = H.mul := by rfl
@[simp, grind =] theorem homMalcevOfSagleHom_twist (H : HomAlgebra R M)
    (hself : ∀ x : M, H.mul x x = 0) : (H.homMalcevOfSagleHom hself).twist = H.twist := by rfl
/-- Any multiplicative alternating `HomAlgebra` satisfying `SatisfiesSagleHom` is Hom-Malcev. -/
theorem homMalcevOfSagleHom_isHomMalcev (H : HomAlgebra R M) (hmul : H.IsMultiplicative)
    (hself : ∀ x : M, H.mul x x = 0) (hsagle : H.SatisfiesSagleHom) :
    (H.homMalcevOfSagleHom hself).IsHomMalcev := by
  rw [isHomMalcev_iff_homJacobian]; intro x y z
  have sk := mul_skew_of_self H hself; have hm := isMultiplicative_iff.mp hmul
  have hs := (satisfiesSagleHom_iff.mp hsagle) x y z x
  rw [hself x, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero] at hs
  have hL : H.mul (H.twist (H.mul x z)) (H.twist (H.mul y x)) =
      H.mul (H.mul (H.twist x) (H.twist y)) (H.twist (H.mul x z)) := by
    rw [sk (H.twist (H.mul x z)) (H.twist (H.mul y x)), sk y x, map_neg, hm x y]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h1 : H.mul (H.mul (H.twist y) (H.mul x z)) (H.twist (H.twist x)) =
      H.mul (H.mul (H.mul z x) (H.twist y)) (H.twist (H.twist x)) := by
    rw [sk (H.twist y) (H.mul x z), sk x z]; simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : H.mul (H.mul (H.mul x z) (H.twist x)) (H.twist (H.twist y)) =
      -H.mul (H.mul (H.mul z x) (H.twist x)) (H.twist (H.twist y)) := by
    rw [sk x z]; simp only [map_neg, LinearMap.neg_apply]
  rw [hL] at hs
  simp only [homMalcevOfSagleHom_bracket, homMalcevOfSagleHom_twist, homJacobian_apply, map_add,
    LinearMap.add_apply]
  rw [h1, h2, hs]; abel
/-- Multiplicative `H` with Sagle-satisfying commutator is Hom-Malcev admissible. -/
theorem isHomMalcevAdmissible_of_satisfiesSagleHom {H : HomAlgebra R M} (hmul : H.IsMultiplicative)
    (hsagle : H.commutatorHomAlgebra.SatisfiesSagleHom) : H.IsHomMalcevAdmissible :=
  (isHomMalcev_iff_homJacobian H.commutatorHomBracket).mp
    (H.commutatorHomAlgebra.homMalcevOfSagleHom_isHomMalcev hmul.commutator
      H.commutator_self hsagle)
end SagleToMalcev
end HomAlgebra
namespace HomMalcev
section SagleEquivalence
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Four-variable Sagle-type Hom defect `S_α(x, y, z, t)` on a `_root_.HomBracketAlgebra A`. -/
def sagleHomDefect (A : _root_.HomBracketAlgebra R M) (x y z t : M) : M :=
  A.bracket (A.twist (A.bracket x z)) (A.twist (A.bracket y t)) -
    (A.bracket (A.bracket (A.bracket x y) (A.twist z)) (A.twist (A.twist t)) +
      A.bracket (A.bracket (A.bracket y z) (A.twist t)) (A.twist (A.twist x)) +
      A.bracket (A.bracket (A.bracket z t) (A.twist x)) (A.twist (A.twist y)) +
      A.bracket (A.bracket (A.bracket t x) (A.twist y)) (A.twist (A.twist z)))
/-- Definitional unfolding of `HomMalcev.sagleHomDefect`. -/
theorem sagleHomDefect_def (A : _root_.HomBracketAlgebra R M) :
    sagleHomDefect A = fun x y z t ↦
      A.bracket (A.twist (A.bracket x z)) (A.twist (A.bracket y t)) -
        (A.bracket (A.bracket (A.bracket x y) (A.twist z)) (A.twist (A.twist t)) +
          A.bracket (A.bracket (A.bracket y z) (A.twist t)) (A.twist (A.twist x)) +
          A.bracket (A.bracket (A.bracket z t) (A.twist x)) (A.twist (A.twist y)) +
          A.bracket (A.bracket (A.bracket t x) (A.twist y)) (A.twist (A.twist z))) := by rfl
/-- Pointwise evaluation formula for `HomMalcev.sagleHomDefect`. -/
@[grind =] theorem sagleHomDefect_apply (A : _root_.HomBracketAlgebra R M) (x y z t : M) :
    sagleHomDefect A x y z t = A.bracket (A.twist (A.bracket x z)) (A.twist (A.bracket y t)) -
      (A.bracket (A.bracket (A.bracket x y) (A.twist z)) (A.twist (A.twist t)) +
        A.bracket (A.bracket (A.bracket y z) (A.twist t)) (A.twist (A.twist x)) +
        A.bracket (A.bracket (A.bracket z t) (A.twist x)) (A.twist (A.twist y)) +
        A.bracket (A.bracket (A.bracket t x) (A.twist y)) (A.twist (A.twist z))) := by rfl
/-- `SatisfiesSagleHom A` holds if and only if `sagleHomDefect A` vanishes identically. -/
theorem satisfiesSagleHom_iff_sagleHomDefect_eq_zero {A : _root_.HomBracketAlgebra R M} :
    SatisfiesSagleHom A ↔ ∀ x y z t : M, sagleHomDefect A x y z t = 0 := by
  simp only [satisfiesSagleHom_iff, sagleHomDefect_apply, sub_eq_zero]
private def homMalcevLinearized (A : _root_.HomBracketAlgebra R M) (x w y z : M) : M :=
  HomAlgebra.homJacobian A.bracket A.twist (A.twist x) (A.twist y) (A.bracket w z) +
    HomAlgebra.homJacobian A.bracket A.twist (A.twist w) (A.twist y) (A.bracket x z) -
    A.bracket (HomAlgebra.homJacobian A.bracket A.twist x y z) (A.twist (A.twist w)) -
    A.bracket (HomAlgebra.homJacobian A.bracket A.twist w y z) (A.twist (A.twist x))
private lemma homJacobian_add_left (A : _root_.HomBracketAlgebra R M) (x₁ x₂ y z : M) :
    HomAlgebra.homJacobian A.bracket A.twist (x₁ + x₂) y z =
      HomAlgebra.homJacobian A.bracket A.twist x₁ y z +
        HomAlgebra.homJacobian A.bracket A.twist x₂ y z := by
  simp only [HomAlgebra.homJacobian_apply, map_add, LinearMap.add_apply]; abel
private lemma homJacobian_add_right (A : _root_.HomBracketAlgebra R M) (x y z₁ z₂ : M) :
    HomAlgebra.homJacobian A.bracket A.twist x y (z₁ + z₂) =
      HomAlgebra.homJacobian A.bracket A.twist x y z₁ +
        HomAlgebra.homJacobian A.bracket A.twist x y z₂ := by
  simp only [HomAlgebra.homJacobian_apply, map_add, LinearMap.add_apply]; abel
private lemma homMalcevLinearized_eq_zero (A : _root_.HomBracketAlgebra R M) [A.IsHomMalcev]
    (x w y z : M) : homMalcevLinearized A x w y z = 0 := by
  have hm := (HomAlgebra.isHomMalcev_iff_homJacobian A).mp inferInstance
  have hxw := hm (x + w) y z
  rw [map_add A.twist, map_add A.bracket, LinearMap.add_apply, homJacobian_add_left,
    homJacobian_add_right, homJacobian_add_right, homJacobian_add_left, map_add A.bracket,
    LinearMap.add_apply, map_add A.twist, map_add (A.bracket _), map_add (A.bracket _),
    hm x y z, hm w y z] at hxw
  rw [homMalcevLinearized, ← sub_eq_zero.mpr hxw]; abel
private lemma two_nsmul_sagleHomDefect_eq_homMalcevLinearized {A : _root_.HomBracketAlgebra R M}
    (hmul : A.IsMultiplicative) (x y z t : M) : (2 : ℕ) • sagleHomDefect A x y z t =
      homMalcevLinearized A x y z t - homMalcevLinearized A x z t y +
        homMalcevLinearized A x t y z := by
  have hm := (_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hmul
  simp only [homMalcevLinearized, HomAlgebra.homJacobian_apply, sagleHomDefect_apply, two_nsmul,
    map_add, LinearMap.add_apply, ← hm]
  have sk2 (a b c d : M) : A.twist (A.bracket (A.bracket a b) (A.bracket c d)) =
      A.twist (A.bracket (A.bracket c d) (A.bracket b a)) := by
    rw [A.bracket_skew (A.bracket a b) (A.bracket c d), A.bracket_skew a b]
    simp only [map_neg, neg_neg]
  have sk3a (a b c d : M) :
      A.bracket (A.bracket (A.twist a) (A.bracket b c)) (A.twist (A.twist d)) =
        A.bracket (A.bracket (A.bracket c b) (A.twist a)) (A.twist (A.twist d)) := by
    rw [A.bracket_skew (A.twist a) (A.bracket b c), A.bracket_skew b c]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have sk3b (a b c d : M) :
      A.bracket (A.bracket (A.bracket a b) (A.twist c)) (A.twist (A.twist d)) =
        -A.bracket (A.bracket (A.bracket b a) (A.twist c)) (A.twist (A.twist d)) := by
    rw [A.bracket_skew a b]; simp only [map_neg, LinearMap.neg_apply]
  rw [sk2 y z x t, sk2 t y x z, sk2 z t x y, sk3a z y t x, sk3b y t x z, sk3a z x t y,
    sk3b x t y z, sk3a t z y x, sk3b z y x t, sk3a t x y z, sk3b y x t z, sk3b x y t z,
    sk3a y t z x, sk3b t z x y, sk3a y x z t]; abel
/-- In every multiplicative Hom-Malcev `_root_.HomBracketAlgebra`, `2 • sagleHomDefect = 0`. -/
theorem two_nsmul_sagleHomDefect_eq_zero {A : _root_.HomBracketAlgebra R M} [A.IsHomMalcev]
    (hmul : A.IsMultiplicative) (x y z t : M) : (2 : ℕ) • sagleHomDefect A x y z t = 0 := by
  rw [two_nsmul_sagleHomDefect_eq_homMalcevLinearized hmul, homMalcevLinearized_eq_zero,
    homMalcevLinearized_eq_zero, homMalcevLinearized_eq_zero, sub_zero, add_zero]
/-- Multiplicative Hom-Malcev algebras over additive-torsion-free modules satisfy Sagle's law. -/
theorem satisfiesSagleHom_of_isMultiplicative [IsAddTorsionFree M]
    {A : _root_.HomBracketAlgebra R M} [A.IsHomMalcev] (hmul : A.IsMultiplicative) :
    SatisfiesSagleHom A := by
  rw [satisfiesSagleHom_iff_sagleHomDefect_eq_zero]; intro x y z t
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
    (by rw [two_nsmul_sagleHomDefect_eq_zero hmul, smul_zero])
/-- Multiplicative Hom-Malcev algebras with `2` invertible in `R` satisfy `SatisfiesSagleHom`. -/
theorem satisfiesSagleHom_of_invertible_two [Invertible (2 : R)] {A : _root_.HomBracketAlgebra R M}
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) : SatisfiesSagleHom A := by
  rw [satisfiesSagleHom_iff_sagleHomDefect_eq_zero]; intro x y z t
  have h2 : (2 : R) • sagleHomDefect A x y z t = 0 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul R 2 (sagleHomDefect A x y z t)).trans
      (two_nsmul_sagleHomDefect_eq_zero hmul x y z t)
  rw [← one_smul R (sagleHomDefect A x y z t), ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
end SagleEquivalence
/-- Over a characteristic-zero field `K`, multiplicative Hom-Malcev algebras satisfy Sagle's law. -/
theorem satisfiesSagleHom_iff_of_charZero {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] (A : _root_.HomBracketAlgebra K M) [A.IsHomMalcev] (hmul : A.IsMultiplicative) :
    SatisfiesSagleHom A ↔ True := let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  iff_true_intro (satisfiesSagleHom_of_invertible_two hmul)
end HomMalcev
namespace HomAlgebra
/-- Over a characteristic-zero field `K`, a multiplicative alternating `HomAlgebra` extends to a
Hom-Malcev `_root_.HomBracketAlgebra` if and only if it satisfies `SatisfiesSagleHom`. -/
theorem nonEmptyHomMalcev_iff_satisfiesSagleHom {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (H : HomAlgebra K M) (hmul : H.IsMultiplicative)
    (hself : ∀ x : M, H.mul x x = 0) :
    Nonempty { A : _root_.HomBracketAlgebra K M // A.IsHomMalcev ∧ HomMalcev.toHomAlgebra A = H } ↔
      H.SatisfiesSagleHom :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  ⟨fun ⟨⟨A, hMal, hA⟩⟩ ↦ by
      have := hMal
      have hAmul : A.IsMultiplicative := (_root_.HomBracketAlgebra.isMultiplicative_iff A).mpr
        fun x y ↦ by
          have hm := isMultiplicative_iff.mp hmul x y
          rw [← hA] at hm
          exact hm
      exact hA ▸ HomMalcev.satisfiesSagleHom_of_invertible_two hAmul,
    fun hsagle ↦ ⟨⟨H.homMalcevOfSagleHom hself,
      H.homMalcevOfSagleHom_isHomMalcev hmul hself hsagle, HomAlgebra.ext rfl rfl⟩⟩⟩
end HomAlgebra

/-! ### 2. Hom-alternative algebras and Hom-Malcev admissibility -/
namespace HomAlternative
namespace HomAlternativeAlgebra
section Admissibility
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
private def homAltSaglePiece (A : HomAlternativeAlgebra R M) (x y z t : M) : M :=
  let as := A.homAssociator; let m := A.mul; let α := A.twist
  (2 : ℤ) • m (α (α x)) (as y z t + as y t z) - m (as x y z + as y x z) (α (α t)) +
    (2 : ℤ) • m (as x y z + as x z y) (α (α t)) -
    (2 : ℤ) • (as (m x y) (α z) (α t) + as (m x y) (α t) (α z)) -
    (as (α x) (m y z) (α t) + as (m y z) (α x) (α t)) +
    (2 : ℤ) • (as (α x) (m y z) (α t) + as (α x) (α t) (m y z)) -
    (2 : ℤ) • (as (α x) (α y) (m z t) + as (α y) (α x) (m z t)) +
    m (α (α x)) (as y t z + as t y z) + m (as x y t + as y x t) (α (α z)) +
    (2 : ℤ) • m (as x y t + as x t y) (α (α z)) +
    (3 : ℤ) • (as (α x) (m y t) (α z) + as (m y t) (α x) (α z)) -
    (3 : ℤ) • (as (α x) (α y) (m t z) + as (α y) (α x) (m t z)) -
    m (as x z y + as z x y) (α (α t)) + (as (m x z) (α y) (α t) + as (α y) (m x z) (α t)) -
    (2 : ℤ) • (as (m x z) (α y) (α t) + as (m x z) (α t) (α y)) -
    (as (α x) (m z y) (α t) + as (m z y) (α x) (α t)) +
    (2 : ℤ) • (as (α x) (m z y) (α t) + as (α x) (α t) (m z y))
private lemma homAltSaglePiece_eq_zero (A : HomAlternativeAlgebra R M) (x y z t : M) :
    homAltSaglePiece A x y z t = 0 := by dsimp only [homAltSaglePiece]; simp only [
  A.homAssociator_add_swap_left, A.homAssociator_add_swap_right, map_zero, LinearMap.zero_apply,
  smul_zero, add_zero, sub_zero]
private lemma commutator_sagleHom_sub_eq_homAltSaglePiece_sum (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) (x y z t : M) :
    A.commutator (A.twist (A.commutator x z)) (A.twist (A.commutator y t)) -
        (A.commutator (A.commutator (A.commutator x y) (A.twist z)) (A.twist (A.twist t)) +
          A.commutator (A.commutator (A.commutator y z) (A.twist t)) (A.twist (A.twist x)) +
          A.commutator (A.commutator (A.commutator z t) (A.twist x)) (A.twist (A.twist y)) +
          A.commutator (A.commutator (A.commutator t x) (A.twist y)) (A.twist (A.twist z))) =
      homAltSaglePiece A x y z t + homAltSaglePiece A y z t x +
        homAltSaglePiece A z t x y + homAltSaglePiece A t x y z := by
  have hm := isMultiplicative_iff.mp hmul; dsimp only [homAltSaglePiece]
  simp only [HomAlgebra.homAssociator_apply, HomAlgebra.commutator_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, hm, zsmul_add, zsmul_sub]; abel
/-- Commutator of any multiplicative `HomAlternativeAlgebra` satisfies `SatisfiesSagleHom`. -/
theorem satisfiesSagleHom_commutator (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) : A.commutatorHomAlgebra.SatisfiesSagleHom := by
  rw [HomAlgebra.satisfiesSagleHom_iff]; intro x y z t
  simp only [HomAlgebra.commutatorHomAlgebra_mul, HomAlgebra.commutatorHomAlgebra_twist]
  refine sub_eq_zero.mp ?_; rw [commutator_sagleHom_sub_eq_homAltSaglePiece_sum A hmul x y z t,
    homAltSaglePiece_eq_zero, homAltSaglePiece_eq_zero, homAltSaglePiece_eq_zero,
    homAltSaglePiece_eq_zero, add_zero, add_zero, add_zero]
/-- Every multiplicative `HomAlternativeAlgebra` is Hom-Malcev admissible (characteristic-free). -/
theorem isHomMalcevAdmissible (A : HomAlternativeAlgebra R M) (hmul : A.IsMultiplicative) :
    A.IsHomMalcevAdmissible :=
  HomAlgebra.isHomMalcevAdmissible_of_satisfiesSagleHom hmul (A.satisfiesSagleHom_commutator hmul)
/-- Associated commutator `_root_.HomBracketAlgebra` `(M, commutator, twist)` of `A`. -/
def toHomBracketAlgebra (A : HomAlternativeAlgebra R M) : _root_.HomBracketAlgebra R M :=
  A.toHomAlgebra.commutatorHomBracket
@[grind =] theorem toHomBracketAlgebra_toHomModule (A : HomAlternativeAlgebra R M) :
    A.toHomBracketAlgebra.toHomModule = A.toHomModule := by rfl
@[simp, grind =] theorem toHomBracketAlgebra_bracket (A : HomAlternativeAlgebra R M) :
    A.toHomBracketAlgebra.bracket = A.commutator := by rfl
@[simp, grind =] theorem toHomBracketAlgebra_twist (A : HomAlternativeAlgebra R M) :
    A.toHomBracketAlgebra.twist = A.twist := by rfl
/-- `A.toHomBracketAlgebra` is Hom-Malcev when `A` is multiplicative. -/
theorem toHomBracketAlgebra_isHomMalcev (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) : A.toHomBracketAlgebra.IsHomMalcev :=
  HomAlgebra.commutatorHomBracket_isHomMalcev_of_admissible (A.isHomMalcevAdmissible hmul)
/-- `A.toHomBracketAlgebra` is multiplicative when `A` is multiplicative. -/
theorem toHomBracketAlgebra_isMultiplicative (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) : A.toHomBracketAlgebra.IsMultiplicative :=
  HomAlgebra.IsMultiplicative.commutatorHomBracket hmul
end Admissibility
/-- Over a characteristic-zero field `K`, multiplicative Hom-alternative algebras are admissible. -/
theorem isHomMalcevAdmissible_of_charZero {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] (A : HomAlternativeAlgebra K M) (hmul : A.IsMultiplicative) :
    A.IsHomMalcevAdmissible ∧ HomMalcev.SatisfiesSagleHom A.toHomBracketAlgebra :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : A.toHomBracketAlgebra.IsHomMalcev := A.toHomBracketAlgebra_isHomMalcev hmul
  ⟨A.isHomMalcevAdmissible hmul,
    HomMalcev.satisfiesSagleHom_of_invertible_two (A.toHomBracketAlgebra_isMultiplicative hmul)⟩
end HomAlternativeAlgebra
private lemma fin19_ext {R : Type*} {u v : Fin 19 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4)
    (h5 : u 5 = v 5) (h6 : u 6 = v 6) (h7 : u 7 = v 7) (h8 : u 8 = v 8) (h9 : u 9 = v 9)
    (h10 : u 10 = v 10) (h11 : u 11 = v 11) (h12 : u 12 = v 12) (h13 : u 13 = v 13)
    (h14 : u 14 = v 14) (h15 : u 15 = v 15) (h16 : u 16 = v 16) (h17 : u 17 = v 17)
    (h18 : u 18 = v 18) : u = v := by ext i; fin_cases i; exacts [
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private abbrev v19 {R : Type*} (a b c d e f g h i j k l m n o p q r s : R) : Fin 19 → R :=
  ![a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s]
section Vec19Simp
variable {R : Type*} (a b c d e f g h i j k l m n o p q r s : R)
@[simp] private lemma vec19_2 : v19 a b c d e f g h i j k l m n o p q r s 2 = c := rfl
@[simp] private lemma vec19_3 : v19 a b c d e f g h i j k l m n o p q r s 3 = d := rfl
@[simp] private lemma vec19_4 : v19 a b c d e f g h i j k l m n o p q r s 4 = e := rfl
@[simp] private lemma vec19_5 : v19 a b c d e f g h i j k l m n o p q r s 5 = f := rfl
@[simp] private lemma vec19_6 : v19 a b c d e f g h i j k l m n o p q r s 6 = g := rfl
@[simp] private lemma vec19_7 : v19 a b c d e f g h i j k l m n o p q r s 7 = h := rfl
@[simp] private lemma vec19_8 : v19 a b c d e f g h i j k l m n o p q r s 8 = i := rfl
@[simp] private lemma vec19_9 : v19 a b c d e f g h i j k l m n o p q r s 9 = j := rfl
@[simp] private lemma vec19_10 : v19 a b c d e f g h i j k l m n o p q r s 10 = k := rfl
@[simp] private lemma vec19_11 : v19 a b c d e f g h i j k l m n o p q r s 11 = l := rfl
@[simp] private lemma vec19_12 : v19 a b c d e f g h i j k l m n o p q r s 12 = m := rfl
@[simp] private lemma vec19_13 : v19 a b c d e f g h i j k l m n o p q r s 13 = n := rfl
@[simp] private lemma vec19_14 : v19 a b c d e f g h i j k l m n o p q r s 14 = o := rfl
@[simp] private lemma vec19_15 : v19 a b c d e f g h i j k l m n o p q r s 15 = p := rfl
@[simp] private lemma vec19_16 : v19 a b c d e f g h i j k l m n o p q r s 16 = q := rfl
@[simp] private lemma vec19_17 : v19 a b c d e f g h i j k l m n o p q r s 17 = r := rfl
@[simp] private lemma vec19_18 : v19 a b c d e f g h i j k l m n o p q r s 18 = s := rfl
end Vec19Simp
/-- Bilinear multiplication on `Fin 19 → R` for `nonMultHomAltCounterexample`. -/
def nonMultAltMul (R : Type*) [CommRing R] : (Fin 19 → R) →ₗ[R] (Fin 19 → R) →ₗ[R] (Fin 19 → R) :=
  LinearMap.mk₂ R (fun u v ↦ ![0, 0, u 0 * v 1, 0, 0, u 4 * v 0, 0, u 0 * v 4, 0, u 4 * v 1,
      u 1 * v 4, u 4 * v 2 + u 5 * v 1, u 4 * v 3, u 6 * v 1, u 4 * v 4, u 4 * v 7 + u 5 * v 4,
      u 4 * v 8, u 6 * v 4, u 1 * v 15 + u 1 * v 16 + u 1 * v 17 - u 4 * v 11 - u 4 * v 12 -
        u 4 * v 13 + u 6 * v 9 - u 6 * v 10 - u 9 * v 6 + u 10 * v 6 + u 10 * v 8 - u 14 * v 3])
    (fun _ _ _ ↦ by apply fin19_ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by apply fin19_ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by apply fin19_ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by apply fin19_ext <;> dsimp <;> ring)
/-- Linear twisting map on `Fin 19 → R` for `nonMultHomAltCounterexample`. -/
def nonMultAltTwist (R : Type*) [CommRing R] : Module.End R (Fin 19 → R) :=
  ⟨⟨fun u ↦ ![u 0, u 1, 0, u 2 + u 3, u 4, 0, u 5 + u 6, 0, u 7 + u 8, u 9, u 10, 0, 0, 0, u 14,
      0, 0, 0, 0], fun _ _ ↦ by apply fin19_ext <;> dsimp <;> ring⟩,
    fun _ _ ↦ by apply fin19_ext <;> dsimp <;> ring⟩
/-- Left Hom-alternative law for `(nonMultAltMul R, nonMultAltTwist R)`. -/
theorem nonMultAlt_left {R : Type*} [CommRing R] (x y : Fin 19 → R) :
    let H : HomAlgebra R (Fin 19 → R) := { mul := nonMultAltMul R, twist := nonMultAltTwist R }
    H.homAssociator x x y = 0 := by
  apply fin19_ext <;> dsimp [HomAlgebra.homAssociator_apply, nonMultAltMul, nonMultAltTwist] <;>
    ring
/-- Right Hom-alternative law for `(nonMultAltMul R, nonMultAltTwist R)`. -/
theorem nonMultAlt_right {R : Type*} [CommRing R] (x y : Fin 19 → R) :
    let H : HomAlgebra R (Fin 19 → R) := { mul := nonMultAltMul R, twist := nonMultAltTwist R }
    H.homAssociator y x x = 0 := by
  apply fin19_ext <;> dsimp [HomAlgebra.homAssociator_apply, nonMultAltMul, nonMultAltTwist] <;>
    ring
/-- Explicit `19`-dimensional non-multiplicative `HomAlternativeAlgebra` on `Fin 19 → R` whose
commutator violates the Hom-Malcev identity when `6 ≠ 0` in `R`. -/
def nonMultHomAltCounterexample (R : Type*) [CommRing R] : HomAlternativeAlgebra R (Fin 19 → R) :=
  { mul := nonMultAltMul R
    twist := nonMultAltTwist R
    left_hom_alt := nonMultAlt_left
    right_hom_alt := nonMultAlt_right }
/-- Over a characteristic-zero field `K`, `nonMultHomAltCounterexample K` is not multiplicative. -/
theorem nonMultHomAltCounterexample_not_isMultiplicative (K : Type*) [Field K] [CharZero K] :
    ¬ (nonMultHomAltCounterexample K).IsMultiplicative := by
  rw [HomAlternativeAlgebra.isMultiplicative_iff]; intro h
  have h3 := congrFun (h (Pi.single 0 1) (Pi.single 1 1)) 3
  dsimp [nonMultHomAltCounterexample, nonMultAltMul, nonMultAltTwist] at h3
  simp only [Pi.single_apply, Fin.isValue, ↓reduceIte] at h3; norm_num at h3
/-- Over a characteristic-zero field `K`, `nonMultHomAltCounterexample K` is not Hom-Malcev
admissible (at `(e₄, e₁, e₀)` on coordinate `18`, the LHS is `-6` while the RHS is `0`). -/
theorem nonMultHomAltCounterexample_not_isHomMalcevAdmissible (K : Type*) [Field K] [CharZero K] :
    ¬ (nonMultHomAltCounterexample K).IsHomMalcevAdmissible := by
  rw [HomAlgebra.isHomMalcevAdmissible_iff]; intro h
  have h18 := congrFun (h (Pi.single 4 1) (Pi.single 1 1) (Pi.single 0 1)) 18
  simp only [HomAlgebra.homJacobian_apply, HomAlgebra.commutator_apply, Pi.add_apply,
    Pi.sub_apply] at h18
  dsimp [nonMultHomAltCounterexample, nonMultAltMul, nonMultAltTwist] at h18
  simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h18; norm_num at h18
end HomAlternative

/-! ### 3. Semidirect products, adjoint, and twisted representations (`HomMalcev`) -/
namespace HomMalcev
/-- Three-dimensional cross-product `_root_.HomBracketAlgebra` on `Fin 3 → R` with
`twist := 2 • id`. -/
def so3ScaledHomMalcev (R : Type*) [CommRing R] : _root_.HomBracketAlgebra R (Fin 3 → R) where
  bracket := LinearMap.mk₂ R
    (fun u v ↦ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
  twist := (2 : R) • LinearMap.id
  bracket_self _ := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem so3ScaledHomMalcev_bracket_apply {R : Type*} [CommRing R]
    (u v : Fin 3 → R) : (so3ScaledHomMalcev R).bracket u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by rfl
@[simp, grind =] theorem so3ScaledHomMalcev_twist_apply {R : Type*} [CommRing R] (u : Fin 3 → R) :
    (so3ScaledHomMalcev R).twist u = (2 : R) • u := by rfl
/-- `so3ScaledHomMalcev R` satisfies `_root_.HomBracketAlgebra.IsHomMalcev`. -/
theorem so3ScaledHomMalcev_isHomMalcev (R : Type*) [CommRing R] :
    (so3ScaledHomMalcev R).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro x y z
  ext i; fin_cases i <;> simp [HomAlgebra.homJacobian_apply] <;> ring
/-- Over a characteristic-zero field `K`, `so3ScaledHomMalcev K` is regular. -/
theorem so3ScaledHomMalcev_isRegular (K : Type*) [Field K] [CharZero K] :
    IsRegular (so3ScaledHomMalcev K) :=
  isRegular_iff.mpr <| Function.bijective_iff_has_inverse.mpr
    ⟨fun u ↦ (2 : K)⁻¹ • u, fun u ↦ funext fun i ↦ inv_mul_cancel_left₀ two_ne_zero (u i),
      fun u ↦ funext fun i ↦ mul_inv_cancel_left₀ two_ne_zero (u i)⟩
/-- Over a characteristic-zero field `K`, `so3ScaledHomMalcev K` is not multiplicative. -/
theorem so3ScaledHomMalcev_not_isMultiplicative (K : Type*) [Field K] [CharZero K] :
    ¬ (so3ScaledHomMalcev K).IsMultiplicative := by
  rw [_root_.HomBracketAlgebra.isMultiplicative_iff]; intro h
  have h2 := congrFun (h ![1, 0, 0] ![0, 1, 0]) 2
  simp only [so3ScaledHomMalcev_bracket_apply, so3ScaledHomMalcev_twist_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h2; norm_num at h2
/-- Over a characteristic-zero field `K`, `so3ScaledHomMalcev K` violates `SatisfiesSagleHom`. -/
theorem so3ScaledHomMalcev_not_satisfiesSagleHom (K : Type*) [Field K] [CharZero K] :
    ¬ SatisfiesSagleHom (so3ScaledHomMalcev K) := by
  rw [satisfiesSagleHom_iff]; intro h
  have h1 := congrFun (h ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![0, 0, 1]) 1
  simp only [so3ScaledHomMalcev_bracket_apply, so3ScaledHomMalcev_twist_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1; norm_num at h1
section SemidirectProduct
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
/-- Underlying `HomAlgebra` `(M × V, semidirectBracket A ϱ, semidirectHom A β)`. -/
def semidirectHomAlgebra (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) : HomAlgebra R (M × V) where
  mul := semidirectBracket A ϱ
  twist := semidirectHom A β
@[simp, grind =] theorem semidirectHomAlgebra_mul (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomAlgebra A ϱ β).mul = semidirectBracket A ϱ := by rfl
@[simp, grind =] theorem semidirectHomAlgebra_twist (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomAlgebra A ϱ β).twist = semidirectHom A β := by rfl
/-- Diagonal vanishing `[(p, q), (p, q)]_ϱ = 0` of `semidirectBracket`. -/
@[grind =] theorem semidirectBracket_self (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (p : M × V) : semidirectBracket A ϱ p p = 0 :=
  Prod.ext (A.bracket_self p.1) (sub_self _)
/-- Multiplicativity of `semidirectHomAlgebra A ϱ β` from `A.IsMultiplicative` and intertwining. -/
theorem semidirectHomAlgebra_isMultiplicative {A : _root_.HomBracketAlgebra R M}
    (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hinter : ∀ x : M, ϱ (A.twist x) ∘ₗ β = β ∘ₗ ϱ x) :
    (semidirectHomAlgebra A ϱ β).IsMultiplicative := by
  rw [HomAlgebra.isMultiplicative_iff]; intro p q
  have hp : ϱ (A.twist p.1) (β q.2) = β (ϱ p.1 q.2) := LinearMap.congr_fun (hinter p.1) q.2
  have hq : ϱ (A.twist q.1) (β p.2) = β (ϱ q.1 p.2) := LinearMap.congr_fun (hinter q.1) p.2
  refine Prod.ext ((_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hmul p.1 q.1) ?_
  simp only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectHom_snd,
    semidirectBracket_snd, semidirectHom_fst, map_sub, hp, hq]
private lemma semidirectSaglePiece {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (hrep : IsRepresentation A ϱ β) (x y z : M) (d : V) :
    ϱ (A.bracket (A.bracket x y) (A.twist z)) (β (β d)) =
      ϱ (A.twist (A.bracket x z)) (β (ϱ y d)) + ϱ (A.twist (A.twist x)) (ϱ (A.bracket y z) (β d)) -
        ϱ (A.twist (A.twist y)) (ϱ (A.twist x) (ϱ z d)) +
        ϱ (A.twist (A.twist z)) (ϱ (A.twist y) (ϱ x d)) := by
  have hb := hrep.bracket_apply y x z d; rw [A.bracket_skew y x, A.bracket_skew z y] at hb
  simp only [map_neg, LinearMap.neg_apply] at hb
  rw [← neg_neg (ϱ (A.bracket (A.bracket x y) (A.twist z)) (β (β d))), hb,
    hrep.twist_apply y d]; abel
/-- `semidirectHomAlgebra A ϱ β` satisfies `SatisfiesSagleHom` from `SatisfiesSagleHom A`. -/
theorem semidirectHomAlgebra_satisfiesSagleHom {A : _root_.HomBracketAlgebra R M}
    (hsagle : SatisfiesSagleHom A) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hrep : IsRepresentation A ϱ β) : (semidirectHomAlgebra A ϱ β).SatisfiesSagleHom := by
  rw [HomAlgebra.satisfiesSagleHom_iff]; intro p₁ p₂ p₃ p₄
  refine Prod.ext ((satisfiesSagleHom_iff.mp hsagle) p₁.1 p₂.1 p₃.1 p₄.1) ?_
  simp only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectBracket_snd,
    semidirectBracket_fst, semidirectHom_fst, semidirectHom_snd, Prod.snd_add, map_sub]
  rw [semidirectSaglePiece hrep p₁.1 p₂.1 p₃.1 p₄.2, semidirectSaglePiece hrep p₂.1 p₃.1 p₄.1 p₁.2,
    semidirectSaglePiece hrep p₃.1 p₄.1 p₁.1 p₂.2, semidirectSaglePiece hrep p₄.1 p₁.1 p₂.1 p₃.2,
    A.bracket_skew p₃.1 p₁.1, A.bracket_skew p₄.1 p₂.1]
  simp only [map_neg, LinearMap.neg_apply]; abel
/-- Semidirect-product `_root_.HomBracketAlgebra` `(M × V, semidirectBracket A ϱ,
semidirectHom A β)`. -/
def semidirectHomBracket (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) : _root_.HomBracketAlgebra R (M × V) where
  bracket := semidirectBracket A ϱ
  twist := semidirectHom A β
  bracket_self := semidirectBracket_self A ϱ
@[simp, grind =] theorem semidirectHomBracket_bracket (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomBracket A ϱ β).bracket = semidirectBracket A ϱ := by rfl
@[simp, grind =] theorem semidirectHomBracket_twist (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomBracket A ϱ β).twist = semidirectHom A β := by rfl
/-- Characteristic-free `IsHomMalcev` for `semidirectHomBracket A ϱ β` from `SatisfiesSagleHom`. -/
theorem semidirectHomBracket_isHomMalcev_of_sagleHom {A : _root_.HomBracketAlgebra R M}
    (hsagle : SatisfiesSagleHom A) (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (hrep : IsRepresentation A ϱ β) :
    (semidirectHomBracket A ϱ β).IsHomMalcev :=
  (semidirectHomAlgebra A ϱ β).homMalcevOfSagleHom_isHomMalcev
    (semidirectHomAlgebra_isMultiplicative hmul hrep.1) (semidirectBracket_self A ϱ)
    (semidirectHomAlgebra_satisfiesSagleHom hsagle hrep)
/-- Over additive-torsion-free `M`, `semidirectHomBracket A ϱ β` is Hom-Malcev. -/
theorem semidirectHomBracket_isHomMalcev [IsAddTorsionFree M] {A : _root_.HomBracketAlgebra R M}
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hrep : IsRepresentation A ϱ β) : (semidirectHomBracket A ϱ β).IsHomMalcev :=
  semidirectHomBracket_isHomMalcev_of_sagleHom
    (satisfiesSagleHom_of_isMultiplicative hmul) hmul hrep
/-- `semidirectHomBracket A ϱ β` is multiplicative when `A` is multiplicative and `hrep`. -/
theorem semidirectHomBracket_isMultiplicative {A : _root_.HomBracketAlgebra R M}
    (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hrep : IsRepresentation A ϱ β) : (semidirectHomBracket A ϱ β).IsMultiplicative :=
  ⟨HomAlgebra.isMultiplicative_iff.mp (semidirectHomAlgebra_isMultiplicative hmul hrep.1)⟩
private lemma isRepresentation_of_semidirect_sagleHom {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {H : _root_.HomBracketAlgebra R (M × V)}
    (hbr : H.bracket = semidirectBracket A ϱ) (htw : H.twist = semidirectHom A β)
    (hHmul : H.IsMultiplicative)
    (hsagle : ∀ x y z : M, ∀ a : V, (sagleHomDefect H (y, 0) (x, 0) (z, 0) (0, a)).2 = 0) :
    IsRepresentation A ϱ β := by
  have hinter : ∀ x : M, ϱ (A.twist x) ∘ₗ β = β ∘ₗ ϱ x := fun x ↦ LinearMap.ext fun a ↦ by
    have hm := congrArg Prod.snd
      ((_root_.HomBracketAlgebra.isMultiplicative_iff H).mp hHmul (x, 0) (0, a))
    simpa only [hbr, htw, semidirectHom_snd, semidirectBracket_snd, semidirectHom_fst, map_zero,
      LinearMap.zero_apply, sub_zero, LinearMap.comp_apply] using hm.symm
  refine isRepresentation_iff.mpr ⟨hinter, fun x y z ↦ LinearMap.ext fun a ↦ ?_⟩
  have hs := sub_eq_zero.mp
    (by simpa only [sagleHomDefect_apply, Prod.snd_sub] using hsagle x y z a)
  have hxa : β (ϱ x a) = ϱ (A.twist x) (β a) := (LinearMap.congr_fun (hinter x) a).symm
  simp only [hbr, htw, Prod.snd_add, semidirectBracket_snd, semidirectBracket_fst,
    semidirectHom_fst, semidirectHom_snd, map_zero, LinearMap.zero_apply, sub_zero, zero_sub,
    map_neg, neg_neg, hxa] at hs; rw [A.bracket_skew y x, A.bracket_skew x z] at hs
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hs
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, hs]; abel
/-- Over additive-torsion-free `M` and `V`, `IsRepresentation A ϱ β` holds iff `(M × V,
semidirectBracket A ϱ, semidirectHom A β)` is a multiplicative Hom-Malcev algebra. -/
theorem isRepresentation_iff_exists_semidirectHomBracket [IsAddTorsionFree M] [IsAddTorsionFree V]
    (A : _root_.HomBracketAlgebra R M) [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsRepresentation A ϱ β ↔ ∃ H : _root_.HomBracketAlgebra R (M × V),
      H.IsHomMalcev ∧ H.bracket = semidirectBracket A ϱ ∧ H.twist = semidirectHom A β ∧
        H.IsMultiplicative := by
  refine ⟨fun hrep ↦ ⟨semidirectHomBracket A ϱ β,
      semidirectHomBracket_isHomMalcev hmul hrep, rfl, rfl,
      semidirectHomBracket_isMultiplicative hmul hrep⟩, fun ⟨H, hMal, hbr, htw, hHmul⟩ ↦ ?_⟩
  have := hMal
  refine isRepresentation_of_semidirect_sagleHom hbr htw hHmul fun x y z a ↦ ?_
  have h2 := congrArg Prod.snd
    (two_nsmul_sagleHomDefect_eq_zero hHmul (y, 0) (x, 0) (z, 0) (0, a))
  rw [Prod.smul_snd, Prod.snd_zero] at h2
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
    (h2.trans (smul_zero (2 : ℕ)).symm)
/-- Verbatim printed semidirect-product formula `((x, a), (y, b)) ↦ ([x, y], ϱ(x) a - ϱ(y) b)`. -/
def semidirectPrintedFormula (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (p q : M × V) : M × V := (A.bracket p.1 q.1, ϱ p.1 p.2 - ϱ q.1 q.2)
/-- Definitional unfolding of `HomMalcev.semidirectPrintedFormula`. -/
theorem semidirectPrintedFormula_def (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) :
    semidirectPrintedFormula A ϱ = fun p q ↦ (A.bracket p.1 q.1, ϱ p.1 p.2 - ϱ q.1 q.2) := by rfl
@[simp, grind =] theorem semidirectPrintedFormula_apply (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (p q : M × V) :
    semidirectPrintedFormula A ϱ p q = (A.bracket p.1 q.1, ϱ p.1 p.2 - ϱ q.1 q.2) := by rfl
/-- Whenever `ϱ ≠ 0`, `semidirectPrintedFormula A ϱ` fails additivity in its first argument. -/
theorem semidirectPrintedFormula_not_additive (A : _root_.HomBracketAlgebra R M)
    {ϱ : M →ₗ[R] Module.End R V} (hϱ : ϱ ≠ 0) :
    ¬ ∀ p₁ p₂ q : M × V, semidirectPrintedFormula A ϱ (p₁ + p₂) q =
        semidirectPrintedFormula A ϱ p₁ q + semidirectPrintedFormula A ϱ p₂ q := by
  intro hadd; refine hϱ (LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ ?_)
  simpa only [semidirectPrintedFormula_apply, Prod.mk_add_mk, add_zero, zero_add, map_zero,
    LinearMap.zero_apply, sub_zero] using congrArg Prod.snd (hadd (x, 0) (0, a) (0, 0))
end SemidirectProduct
/-- Over a characteristic-zero field `K`, `IsRepresentation A ϱ β` holds iff `(M × V,
semidirectBracket A ϱ, semidirectHom A β)` is a multiplicative Hom-Malcev algebra. -/
theorem isRepresentation_iff_exists_semidirectHomBracket_of_charZero {K M V : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
    (A : _root_.HomBracketAlgebra K M) [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    (ϱ : M →ₗ[K] Module.End K V) (β : Module.End K V) :
    IsRepresentation A ϱ β ↔ ∃ H : _root_.HomBracketAlgebra K (M × V),
      H.IsHomMalcev ∧ H.bracket = semidirectBracket A ϱ ∧ H.twist = semidirectHom A β ∧
        H.IsMultiplicative := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨fun hrep ↦ ⟨semidirectHomBracket A ϱ β,
      semidirectHomBracket_isHomMalcev_of_sagleHom (satisfiesSagleHom_of_invertible_two hmul)
        hmul hrep, rfl, rfl, semidirectHomBracket_isMultiplicative hmul hrep⟩,
    fun ⟨H, hMal, hbr, htw, hHmul⟩ ↦ ?_⟩
  have := hMal
  exact isRepresentation_of_semidirect_sagleHom hbr htw hHmul fun x y z a ↦
    congrArg Prod.snd ((satisfiesSagleHom_iff_sagleHomDefect_eq_zero.mp
      (satisfiesSagleHom_of_invertible_two hHmul)) (y, 0) (x, 0) (z, 0) (0, a))
/-- Abelian `_root_.HomBracketAlgebra` `(M, 0, id)` reusing `_root_.HomBracketAlgebra.zero`. -/
def abelianHomMalcev (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    _root_.HomBracketAlgebra R M := _root_.HomBracketAlgebra.zero R M
theorem abelianHomMalcev_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    abelianHomMalcev R M = _root_.HomBracketAlgebra.zero R M := by rfl
@[simp, grind =] theorem abelianHomMalcev_bracket (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : (abelianHomMalcev R M).bracket = 0 := by rfl
@[simp, grind =] theorem abelianHomMalcev_twist (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : (abelianHomMalcev R M).twist = LinearMap.id := by rfl
/-- Linear action `c ↦ (u ↦ ![c * u 1, 0])` of `R` on `Fin 2 → R`. -/
def nonMultSemidirectRep (R : Type*) [CommRing R] : R →ₗ[R] Module.End R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun c u ↦ ![c * u 1, 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
@[simp, grind =] theorem nonMultSemidirectRep_apply {R : Type*} [CommRing R] (c : R)
    (u : Fin 2 → R) : nonMultSemidirectRep R c u = ![c * u 1, 0] := by rfl
/-- Diagonal linear endomorphism `u ↦ ![u 0, 2 * u 1]` on `Fin 2 → R`. -/
def nonMultSemidirectEnd (R : Type*) [CommRing R] : Module.End R (Fin 2 → R) :=
  ⟨⟨fun u ↦ ![u 0, 2 * u 1], fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩,
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩
@[simp, grind =] theorem nonMultSemidirectEnd_apply {R : Type*} [CommRing R] (u : Fin 2 → R) :
    nonMultSemidirectEnd R u = ![u 0, 2 * u 1] := by rfl
/-- Non-multiplicative semidirect `_root_.HomBracketAlgebra` on `R × (Fin 2 → R)`. -/
def nonMultSemidirectHomMalcev (R : Type*) [CommRing R] :
    _root_.HomBracketAlgebra R (R × (Fin 2 → R)) :=
  semidirectHomBracket (abelianHomMalcev R R) (nonMultSemidirectRep R) (nonMultSemidirectEnd R)
/-- `nonMultSemidirectHomMalcev R` is a Hom-Malcev algebra. -/
theorem nonMultSemidirectHomMalcev_isHomMalcev (R : Type*) [CommRing R] :
    (nonMultSemidirectHomMalcev R).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro _ _ _
  exact Prod.ext (by simp [HomAlgebra.homJacobian_apply, nonMultSemidirectHomMalcev])
    (funext fun i ↦ by
      fin_cases i <;> simp [HomAlgebra.homJacobian_apply, nonMultSemidirectHomMalcev])
/-- Over a characteristic-zero field `K`, `nonMultSemidirectHomMalcev K` is Hom-Malcev even though
`(Fin 2 → K, nonMultSemidirectRep K, nonMultSemidirectEnd K)` is not a representation. -/
theorem not_isRepresentation_nonMultSemidirect (K : Type*) [Field K] [CharZero K] :
    ¬ IsRepresentation (abelianHomMalcev K K) (nonMultSemidirectRep K)
        (nonMultSemidirectEnd K) := by
  intro hrep; have h0 := congrFun (hrep.twist_apply 1 ![0, 1]) 0
  simp only [abelianHomMalcev_twist, LinearMap.id_coe, id_eq, nonMultSemidirectEnd_apply,
    nonMultSemidirectRep_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0; norm_num at h0

/-! ### 4. Adjoint representation and `α²`-twisted representations -/
section AdjointAndAlphaTwist
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
/-- Characteristic-free adjoint `(M, adjoint A, A.twist)` from `SatisfiesSagleHom`. -/
theorem adjoint_isRepresentation_of_satisfiesSagleHom (A : _root_.HomBracketAlgebra R M)
    (hmul : A.IsMultiplicative) (hsagle : SatisfiesSagleHom A) :
    IsRepresentation A (adjoint A) A.twist := by
  have hm := (_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hmul
  refine isRepresentation_iff.mpr ⟨fun x ↦ LinearMap.ext fun y ↦ (hm x y).symm,
    fun x y z ↦ LinearMap.ext fun t ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, adjoint_apply]
  have hs := (satisfiesSagleHom_iff.mp hsagle) y x z t
  rw [hm x t, A.bracket_skew y x,
    A.bracket_skew (A.bracket (A.bracket x z) (A.twist t)) (A.twist (A.twist y)),
    A.bracket_skew x z,
    A.bracket_skew (A.bracket (A.bracket z t) (A.twist y)) (A.twist (A.twist x)),
    A.bracket_skew (A.bracket z t) (A.twist y),
    A.bracket_skew (A.bracket (A.bracket t y) (A.twist x)) (A.twist (A.twist z)),
    A.bracket_skew (A.bracket t y) (A.twist x), A.bracket_skew t y] at hs
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hs; rw [hs]; abel
/-- Over additive-torsion-free `M`, `adjoint A` is a representation of multiplicative `A`. -/
theorem adjoint_isRepresentation [IsAddTorsionFree M] (A : _root_.HomBracketAlgebra R M)
    [A.IsHomMalcev] (hmul : A.IsMultiplicative) : IsRepresentation A (adjoint A) A.twist :=
  adjoint_isRepresentation_of_satisfiesSagleHom A hmul (satisfiesSagleHom_of_isMultiplicative hmul)
/-- The `α²`-twisted map `ϱ^α(x) = ϱ(α² x)` associated to `ϱ : M →ₗ[R] Module.End R V`. -/
def alphaTwistedRep (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V) :
    M →ₗ[R] Module.End R V := ϱ.comp (A.twist.comp A.twist)
/-- Definitional unfolding of `HomMalcev.alphaTwistedRep`. -/
theorem alphaTwistedRep_def (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V) :
    alphaTwistedRep A ϱ = ϱ.comp (A.twist.comp A.twist) := by rfl
@[simp, grind =] theorem alphaTwistedRep_apply (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (x : M) :
    alphaTwistedRep A ϱ x = ϱ (A.twist (A.twist x)) := by rfl
/-- `(V, alphaTwistedRep A ϱ, β)` is a representation of multiplicative `A`. -/
theorem alphaTwistedRep_isRepresentation {A : _root_.HomBracketAlgebra R M}
    (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hrep : IsRepresentation A ϱ β) : IsRepresentation A (alphaTwistedRep A ϱ) β := by
  have hm := (_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hmul
  refine isRepresentation_iff.mpr ⟨fun x ↦ hrep.1 (A.twist (A.twist x)), fun x y z ↦ ?_⟩
  simp only [alphaTwistedRep_apply]
  have h1 : A.twist (A.twist (A.bracket (A.bracket x y) (A.twist z))) =
      A.bracket (A.bracket (A.twist (A.twist x)) (A.twist (A.twist y)))
        (A.twist (A.twist (A.twist z))) := by rw [hm, hm, hm, hm]
  have h2 : A.twist (A.twist (A.bracket z x)) =
      A.bracket (A.twist (A.twist z)) (A.twist (A.twist x)) := by rw [hm, hm]
  have h3 : A.twist (A.twist (A.twist (A.bracket y z))) =
      A.twist (A.bracket (A.twist (A.twist y)) (A.twist (A.twist z))) := by rw [hm, hm]
  rw [h1, h2, h3]; exact hrep.2 (A.twist (A.twist x)) (A.twist (A.twist y)) (A.twist (A.twist z))
end AdjointAndAlphaTwist
/-- Over a characteristic-zero field `K`, `adjoint A` is a representation of multiplicative `A`. -/
theorem adjoint_isRepresentation_of_charZero {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] (A : _root_.HomBracketAlgebra K M) [A.IsHomMalcev] (hmul : A.IsMultiplicative) :
    IsRepresentation A (adjoint A) A.twist :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  adjoint_isRepresentation_of_satisfiesSagleHom A hmul (satisfiesSagleHom_of_invertible_two hmul)
/-- Over a characteristic-zero field `K`, `adjoint` fails on `so3ScaledHomMalcev K`. -/
theorem so3ScaledHomMalcev_not_isRepresentation_adjoint (K : Type*) [Field K] [CharZero K] :
    ¬ IsRepresentation (so3ScaledHomMalcev K) (adjoint (so3ScaledHomMalcev K))
        (so3ScaledHomMalcev K).twist := by
  intro hrep; have h2 := congrFun (hrep.twist_apply ![1, 0, 0] ![0, 1, 0]) 2
  simp only [adjoint_apply, so3ScaledHomMalcev_twist_apply, so3ScaledHomMalcev_bracket_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h2; norm_num at h2

/-! ### 5. Yau twisting of Malcev algebras and representations -/
section YauTwisting
variable {R M N V : Type*} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
  [MalcevRing N] [MalcevAlgebra R N] [AddCommGroup V] [Module R V]
/-- Functoriality of Yau twisting `_root_.HomBracketAlgebra.twistBy` for `f : MalcevHom R M N`
intertwining `α` and `α'`. -/
def twistByMalcevHom (α : MalcevHom R M M) (α' : MalcevHom R N N) (f : MalcevHom R M N)
    (h : f.toLinearMap ∘ₗ α.toLinearMap = α'.toLinearMap ∘ₗ f.toLinearMap) :
    _root_.HomBracketHom ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M))
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra R N).twistBy (α' : N →ₗ[R] N)) where
  toLinearMap := f.toLinearMap
  map_twist' x := LinearMap.congr_fun h x
  map_bracket' x y := by
    have hxy := LinearMap.congr_fun h ⁅x, y⁆
    simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap,
      _root_.HomBracketAlgebra.twistBy_bracket,
      _root_.HomBracketAlgebra.ofMalcevAlgebra_bracket] at hxy ⊢
    rw [hxy, f.map_lie]
@[simp, grind =] theorem twistByMalcevHom_apply (α : MalcevHom R M M) (α' : MalcevHom R N N)
    (f : MalcevHom R M N) (h : f.toLinearMap ∘ₗ α.toLinearMap = α'.toLinearMap ∘ₗ f.toLinearMap)
    (x : M) : twistByMalcevHom α α' f h x = f x := by rfl
@[simp] theorem twistByMalcevHom_toLinearMap (α : MalcevHom R M M) (α' : MalcevHom R N N)
    (f : MalcevHom R M N) (h : f.toLinearMap ∘ₗ α.toLinearMap = α'.toLinearMap ∘ₗ f.toLinearMap) :
    (twistByMalcevHom α α' f h).toLinearMap = f.toLinearMap := by rfl
/-- Yau-twisted representation map `x ↦ ϱ (α x) ∘ₗ β` associated to `(α, ϱ, β)`. -/
def twistRep (α : MalcevHom R M M) (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    M →ₗ[R] Module.End R V := ((LinearMap.llcomp R V V V).flip β).comp (ϱ.comp α.toLinearMap)
/-- Definitional unfolding of `HomMalcev.twistRep`. -/
theorem twistRep_def (α : MalcevHom R M M) (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    twistRep α ϱ β = ((LinearMap.llcomp R V V V).flip β).comp (ϱ.comp α.toLinearMap) := by rfl
@[simp, grind =] theorem twistRep_apply (α : MalcevHom R M M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (x : M) (a : V) : twistRep α ϱ β x a = ϱ (α x) (β a) := by rfl
/-- Twisting `(V, ϱ, id)` along intertwining `(α, β)` yields a representation of
`(_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M)`. -/
theorem twistRep_isRepresentation (α : MalcevHom R M M) {ϱ : M →ₗ[R] Module.End R V}
    (hrep : IsRepresentation (_root_.HomBracketAlgebra.ofMalcevAlgebra R M) ϱ LinearMap.id)
    (β : Module.End R V) (hβ : ∀ x : M, β ∘ₗ ϱ x = ϱ (α x) ∘ₗ β) :
    IsRepresentation ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M))
      (twistRep α ϱ β) β := by
  have hinter (u : M) (v : V) : ϱ (α u) (β v) = β (ϱ u v) := (LinearMap.congr_fun (hβ u) v).symm
  have hβ2 (u : M) (v : V) : ϱ (α (α u)) (β (β v)) = β (β (ϱ u v)) := by
    rw [hinter (α u) (β v), hinter u v]
  have hβ3 (u : M) (v : V) : ϱ (α (α (α u))) (β (β (β v))) = β (β (β (ϱ u v))) := by
    rw [hinter (α (α u)) (β (β v)), hβ2 u v]
  refine isRepresentation_iff.mpr ⟨fun x ↦ LinearMap.ext fun a ↦ hinter (α x) (β a),
    fun x y z ↦ LinearMap.ext fun a ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    _root_.HomBracketAlgebra.twistBy_bracket, _root_.HomBracketAlgebra.twistBy_twist,
    _root_.HomBracketAlgebra.ofMalcevAlgebra_bracket,
    _root_.HomBracketAlgebra.ofMalcevAlgebra_twist, MalcevHom.coe_toLinearMap, twistRep_apply,
    ← MalcevHom.map_lie]
  rw [hβ3 ⁅⁅x, y⁆, z⁆ a, hinter z a, hβ2 y (ϱ z a), hβ3 x (ϱ y (ϱ z a)), hinter y a,
    hβ2 x (ϱ y a), hβ3 z (ϱ x (ϱ y a)), hβ2 ⁅z, x⁆ a, hβ3 y (ϱ ⁅z, x⁆ a), hβ2 x a,
    hβ3 ⁅y, z⁆ (ϱ x a)]; have hb := hrep.bracket_apply x y z a
  simp only [_root_.HomBracketAlgebra.ofMalcevAlgebra_bracket,
    _root_.HomBracketAlgebra.ofMalcevAlgebra_twist, LinearMap.id_coe, id_eq] at hb
  rw [hb]; simp only [map_sub, map_add]
end YauTwisting

/-! ### 6. Dual, double-dual, and coadjoint representations -/
section DualAndCoadjoint
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
private lemma symm_apply_twist_of_intertwine {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : V ≃ₗ[R] V}
    (h : ∀ u : M, ϱ (A.twist u) ∘ₗ β.toLinearMap = β.toLinearMap ∘ₗ ϱ u) (u : M) (b : V) :
    β.symm (ϱ (A.twist u) b) = ϱ u (β.symm b) := by
  have hb := LinearMap.congr_fun (h u) (β.symm b)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, β.apply_symm_apply] at hb
  rw [hb, β.symm_apply_apply]
/-- If `IsRepresentation A ϱ β.toLinearMap`, then `(Module.Dual R V, dualRep A ϱ β, dualInvEnd β)`
is a representation of `A` (over any commutative ring `R`, without `A.IsMultiplicative`). -/
theorem dualRep_isRepresentation {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V}
    {β : V ≃ₗ[R] V} (hrep : IsRepresentation A ϱ β.toLinearMap) :
    IsRepresentation A (dualRep A ϱ β) (dualInvEnd β).toLinearMap := by
  have hsymm := symm_apply_twist_of_intertwine hrep.1
  have hev (u : M) (ξ : Module.Dual R V) (a : V) :
      dualRep A ϱ β u ξ a = -ξ (β.symm (ϱ u (β.symm a))) := by rw [dualRep_eval, hsymm u a]
  refine isRepresentation_iff.mpr ⟨fun x ↦ LinearMap.ext fun ξ ↦ LinearMap.ext fun a ↦ ?_,
    fun x y z ↦ LinearMap.ext fun ξ ↦ LinearMap.ext fun a ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dualInvEnd_apply, hev]
    rw [hsymm x (β.symm a)]
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
      hev, dualInvEnd_apply, neg_neg]; set w : V := β.symm (β.symm (β.symm a)) with hw_def
    have h3step (u₁ u₂ u₃ : M) : β.symm (ϱ u₃ (β.symm (β.symm (ϱ (A.twist u₂)
          (β.symm (β.symm (ϱ (A.twist (A.twist u₁)) (β.symm a)))))))) =
        β.symm (β.symm (β.symm (ϱ (A.twist (A.twist u₃)) (ϱ (A.twist u₂) (ϱ u₁ w))))) := by
      rw [hsymm (A.twist u₁) (β.symm a), hsymm u₁ (β.symm (β.symm a)), ← hw_def,
        ← hsymm u₃ (β.symm (ϱ (A.twist u₂) (ϱ u₁ w))),
        ← hsymm (A.twist u₃) (ϱ (A.twist u₂) (ϱ u₁ w))]
    have ht3 : β.symm (β.symm (ϱ (A.bracket z x)
          (β.symm (β.symm (ϱ (A.twist (A.twist y)) (β.symm a)))))) =
        -β.symm (β.symm (β.symm (ϱ (A.twist (A.bracket x z)) (ϱ (A.twist y) (β w))))) := by
      rw [hsymm (A.twist y) (β.symm a), hsymm y (β.symm (β.symm a)), ← hw_def,
        (β.symm_apply_apply w).symm, ← hsymm y (β w),
        ← hsymm (A.bracket z x) (ϱ (A.twist y) (β w)), A.bracket_skew z x]
      simp only [map_neg, LinearMap.neg_apply, β.apply_symm_apply]
    have ht4 : β.symm (β.symm (ϱ (A.twist x)
          (β.symm (β.symm (ϱ (A.twist (A.bracket y z)) (β.symm a)))))) =
        -β.symm (β.symm (β.symm (ϱ (A.twist (A.twist x)) (ϱ (A.bracket z y) (β w))))) := by
      rw [hsymm (A.bracket y z) (β.symm a), show β.symm (β.symm a) = β w by simp [hw_def],
        ← hsymm (A.twist x) (ϱ (A.bracket y z) (β w)), A.bracket_skew y z]
      simp only [map_neg, LinearMap.neg_apply]
    rw [h3step x y z, h3step z x y, ht3, ht4, show β.symm a = β (β w) by simp [hw_def]]
    have hb := hrep.bracket_apply y x z w; simp only [LinearEquiv.coe_coe] at hb
    rw [A.bracket_skew x y]; simp only [map_neg, LinearMap.neg_apply]
    rw [hb]; simp only [map_sub, map_add]; abel
/-- Canonical double-dual evaluation compatibility `(ϱ^⋆)^⋆(x)(eval a) = eval (ϱ(x) a)`. -/
theorem dualRep_dualRep_eval (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : V ≃ₗ[R] V) (h : ∀ u : M, ϱ (A.twist u) ∘ₗ β.toLinearMap = β.toLinearMap ∘ₗ ϱ u)
    (x : M) (a : V) : dualRep A (dualRep A ϱ β) (dualInvEnd β) x (Module.Dual.eval R V a) =
      Module.Dual.eval R V (ϱ x a) := by
  ext ξ; simp only [dualRep_eval, Module.Dual.eval_apply, dualInvEnd_symm_apply, neg_neg]
  have h1 := LinearMap.congr_fun (h (A.twist x)) (β a); have h2 := LinearMap.congr_fun (h x) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  rw [h1, h2, β.symm_apply_apply, β.symm_apply_apply]
/-- Coadjoint representation `ad^⋆ = dualRep A (adjoint A) α` on `Module.Dual R M`. -/
def coadjointRep (A : _root_.HomBracketAlgebra R M) (α : M ≃ₗ[R] M) :
    M →ₗ[R] Module.End R (Module.Dual R M) := dualRep A (adjoint A) α
/-- Definitional unfolding of `HomMalcev.coadjointRep`. -/
theorem coadjointRep_def (A : _root_.HomBracketAlgebra R M) (α : M ≃ₗ[R] M) :
    coadjointRep A α = dualRep A (adjoint A) α := by rfl
@[simp, grind =] theorem coadjointRep_eval (A : _root_.HomBracketAlgebra R M) (α : M ≃ₗ[R] M)
    (x : M) (ξ : Module.Dual R M) (y : M) :
    coadjointRep A α x ξ y = -ξ (α.symm (α.symm (A.bracket (A.twist x) y))) := by rfl
/-- Over additive-torsion-free `M`, `coadjointRep A α` is a representation of multiplicative `A`. -/
theorem coadjointRep_isRepresentation [IsAddTorsionFree M] (A : _root_.HomBracketAlgebra R M)
    [A.IsHomMalcev] (α : M ≃ₗ[R] M) (hmul : A.IsMultiplicative) (hα : α.toLinearMap = A.twist) :
    IsRepresentation A (coadjointRep A α) (dualInvEnd α).toLinearMap := by
  rw [coadjointRep_def]; exact dualRep_isRepresentation (hα.symm ▸ adjoint_isRepresentation A hmul)
/-- Semidirect-product `_root_.HomBracketAlgebra` on `M × Module.Dual R M`. -/
def coadjointSemidirectHomBracket (A : _root_.HomBracketAlgebra R M) (α : M ≃ₗ[R] M) :
    _root_.HomBracketAlgebra R (M × Module.Dual R M) :=
  semidirectHomBracket A (coadjointRep A α) (dualInvEnd α).toLinearMap
@[simp, grind =] theorem coadjointSemidirectHomBracket_bracket (A : _root_.HomBracketAlgebra R M)
    (α : M ≃ₗ[R] M) :
    (coadjointSemidirectHomBracket A α).bracket = semidirectBracket A (coadjointRep A α) := by rfl
@[simp, grind =] theorem coadjointSemidirectHomBracket_twist (A : _root_.HomBracketAlgebra R M)
    (α : M ≃ₗ[R] M) : (coadjointSemidirectHomBracket A α).twist =
      semidirectHom A (dualInvEnd α).toLinearMap := by rfl
/-- `coadjointSemidirectHomBracket A α` is Hom-Malcev over additive-torsion-free `M`. -/
theorem coadjointSemidirectHomBracket_isHomMalcev [IsAddTorsionFree M]
    (A : _root_.HomBracketAlgebra R M) [A.IsHomMalcev] (α : M ≃ₗ[R] M) (hmul : A.IsMultiplicative)
    (hα : α.toLinearMap = A.twist) : (coadjointSemidirectHomBracket A α).IsHomMalcev :=
  semidirectHomBracket_isHomMalcev hmul (coadjointRep_isRepresentation A α hmul hα)
/-- `coadjointSemidirectHomBracket A α` is multiplicative. -/
theorem coadjointSemidirectHomBracket_isMultiplicative [IsAddTorsionFree M]
    (A : _root_.HomBracketAlgebra R M) [A.IsHomMalcev] (α : M ≃ₗ[R] M) (hmul : A.IsMultiplicative)
    (hα : α.toLinearMap = A.twist) : (coadjointSemidirectHomBracket A α).IsMultiplicative :=
  semidirectHomBracket_isMultiplicative hmul (coadjointRep_isRepresentation A α hmul hα)
end DualAndCoadjoint
/-- Over a field `K`, for finite-dimensional `V`, conjugating the double-dual representation by
`(Module.evalEquiv K V).symm` recovers `ϱ x`. -/
theorem dualRep_dualRep_equiv {K M V : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : _root_.HomBracketAlgebra K M)
    (ϱ : M →ₗ[K] Module.End K V) (β : V ≃ₗ[K] V)
    (h : ∀ u : M, ϱ (A.twist u) ∘ₗ β.toLinearMap = β.toLinearMap ∘ₗ ϱ u) (x : M) :
    (Module.evalEquiv K V).symm.conj (dualRep A (dualRep A ϱ β) (dualInvEnd β) x) = ϱ x := by
  ext a; change (Module.evalEquiv K V).symm
    (dualRep A (dualRep A ϱ β) (dualInvEnd β) x (Module.Dual.eval K V a)) = ϱ x a
  rw [dualRep_dualRep_eval A ϱ β h x a]; exact (Module.evalEquiv K V).symm_apply_apply (ϱ x a)
/-- Two-dimensional non-abelian multiplicative Hom-bracket algebra `aff(1)` on `Fin 2 → R`. -/
def aff2HomMalcev (R : Type*) [CommRing R] : _root_.HomBracketAlgebra R (Fin 2 → R) where
  bracket := LinearMap.mk₂ R (fun u v ↦ ![0, u 0 * v 1 - u 1 * v 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
  twist := nonMultSemidirectEnd R
  bracket_self _ := funext fun i ↦ by fin_cases i <;> simp; ring
@[simp, grind =] theorem aff2HomMalcev_bracket_apply {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    (aff2HomMalcev R).bracket u v = ![0, u 0 * v 1 - u 1 * v 0] := by rfl
@[simp, grind =] theorem aff2HomMalcev_twist_apply {R : Type*} [CommRing R] (u : Fin 2 → R) :
    (aff2HomMalcev R).twist u = ![u 0, 2 * u 1] := by rfl
/-- `aff2HomMalcev R` is a Hom-Malcev algebra. -/
theorem aff2HomMalcev_isHomMalcev (R : Type*) [CommRing R] : (aff2HomMalcev R).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro x y z
  ext i; fin_cases i <;> simp [HomAlgebra.homJacobian_apply]; ring
/-- `aff2HomMalcev R` is multiplicative. -/
theorem aff2HomMalcev_isMultiplicative (R : Type*) [CommRing R] :
    (aff2HomMalcev R).IsMultiplicative :=
  (_root_.HomBracketAlgebra.isMultiplicative_iff (aff2HomMalcev R)).mpr fun _ _ ↦
    funext fun i ↦ by fin_cases i <;> simp; ring
/-- Linear equivalence `u ↦ ![u 0, 2 * u 1]` realizing `(aff2HomMalcev K).twist`. -/
noncomputable def aff2TwistEquiv (K : Type*) [Field K] [CharZero K] :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  { toLinearMap := nonMultSemidirectEnd K, invFun := fun u ↦ ![u 0, (2 : K)⁻¹ * u 1],
    left_inv := fun u ↦ by ext i; fin_cases i; exacts [rfl, inv_mul_cancel_left₀ two_ne_zero (u 1)],
    right_inv := fun u ↦ by
      ext i; fin_cases i; exacts [rfl, mul_inv_cancel_left₀ two_ne_zero (u 1)] }
@[simp, grind =] theorem aff2TwistEquiv_toLinearMap (K : Type*) [Field K] [CharZero K] :
    (aff2TwistEquiv K).toLinearMap = (aff2HomMalcev K).twist := by rfl
@[simp, grind =] theorem aff2TwistEquiv_symm_apply (K : Type*) [Field K] [CharZero K]
    (u : Fin 2 → K) : (aff2TwistEquiv K).symm u = ![u 0, (2 : K)⁻¹ * u 1] := by rfl
/-- `adjoint` is a representation on `aff2HomMalcev K`, while `dualAction ∘ adjoint` is not. -/
theorem dualAction_not_isRepresentation (K : Type*) [Field K] [CharZero K] :
    IsRepresentation (aff2HomMalcev K) (adjoint (aff2HomMalcev K))
        (aff2TwistEquiv K).toLinearMap ∧
      ¬ IsRepresentation (aff2HomMalcev K) (dualAction (adjoint (aff2HomMalcev K)))
          (dualInvEnd (aff2TwistEquiv K)).toLinearMap := by
  have := aff2HomMalcev_isHomMalcev K
  have hmul := aff2HomMalcev_isMultiplicative K
  refine ⟨by simpa only [aff2TwistEquiv_toLinearMap] using
    adjoint_isRepresentation_of_charZero (aff2HomMalcev K) hmul, fun hbad ↦ ?_⟩
  have h := LinearMap.congr_fun
    (hbad.bracket_apply ![1, 0] ![0, 1] ![1, 0] (LinearMap.proj (R := K) (1 : Fin 2))) ![1, 0]
  simp only [aff2HomMalcev_bracket_apply, aff2HomMalcev_twist_apply, dualAction_apply,
    adjoint_apply, LinearEquiv.coe_coe, dualInvEnd_apply, aff2TwistEquiv_symm_apply,
    LinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply,
    LinearMap.add_apply] at h
  norm_num at h
/-- Linear equivalence `u ↦ (2 : K) • u` realizing `(so3ScaledHomMalcev K).twist`. -/
noncomputable def so3ScaledEquiv (K : Type*) [Field K] [CharZero K] :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
  { toLinearMap := (2 : K) • LinearMap.id, invFun := fun u ↦ (2 : K)⁻¹ • u,
    left_inv := fun u ↦ funext fun i ↦ inv_mul_cancel_left₀ two_ne_zero (u i),
    right_inv := fun u ↦ funext fun i ↦ mul_inv_cancel_left₀ two_ne_zero (u i) }
@[simp, grind =] theorem so3ScaledEquiv_toLinearMap (K : Type*) [Field K] [CharZero K] :
    (so3ScaledEquiv K).toLinearMap = (so3ScaledHomMalcev K).twist := by rfl
@[simp, grind =] theorem so3ScaledEquiv_symm_apply (K : Type*) [Field K] [CharZero K]
    (u : Fin 3 → K) : (so3ScaledEquiv K).symm u = (2 : K)⁻¹ • u := by rfl
/-- Over a characteristic-zero field `K`, `coadjointRep` fails on `so3ScaledHomMalcev K`. -/
theorem so3ScaledHomMalcev_not_isRepresentation_coadjointRep (K : Type*) [Field K] [CharZero K] :
    ¬ IsRepresentation (so3ScaledHomMalcev K)
        (coadjointRep (so3ScaledHomMalcev K) (so3ScaledEquiv K))
        (dualInvEnd (so3ScaledEquiv K)).toLinearMap := by
  intro hrep; have h := LinearMap.congr_fun
    (hrep.twist_apply ![1, 0, 0] (LinearMap.proj (R := K) (2 : Fin 3))) ![0, 1, 0]
  simp only [coadjointRep_eval, LinearEquiv.coe_coe, dualInvEnd_apply, so3ScaledEquiv_symm_apply,
    so3ScaledHomMalcev_twist_apply, so3ScaledHomMalcev_bracket_apply, LinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h; norm_num at h

/-! ### 7. Kupershmidt operators, Rota–Baxter operators, graphs, and Nijenhuis matrices -/
section KupershmidtOperators
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
/-- `R_op` is Kupershmidt on `(A, adjoint A, A.twist)` iff it is Rota–Baxter of weight `0`. -/
theorem isKupershmidt_adjoint_iff_isRotaBaxter (A : _root_.HomBracketAlgebra R M)
    (R_op : Module.End R M) : IsKupershmidt A (adjoint A) A.twist R_op ↔ IsRotaBaxter A R_op := by
  simp only [isKupershmidt_iff, isRotaBaxter_iff, adjoint_apply]
  exact and_congr eq_comm
    (forall₂_congr fun x y ↦ by rw [A.bracket_skew (R_op y) x, sub_neg_eq_add])
/-- Untwisted `IsKupershmidt` reduces to `⁅T a, T b⁆ = T (ϱ (T a) b - ϱ (T b) a)`. -/
theorem isKupershmidt_ofMalcevAlgebra_iff {M' : Type*} [MalcevRing M'] [MalcevAlgebra R M']
    (ϱ : M' →ₗ[R] Module.End R V) (T : V →ₗ[R] M') :
    IsKupershmidt (_root_.HomBracketAlgebra.ofMalcevAlgebra R M') ϱ LinearMap.id T ↔
      ∀ a b : V, ⁅T a, T b⁆ = T (ϱ (T a) b - ϱ (T b) a) := by
  have ht : (_root_.HomBracketAlgebra.ofMalcevAlgebra R M').twist ∘ₗ T = T :=
    LinearMap.ext fun v ↦ _root_.HomBracketAlgebra.ofMalcevAlgebra_twist R M' (T v)
  simp only [isKupershmidt_iff, _root_.HomBracketAlgebra.ofMalcevAlgebra_bracket, ht,
    LinearMap.comp_id, true_and]
/-- Yau twisting of Kupershmidt operators along `α : MalcevHom R M' M'` and `α ∘ₗ T = T ∘ₗ β`. -/
theorem twistKupershmidt {M' : Type*} [MalcevRing M'] [MalcevAlgebra R M']
    (α : MalcevHom R M' M') {ϱ : M' →ₗ[R] Module.End R V} (β : Module.End R V) {T : V →ₗ[R] M'}
    (hT : IsKupershmidt (_root_.HomBracketAlgebra.ofMalcevAlgebra R M') ϱ LinearMap.id T)
    (hαβ : α.toLinearMap ∘ₗ T = T ∘ₗ β) :
    IsKupershmidt ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M').twistBy (α : M' →ₗ[R] M'))
      (twistRep α ϱ β) β T := by
  have hT2 := (isKupershmidt_ofMalcevAlgebra_iff ϱ T).mp hT
  have hTb (v : V) : T (β v) = α (T v) := (LinearMap.congr_fun hαβ v).symm
  refine isKupershmidt_iff.mpr ⟨hαβ, fun a b ↦ ?_⟩
  calc ((_root_.HomBracketAlgebra.ofMalcevAlgebra R M').twistBy (α : M' →ₗ[R] M')).bracket (T a)
        (T b) = ⁅α (T a), α (T b)⁆ := α.map_lie (T a) (T b)
    _ = ⁅T (β a), T (β b)⁆ := by rw [← hTb a, ← hTb b]
    _ = T (ϱ (T (β a)) (β b) - ϱ (T (β b)) (β a)) := hT2 (β a) (β b)
    _ = T (twistRep α ϱ β (T a) b - twistRep α ϱ β (T b) a) := by
      simp only [twistRep_apply, hTb a, hTb b]
/-- `T` is Kupershmidt on `(A, ϱ, β)` iff `kupershmidtGraph T` is closed under bracket and twist. -/
theorem isKupershmidt_iff_kupershmidtGraph_closed (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) : IsKupershmidt A ϱ β T ↔
      (∀ {p q : M × V}, p ∈ kupershmidtGraph T → q ∈ kupershmidtGraph T →
        semidirectBracket A ϱ p q ∈ kupershmidtGraph T) ∧
      ∀ {p : M × V}, p ∈ kupershmidtGraph T → semidirectHom A β p ∈ kupershmidtGraph T := by
  rw [isKupershmidt_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun {p q} hp hq ↦ ?_, fun {p} hp ↦ ?_⟩, fun ⟨hbr, htw⟩ ↦
    ⟨LinearMap.ext fun a ↦ htw (mem_kupershmidtGraph_iff.mpr rfl : (T a, a) ∈ kupershmidtGraph T),
      fun a b ↦ hbr (mem_kupershmidtGraph_iff.mpr rfl : (T a, a) ∈ kupershmidtGraph T)
        (mem_kupershmidtGraph_iff.mpr rfl : (T b, b) ∈ kupershmidtGraph T)⟩⟩
  · rw [mem_kupershmidtGraph_iff] at hp hq ⊢
    simp only [semidirectBracket_fst, semidirectBracket_snd, hp, hq]; exact h2 p.2 q.2
  · rw [mem_kupershmidtGraph_iff] at hp ⊢
    simp only [semidirectHom_fst, semidirectHom_snd, hp]; exact LinearMap.congr_fun h1 p.2
/-- Graph `kupershmidtGraph T` is closed under `semidirectBracket A ϱ` for Kupershmidt `T`. -/
theorem kupershmidtGraph_bracket_mem {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M}
    (hT : IsKupershmidt A ϱ β T) : ∀ p ∈ kupershmidtGraph T, ∀ q ∈ kupershmidtGraph T,
      semidirectBracket A ϱ p q ∈ kupershmidtGraph T :=
  fun _ hp _ hq ↦ ((isKupershmidt_iff_kupershmidtGraph_closed A ϱ β T).mp hT).1 hp hq
/-- Graph `kupershmidtGraph T` is closed under `semidirectHom A β` for Kupershmidt `T`. -/
theorem kupershmidtGraph_twist_mem {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M}
    (hT : IsKupershmidt A ϱ β T) :
    ∀ p ∈ kupershmidtGraph T, semidirectHom A β p ∈ kupershmidtGraph T :=
  fun _ hp ↦ ((isKupershmidt_iff_kupershmidtGraph_closed A ϱ β T).mp hT).2 hp
/-- Graph `_root_.HomBracketAlgebra` on `kupershmidtGraph T` inside `M × V`. -/
def kupershmidtGraphHomBracket (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) {T : V →ₗ[R] M} (hT : IsKupershmidt A ϱ β T) :
    _root_.HomBracketAlgebra R (kupershmidtGraph T) :=
  (semidirectHomBracket A ϱ β).restrict (kupershmidtGraph T)
    (kupershmidtGraph_twist_mem hT) (kupershmidtGraph_bracket_mem hT)
/-- Canonical inclusion `_root_.HomBracketHom` of `kupershmidtGraphHomBracket` into `M × V`. -/
def kupershmidtGraphSubtypeHom (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) {T : V →ₗ[R] M} (hT : IsKupershmidt A ϱ β T) :
    _root_.HomBracketHom (kupershmidtGraphHomBracket A ϱ β hT) (semidirectHomBracket A ϱ β) :=
  (semidirectHomBracket A ϱ β).subtypeHom (kupershmidtGraph T)
    (kupershmidtGraph_twist_mem hT) (kupershmidtGraph_bracket_mem hT)
@[simp, grind =] theorem coe_kupershmidtGraphHomBracket_twist (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) {T : V →ₗ[R] M}
    (hT : IsKupershmidt A ϱ β T) (x : kupershmidtGraph T) :
    ((kupershmidtGraphHomBracket A ϱ β hT).twist x : M × V) = semidirectHom A β x.1 := by rfl
@[simp, grind =] theorem coe_kupershmidtGraphHomBracket_bracket (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) {T : V →ₗ[R] M}
    (hT : IsKupershmidt A ϱ β T) (x y : kupershmidtGraph T) :
    ((kupershmidtGraphHomBracket A ϱ β hT).bracket x y : M × V) =
      semidirectBracket A ϱ x.1 y.1 := by rfl
/-- `kupershmidtGraphHomBracket` is Hom-Malcev over additive-torsion-free `M`. -/
theorem kupershmidtGraphHomBracket_isHomMalcev [IsAddTorsionFree M]
    {A : _root_.HomBracketAlgebra R M} [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} (hrep : IsRepresentation A ϱ β)
    {T : V →ₗ[R] M} (hT : IsKupershmidt A ϱ β T) :
    (kupershmidtGraphHomBracket A ϱ β hT).IsHomMalcev :=
  have := semidirectHomBracket_isHomMalcev hmul hrep
  _root_.HomBracketAlgebra.instIsHomMalcevRestrict (semidirectHomBracket A ϱ β)
    (kupershmidtGraph T) (kupershmidtGraph_twist_mem hT) (kupershmidtGraph_bracket_mem hT)
/-- `kupershmidtGraphHomBracket` is multiplicative when `A` is multiplicative and `hrep`. -/
theorem kupershmidtGraphHomBracket_isMultiplicative {A : _root_.HomBracketAlgebra R M}
    (hmul : A.IsMultiplicative) {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hrep : IsRepresentation A ϱ β) {T : V →ₗ[R] M} (hT : IsKupershmidt A ϱ β T) :
    (kupershmidtGraphHomBracket A ϱ β hT).IsMultiplicative :=
  have := semidirectHomBracket_isMultiplicative hmul hrep
  _root_.HomBracketAlgebra.instIsMultiplicativeRestrict (semidirectHomBracket A ϱ β)
    (kupershmidtGraph T) (kupershmidtGraph_twist_mem hT) (kupershmidtGraph_bracket_mem hT)
/-- `T` is Kupershmidt iff `kupershmidtGraph T` is a Hom-Malcev subalgebra of `M ⋉ V`. -/
theorem isKupershmidt_iff_exists_kupershmidtGraphHomBracket [IsAddTorsionFree M]
    (A : _root_.HomBracketAlgebra R M) [A.IsHomMalcev] (hmul : A.IsMultiplicative)
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} (hrep : IsRepresentation A ϱ β)
    (T : V →ₗ[R] M) :
    IsKupershmidt A ϱ β T ↔
      ∃ (S : Submodule R (M × V))
        (ht : ∀ p ∈ S, (semidirectHomBracket A ϱ β).twist p ∈ S)
        (hbr : ∀ p ∈ S, ∀ q ∈ S, (semidirectHomBracket A ϱ β).bracket p q ∈ S),
        S = kupershmidtGraph T ∧ ((semidirectHomBracket A ϱ β).restrict S ht hbr).IsHomMalcev := by
  refine ⟨fun hT ↦ ⟨kupershmidtGraph T, kupershmidtGraph_twist_mem hT,
      kupershmidtGraph_bracket_mem hT, rfl,
      kupershmidtGraphHomBracket_isHomMalcev hmul hrep hT⟩,
    fun ⟨S, ht, hbr, hS, _⟩ ↦ (isKupershmidt_iff_kupershmidtGraph_closed A ϱ β T).mpr
      ⟨fun {p q} hp hq ↦ hS ▸ hbr p (hS ▸ hp) q (hS ▸ hq),
        fun {p} hp ↦ hS ▸ ht p (hS ▸ hp)⟩⟩
/-- `T` is Kupershmidt on `(A, ϱ, β)` iff `kupershmidtNijenhuisMatrix T` satisfies the Nijenhuis
conditions for `(semidirectBracket A ϱ, semidirectHom A β)`. -/
theorem isKupershmidt_iff_kupershmidtNijenhuisMatrix (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) :
    IsKupershmidt A ϱ β T ↔ semidirectHom A β ∘ₗ kupershmidtNijenhuisMatrix T =
        kupershmidtNijenhuisMatrix T ∘ₗ semidirectHom A β ∧ ∀ p q : M × V,
      semidirectBracket A ϱ (kupershmidtNijenhuisMatrix T p) (kupershmidtNijenhuisMatrix T q) =
        kupershmidtNijenhuisMatrix T (semidirectBracket A ϱ (kupershmidtNijenhuisMatrix T p) q -
          semidirectBracket A ϱ (kupershmidtNijenhuisMatrix T q) p -
          kupershmidtNijenhuisMatrix T (semidirectBracket A ϱ p q)) := by
  rw [isKupershmidt_iff]; refine and_congr
    ⟨fun h ↦ LinearMap.ext fun p ↦ Prod.ext (LinearMap.congr_fun h p.2) (by simp),
      fun h ↦ LinearMap.ext fun a ↦ congrArg Prod.fst (LinearMap.congr_fun h (0, a))⟩
    ⟨fun h p q ↦ Prod.ext (by
        simp only [semidirectBracket_fst, kupershmidtNijenhuisMatrix_apply, Prod.snd_sub,
          semidirectBracket_snd, map_zero, sub_zero]; exact h p.2 q.2) (by simp), fun h a b ↦ by
      simpa only [semidirectBracket_fst, kupershmidtNijenhuisMatrix_apply, Prod.snd_sub,
        semidirectBracket_snd, map_zero, sub_zero] using congrArg Prod.fst (h (0, a) (0, b))⟩
/-- `T` is Kupershmidt on `(A, ϱ, β)` iff `kupershmidtNijenhuisMatrix T` is a Nijenhuis operator
on `semidirectHomBracket A ϱ β`. -/
theorem isKupershmidt_iff_isNijenhuis_kupershmidtNijenhuisMatrix
    (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V)
    (T : V →ₗ[R] M) : IsKupershmidt A ϱ β T ↔
      IsNijenhuis (semidirectHomBracket A ϱ β) (kupershmidtNijenhuisMatrix T) := by
  rw [isNijenhuis_iff, semidirectHomBracket_twist, semidirectHomBracket_bracket]
  exact isKupershmidt_iff_kupershmidtNijenhuisMatrix A ϱ β T
end KupershmidtOperators
end HomMalcev
end Papers.arxiv_2205_03762
end
