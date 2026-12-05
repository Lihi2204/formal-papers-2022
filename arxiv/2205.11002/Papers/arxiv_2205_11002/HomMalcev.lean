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

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.Dual.Defs
public import PaperLib.Algebra.HomAlgebra.Malcev
public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import PaperLib.Algebra.NonAssoc.Malcev.Sagle

/-!
# Hom-Malcev Algebras, Representations, $\mathcal{O}$-Operators, and Hom-Pre-Malcev Algebras

Foundations of Hom-Malcev algebras and Hom-pre-Malcev algebras over a commutative ring `R`,
built on canonical `HomBracketAlgebra` and `HomBracketHom` carriers from
`PaperLib.Algebra.HomAlgebra.Malcev`, formalizing Sections 1 and 2 of Harrathi, Mabrouk, Ncib,
and Silvestrov, *Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean
axioms.

## Main declarations

- `homJacobian`, `SatisfiesHomMalcevJacobian`, `satisfiesHomMalcevJacobian_iff_isHomMalcev`,
  `SatisfiesHomMalcevSagle`, `IsMultiplicativeBracket`, `IsRegularBracket`,
  `isMultiplicative_satisfiesHomMalcevJacobian_iff_sagle`,
  `isHomMalcev_iff_satisfiesHomMalcevSagle`: Hom-Jacobian `J_α` on canonical `HomBracketAlgebra`,
  equivalence with `HomBracketAlgebra.IsHomMalcev`, and Yau's equivalence between `(1.1)` and
  `(1.2)` under multiplicativity and `Invertible (2 : R)`.
- `HomMalcevAlgebra`, `RegularHomMalcevAlgebra`, `HomMalcevHom`, `HomMalcevAlgebra.ofJacobian`,
  `HomMalcevAlgebra.ofMalcevSagle`, `HomMalcevAlgebra.yauTwist`,
  `HomMalcevAlgebra.octonionHomMalcev`: Hom-Malcev algebras, regular Hom-Malcev algebras,
  morphisms (with equivalence to `HomBracketHom`), Yau twisting of Malcev algebras, and the
  non-Lie split-octonion witness.
- `HomMalcevRep`, `HomMalcevAlgebra.adjointPowNat`, `HomMalcevAlgebra.adjoint`,
  `RegularHomMalcevAlgebra.adjointPowInt`, `HomMalcevRep.dual`,
  `RegularHomMalcevAlgebra.dualHomMalcevRep`, `HomMalcevRep.semidirectHomMalcevAlgebra`,
  `isHomMalcevRep_iff_semidirect`: representations, `α^s`-adjoint representations, dual
  representations on `Module.Dual R V`, and semidirect products `A × V`.
- `IsHomMalcevOOperator`, `HomMalcevOOperator`, `IsHomMalcevRotaBaxter`, `HomMalcevRotaBaxter`,
  `isHomMalcevRotaBaxter_iff_oOperator_adjoint`: $\mathcal{O}$-operators and Rota-Baxter operators.
- `HomPreMalcevAlgebra`, `RegularHomPreMalcevAlgebra`, `HomPreMalcevHom`,
  `HomPreMalcevAlgebra.hpmDefect`, `HomPreMalcevAlgebra.subAdjacent`,
  `HomMalcevOOperator.toHomPreMalcevAlgebra`, `HomMalcevOOperator.homMalcevHom`,
  `HomMalcevRotaBaxter.toHomPreMalcevAlgebra`: Hom-pre-Malcev algebras, 10-term defect,
  morphisms, sub-adjacent Hom-Malcev algebras `A^C`, and $\mathcal{O}$-operator constructions.
- `nonMultCounterexample`, `nonMultAdjointCounterexample`,
  `printedSemidirectBracket_not_right_zero`: characteristic-zero counterexamples over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Sections 1–2):
  - Definition 1.1 —
    `homJacobian`, `SatisfiesHomMalcevJacobian`, `satisfiesHomMalcevJacobian_iff_isHomMalcev`,
    `SatisfiesHomMalcevSagle`, `isMultiplicative_satisfiesHomMalcevJacobian_iff_sagle`,
    `HomMalcevAlgebra`
  - Definition 2.1 — `HomMalcevRep`
  - Example 2.1 — `HomMalcevAlgebra.adjointPowNat`, `HomMalcevAlgebra.adjoint`,
    `RegularHomMalcevAlgebra.adjointPowInt`
  - Example 2.2 — `HomMalcevRep.dual`,
    `RegularHomMalcevAlgebra.dualHomMalcevRep`,
    `RegularHomMalcevAlgebra.dualHomMalcevRep_apply_symm`
  - Proposition 2.1 —
    `HomMalcevRep.semidirectHomMalcevAlgebra`, `isHomMalcevRep_iff_semidirect`
  - Equation (2.4) and Example 2.3 — `IsHomMalcevOOperator`,
    `HomMalcevOOperator`, `IsHomMalcevRotaBaxter`, `HomMalcevRotaBaxter`,
    `isHomMalcevRotaBaxter_iff_oOperator_adjoint`
  - Definition 2.2 — `HomPreMalcevAlgebra`,
    `HomPreMalcevAlgebra.hpmDefect`, `HomPreMalcevAlgebra.hom_pre_malcev_iff_hpmDefect_eq_zero`,
    `RegularHomPreMalcevAlgebra`
  - Definition 2.3 — `HomPreMalcevHom`
  - Proposition 2.2 —
    `HomPreMalcevAlgebra.subAdjacent`
  - Proposition 2.3 —
    `HomMalcevOOperator.toHomPreMalcevAlgebra`, `HomMalcevOOperator.homMalcevHom`
  - Corollary 2.1 — `HomMalcevRotaBaxter.toHomPreMalcevAlgebra`

## Formalization Notes

1. **Multiplicativity in Definition 1.1 and Example 2.1**: In `arXiv:2205.11002v1`, Definition 1.1
   states the equivalence of `(1.1)` and `(1.2)` without listing multiplicativity
   `α([x, y]) = [α(x), α(y)]` (standing in Yau's theorem), and Example 2.1 defines
   `ad^s_x(y) = [α^s(x), y]` without multiplicativity. Over `ℚ`, `nonMultCounterexample` satisfies
   `(1.1)` while failing `(1.2)`, and `nonMultAdjointCounterexample` satisfies `(1.1)` and `(1.2)`
   while its `ad^0` fails `(2.1)`.
2. **Semidirect product formula and twist compatibility in Proposition 2.1**: Line 351 prints
   `[x + a, y + b]_ρ = [x, y] + ρ(x)a - ρ(y)b` (which fails right zero preservation, witnessed by
   `printedSemidirectBracket_not_right_zero`), and the converse direction `(A ⊕ V Hom-Malcev) →
   (V, ρ, β) rep` requires `(2.1)` (`ρ(α(x)) ∘ β = β ∘ ρ(x)`). Both are formalized cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

/-! ### 1. Hom-Malcev Identities on Canonical `HomBracketAlgebra` -/

section HomMalcevIdentities

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The Hom-Jacobian ($\alpha$-Jacobian) on a `HomBracketAlgebra` `H`:
`J_α(x, y, z) = [[x, y], α(z)] + [[y, z], α(x)] + [[z, x], α(y)]`. -/
def homJacobian (H : HomBracketAlgebra R A) (x y z : A) : A :=
  H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.bracket y z) (H.twist x) +
    H.bracket (H.bracket z x) (H.twist y)

/-- Definitional unfolding of `homJacobian`. -/
theorem homJacobian_def (H : HomBracketAlgebra R A) (x y z : A) :
    homJacobian H x y z =
      H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.bracket y z) (H.twist x) +
        H.bracket (H.bracket z x) (H.twist y) := rfl

/-- Sign comparison `homJacobian H x y z = -H.homJacobiator x y z`. -/
theorem homJacobian_eq_neg_homJacobiator (H : HomBracketAlgebra R A) (x y z : A) :
    homJacobian H x y z = -H.homJacobiator x y z := by
  simp only [homJacobian_def, HomBracketAlgebra.homJacobiator_def]
  rw [H.bracket_skew (H.bracket x y) (H.twist z), H.bracket_skew (H.bracket y z) (H.twist x),
    H.bracket_skew (H.bracket z x) (H.twist y)]; abel

/-- Cyclic invariance `J_α(y, z, x) = J_α(x, y, z)` of the Hom-Jacobian. -/
theorem homJacobian_cycle (H : HomBracketAlgebra R A) (x y z : A) :
    homJacobian H y z x = homJacobian H x y z := by simp only [homJacobian_def]; abel

/-- Skew-symmetry `J_α(y, x, z) = -J_α(x, y, z)` of the Hom-Jacobian in its first two arguments. -/
theorem homJacobian_swap_left (H : HomBracketAlgebra R A) (x y z : A) :
    homJacobian H y x z = -homJacobian H x y z := by
  simp only [homJacobian_def, H.bracket_skew y x, H.bracket_skew x z, H.bracket_skew z y,
    map_neg, LinearMap.neg_apply]; abel

/-- Multiplicativity predicate `∀ x y, α([x, y]) = [α(x), α(y)]` on `HomBracketAlgebra`. -/
def IsMultiplicativeBracket (H : HomBracketAlgebra R A) : Prop :=
  ∀ x y : A, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Equivalence with upstream `HomBracketAlgebra.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicativeBracket_iff (H : HomBracketAlgebra R A) :
    IsMultiplicativeBracket H ↔ H.IsMultiplicative :=
  (HomBracketAlgebra.isMultiplicative_iff H).symm

/-- Iterates `α^n` preserve brackets when `IsMultiplicativeBracket H`. -/
theorem IsMultiplicativeBracket.map_twistPow_bracket {H : HomBracketAlgebra R A}
    (hm : IsMultiplicativeBracket H) (n : ℕ) (x y : A) :
    H.twistPow n (H.bracket x y) = H.bracket (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [HomModule.twistPow_succ_apply, ih, hm, ← HomModule.twistPow_succ_apply,
      ← HomModule.twistPow_succ_apply]

/-- Multiplicativity implies `α(J_α(x, y, z)) = J_α(α(x), α(y), α(z))`. -/
theorem IsMultiplicativeBracket.map_twist_homJacobian {H : HomBracketAlgebra R A}
    (hm : IsMultiplicativeBracket H) (x y z : A) :
    H.twist (homJacobian H x y z) = homJacobian H (H.twist x) (H.twist y) (H.twist z) := by
  simp only [homJacobian_def, map_add, hm _ _]

/-- Regularity predicate `Function.Bijective H.twist` on `HomBracketAlgebra`. -/
def IsRegularBracket (H : HomBracketAlgebra R A) : Prop := Function.Bijective H.twist

/-- Definitional unfolding of `IsRegularBracket`. -/
theorem isRegularBracket_def (H : HomBracketAlgebra R A) :
    IsRegularBracket H ↔ Function.Bijective H.twist := Iff.rfl

/-- Hom-Malcev Jacobian identity `J_α(α(x), α(y), [x, z]) = [J_α(x, y, z), α²(x)]`. -/
def SatisfiesHomMalcevJacobian (H : HomBracketAlgebra R A) : Prop :=
  ∀ x y z : A,
    homJacobian H (H.twist x) (H.twist y) (H.bracket x z) =
      H.bracket (homJacobian H x y z) (H.twist (H.twist x))

/-- Definitional unfolding of `SatisfiesHomMalcevJacobian`. -/
theorem satisfiesHomMalcevJacobian_def (H : HomBracketAlgebra R A) :
    SatisfiesHomMalcevJacobian H ↔
      ∀ x y z : A,
        homJacobian H (H.twist x) (H.twist y) (H.bracket x z) =
          H.bracket (homJacobian H x y z) (H.twist (H.twist x)) := Iff.rfl

/-- Equivalence with upstream `HomBracketAlgebra.IsHomMalcev`. -/
@[simp, grind =]
theorem satisfiesHomMalcevJacobian_iff_isHomMalcev (H : HomBracketAlgebra R A) :
    SatisfiesHomMalcevJacobian H ↔ H.IsHomMalcev := by
  rw [satisfiesHomMalcevJacobian_def, HomBracketAlgebra.isHomMalcev_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  rw [homJacobian_eq_neg_homJacobiator, homJacobian_eq_neg_homJacobiator, map_neg,
    LinearMap.neg_apply, neg_inj]

/-- The four-variable Sagle-type Hom-Malcev defect on `HomBracketAlgebra`. -/
def homSagleDefect (H : HomBracketAlgebra R A) (x y z t : A) : A :=
  H.bracket (H.twist (H.bracket x z)) (H.twist (H.bracket y t)) -
    (H.bracket (H.bracket (H.bracket x y) (H.twist z)) (H.twist (H.twist t)) +
      H.bracket (H.bracket (H.bracket y z) (H.twist t)) (H.twist (H.twist x)) +
      H.bracket (H.bracket (H.bracket z t) (H.twist x)) (H.twist (H.twist y)) +
      H.bracket (H.bracket (H.bracket t x) (H.twist y)) (H.twist (H.twist z)))

/-- Definitional unfolding of `homSagleDefect`. -/
theorem homSagleDefect_def (H : HomBracketAlgebra R A) (x y z t : A) :
    homSagleDefect H x y z t =
      H.bracket (H.twist (H.bracket x z)) (H.twist (H.bracket y t)) -
        (H.bracket (H.bracket (H.bracket x y) (H.twist z)) (H.twist (H.twist t)) +
          H.bracket (H.bracket (H.bracket y z) (H.twist t)) (H.twist (H.twist x)) +
          H.bracket (H.bracket (H.bracket z t) (H.twist x)) (H.twist (H.twist y)) +
          H.bracket (H.bracket (H.bracket t x) (H.twist y)) (H.twist (H.twist z))) := rfl

/-- The four-variable Sagle-type Hom-Malcev identity `homSagleDefect H x y z t = 0` for all
`x, y, z, t : A`. -/
def SatisfiesHomMalcevSagle (H : HomBracketAlgebra R A) : Prop :=
  ∀ x y z t : A,
    H.bracket (H.twist (H.bracket x z)) (H.twist (H.bracket y t)) =
      H.bracket (H.bracket (H.bracket x y) (H.twist z)) (H.twist (H.twist t)) +
        H.bracket (H.bracket (H.bracket y z) (H.twist t)) (H.twist (H.twist x)) +
        H.bracket (H.bracket (H.bracket z t) (H.twist x)) (H.twist (H.twist y)) +
        H.bracket (H.bracket (H.bracket t x) (H.twist y)) (H.twist (H.twist z))

/-- Characterization of `SatisfiesHomMalcevSagle` via vanishing of `homSagleDefect`. -/
theorem satisfiesHomMalcevSagle_iff_defect (H : HomBracketAlgebra R A) :
    SatisfiesHomMalcevSagle H ↔ ∀ x y z t : A, homSagleDefect H x y z t = 0 := by
  simp only [SatisfiesHomMalcevSagle, homSagleDefect_def, sub_eq_zero]

/-- **Characteristic-free specialization**: in any multiplicative `HomBracketAlgebra`, setting
`t = x` in `homSagleDefect H x y z x` yields the exact three-variable Hom-Malcev Jacobian defect. -/
theorem homJacobian_sub_eq_homSagleDefect {H : HomBracketAlgebra R A}
    (hm : IsMultiplicativeBracket H) (x y z : A) :
    homJacobian H (H.twist x) (H.twist y) (H.bracket x z) -
      H.bracket (homJacobian H x y z) (H.twist (H.twist x)) =
      homSagleDefect H x y z x := by
  rw [homJacobian_def, homJacobian_def, homSagleDefect_def]
  simp only [map_add, LinearMap.add_apply, H.bracket_self, map_zero, LinearMap.zero_apply, add_zero]
  have h1 : H.bracket (H.bracket (H.twist x) (H.twist y)) (H.twist (H.bracket x z)) =
      H.bracket (H.twist (H.bracket x z)) (H.twist (H.bracket y x)) := by
    rw [← hm x y, H.bracket_skew (H.twist (H.bracket x y)) (H.twist (H.bracket x z)),
      H.bracket_skew y x]; simp only [map_neg]
  have h2 : H.bracket (H.bracket (H.twist y) (H.bracket x z)) (H.twist (H.twist x)) =
      H.bracket (H.bracket (H.bracket z x) (H.twist y)) (H.twist (H.twist x)) := by
    rw [H.bracket_skew (H.twist y) (H.bracket x z), H.bracket_skew x z]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h3 : H.bracket (H.bracket (H.bracket x z) (H.twist x)) (H.twist (H.twist y)) =
      -H.bracket (H.bracket (H.bracket z x) (H.twist x)) (H.twist (H.twist y)) := by
    rw [H.bracket_skew x z]; simp only [map_neg, LinearMap.neg_apply]
  rw [h1, h2, h3]; abel

/-- Every multiplicative `HomBracketAlgebra` satisfying the four-variable Sagle-type identity
satisfies the three-variable Hom-Malcev Jacobian identity, without characteristic assumptions. -/
theorem satisfiesHomMalcevJacobian_of_sagle {H : HomBracketAlgebra R A}
    (hm : IsMultiplicativeBracket H) (hs : SatisfiesHomMalcevSagle H) :
    SatisfiesHomMalcevJacobian H := fun x y z ↦
  sub_eq_zero.mp <| (homJacobian_sub_eq_homSagleDefect hm x y z).trans
    ((satisfiesHomMalcevSagle_iff_defect H).mp hs x y z x)

private def jacobianBilin (H : HomBracketAlgebra R A) (u w y z : A) : A :=
  homJacobian H (H.twist u) (H.twist y) (H.bracket w z) -
    H.bracket (homJacobian H u y z) (H.twist (H.twist w))

private lemma jacobianBilin_symm_eq_zero {H : HomBracketAlgebra R A}
    (hj : SatisfiesHomMalcevJacobian H) (u w y z : A) :
    jacobianBilin H u w y z + jacobianBilin H w u y z = 0 := by
  have hself : ∀ a : A, jacobianBilin H a a y z = 0 := fun a ↦ sub_eq_zero.mpr (hj a y z)
  have hsum : jacobianBilin H (u + w) (u + w) y z =
      jacobianBilin H u u y z + jacobianBilin H w w y z +
        (jacobianBilin H u w y z + jacobianBilin H w u y z) := by
    simp only [jacobianBilin, homJacobian_def, map_add, LinearMap.add_apply]; abel
  rw [hself, hself, hself, add_zero, zero_add] at hsum; exact hsum.symm

private lemma bracket_twist_left_norm (H : HomBracketAlgebra R A) (a b c d : A) :
    H.bracket (H.bracket (H.twist a) (H.bracket b c)) (H.twist (H.twist d)) =
      -H.bracket (H.bracket (H.bracket b c) (H.twist a)) (H.twist (H.twist d)) := by
  rw [H.bracket_skew (H.twist a) (H.bracket b c), map_neg, LinearMap.neg_apply]

/-- **Characteristic-free doubling identity**: in any multiplicative `HomBracketAlgebra` satisfying
`SatisfiesHomMalcevJacobian`, twice `homSagleDefect` vanishes. -/
theorem two_nsmul_homSagleDefect_eq_zero {H : HomBracketAlgebra R A}
    (hm : IsMultiplicativeBracket H) (hj : SatisfiesHomMalcevJacobian H) (x y z t : A) :
    (2 : ℕ) • homSagleDefect H x y z t = 0 := by
  have hcomb :
      (jacobianBilin H x y z t + jacobianBilin H y x z t) -
        (jacobianBilin H x z t y + jacobianBilin H z x t y) +
        (jacobianBilin H x t y z + jacobianBilin H t x y z) =
      (2 : ℕ) • homSagleDefect H x y z t := by
    simp only [jacobianBilin, homJacobian_def, homSagleDefect_def, two_nsmul,
      map_add, LinearMap.add_apply, hm _ _, bracket_twist_left_norm H]
    rw [H.bracket_skew t x, H.bracket_skew y t, H.bracket_skew y x, H.bracket_skew z y,
      H.bracket_skew t z, H.bracket_skew z x,
      H.bracket_skew (H.twist z) (H.twist y), H.bracket_skew (H.twist t) (H.twist z),
      H.bracket_skew (H.twist t) (H.twist y)]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [H.bracket_skew (H.bracket (H.twist y) (H.twist z)) (H.bracket (H.twist x) (H.twist t)),
      H.bracket_skew (H.bracket (H.twist z) (H.twist t)) (H.bracket (H.twist x) (H.twist y)),
      H.bracket_skew (H.bracket (H.twist y) (H.twist t)) (H.bracket (H.twist x) (H.twist z))]
    simp only [neg_neg]; abel
  rw [jacobianBilin_symm_eq_zero hj, jacobianBilin_symm_eq_zero hj,
    jacobianBilin_symm_eq_zero hj, sub_zero, add_zero] at hcomb
  exact hcomb.symm

/-- **Polarization of the Hom-Malcev Jacobian identity** (Yau): in any multiplicative
`HomBracketAlgebra` over a commutative ring in which `2` is invertible,
`SatisfiesHomMalcevJacobian` implies `SatisfiesHomMalcevSagle`. -/
theorem satisfiesHomMalcevSagle_of_jacobian {H : HomBracketAlgebra R A} [Invertible (2 : R)]
    (hm : IsMultiplicativeBracket H) (hj : SatisfiesHomMalcevJacobian H) :
    SatisfiesHomMalcevSagle H := by
  rw [satisfiesHomMalcevSagle_iff_defect]; intro x y z t
  have h2 := two_nsmul_homSagleDefect_eq_zero hm hj x y z t
  rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat] at h2
  calc homSagleDefect H x y z t
      = (⅟(2 : R) * (2 : R)) • homSagleDefect H x y z t := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • (2 : R) • homSagleDefect H x y z t := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- **Yau's equivalence**: for any multiplicative `HomBracketAlgebra` over a commutative ring with
`Invertible (2 : R)` (in particular over any field of characteristic `0`), the three-variable
Hom-Malcev Jacobian identity is equivalent to the four-variable Sagle-type Hom-Malcev identity. -/
theorem isMultiplicative_satisfiesHomMalcevJacobian_iff_sagle {H : HomBracketAlgebra R A}
    [Invertible (2 : R)] (hm : IsMultiplicativeBracket H) :
    SatisfiesHomMalcevJacobian H ↔ SatisfiesHomMalcevSagle H :=
  ⟨satisfiesHomMalcevSagle_of_jacobian hm, satisfiesHomMalcevJacobian_of_sagle hm⟩

/-- **Typeclass form of Yau's equivalence**: on a multiplicative `HomBracketAlgebra` with
`Invertible (2 : R)`, upstream `H.IsHomMalcev` is equivalent to `SatisfiesHomMalcevSagle H`. -/
theorem isHomMalcev_iff_satisfiesHomMalcevSagle (H : HomBracketAlgebra R A)
    [Invertible (2 : R)] [H.IsMultiplicative] :
    H.IsHomMalcev ↔ SatisfiesHomMalcevSagle H := by
  rw [← satisfiesHomMalcevJacobian_iff_isHomMalcev]
  exact isMultiplicative_satisfiesHomMalcevJacobian_iff_sagle
    ((isMultiplicativeBracket_iff H).mpr inferInstance)

end HomMalcevIdentities

/-! ### 2. Hom-Malcev Algebras, Regular Algebras, Morphisms, and Non-Lie Octonion Witness -/

/-- A *Hom-Malcev algebra* over a commutative ring `R` is a canonical `HomBracketAlgebra`
`(A, [-,-], α)` satisfying the four-variable Hom-Malcev identity. -/
@[ext]
structure HomMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomBracketAlgebra R A where
  /-- The four-variable Hom-Malcev identity on `(A, [-,-], α)`. -/
  hom_malcev : SatisfiesHomMalcevSagle toHomBracketAlgebra

namespace HomMalcevAlgebra

section Basic

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Builds a multiplicative `HomMalcevAlgebra` from the three-variable Hom-Jacobian identity over
any commutative ring with `Invertible (2 : R)`. -/
def ofJacobian [Invertible (2 : R)] (B : HomBracketAlgebra R A) (hm : IsMultiplicativeBracket B)
    (hj : SatisfiesHomMalcevJacobian B) : HomMalcevAlgebra R A where
  toHomBracketAlgebra := B
  hom_malcev := satisfiesHomMalcevSagle_of_jacobian hm hj

/-- Builds a multiplicative `HomMalcevAlgebra` from the three-variable Hom-Jacobian identity over
any field of characteristic `0`. -/
def ofJacobianCharZero {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (B : HomBracketAlgebra K V) (hm : IsMultiplicativeBracket B)
    (hj : SatisfiesHomMalcevJacobian B) : HomMalcevAlgebra K V :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  ofJacobian B hm hj

/-- Every multiplicative `HomMalcevAlgebra` satisfies the three-variable Hom-Jacobian identity
`J_α(α(x), α(y), [x, z]) = [J_α(x, y, z), α²(x)]` without characteristic assumptions. -/
theorem satisfiesHomMalcevJacobian (H : HomMalcevAlgebra R A)
    (hm : IsMultiplicativeBracket H.toHomBracketAlgebra) :
    SatisfiesHomMalcevJacobian H.toHomBracketAlgebra :=
  satisfiesHomMalcevJacobian_of_sagle hm H.hom_malcev

/-- Hom-Jacobian `J_α(x, y, z)` on a `HomMalcevAlgebra`. -/
abbrev homJacobian (H : HomMalcevAlgebra R A) (x y z : A) : A :=
  Papers.arxiv_2205_11002.homJacobian H.toHomBracketAlgebra x y z

/-- Shorthand for multiplicativity `∀ x y, α([x, y]) = [α(x), α(y)]` on a `HomMalcevAlgebra`. -/
abbrev IsMultiplicative (H : HomMalcevAlgebra R A) : Prop :=
  IsMultiplicativeBracket H.toHomBracketAlgebra

/-- Shorthand for regularity `Function.Bijective H.twist` on a `HomMalcevAlgebra`. -/
abbrev IsRegular (H : HomMalcevAlgebra R A) : Prop :=
  IsRegularBracket H.toHomBracketAlgebra

/-- Pointwise four-variable Hom-Malcev identity on a `HomMalcevAlgebra`. -/
theorem bracket_twist_bracket (H : HomMalcevAlgebra R A) (x y z t : A) :
    H.bracket (H.twist (H.bracket x z)) (H.twist (H.bracket y t)) =
      H.bracket (H.bracket (H.bracket x y) (H.twist z)) (H.twist (H.twist t)) +
        H.bracket (H.bracket (H.bracket y z) (H.twist t)) (H.twist (H.twist x)) +
        H.bracket (H.bracket (H.bracket z t) (H.twist x)) (H.twist (H.twist y)) +
        H.bracket (H.bracket (H.bracket t x) (H.twist y)) (H.twist (H.twist z)) :=
  H.hom_malcev x y z t

/-- The abelian `HomMalcevAlgebra` on any `R`-module `A` with zero bracket and arbitrary linear
twisting map `α`. -/
def abelian (α : A →ₗ[R] A) : HomMalcevAlgebra R A where
  bracket := 0
  twist := α
  bracket_self _ := rfl
  hom_malcev _ _ _ _ := by simp

end Basic

section MalcevBridges

/-- **Yau twisting of Malcev algebras**: any ordinary `MalcevAlgebra R M` satisfying Sagle's
four-variable identity together with a Malcev algebra endomorphism `f : MalcevHom R M M` induces a
multiplicative `HomMalcevAlgebra R M` with twisted bracket `[x, y]_f = f ⁅x, y⁆` and twist `f`. -/
def yauTwist {R : Type u} {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (hs : SatisfiesSagle M) (f : MalcevHom R M M) : HomMalcevAlgebra R M where
  bracket :=
    { toFun x :=
        { toFun y := f ⁅x, y⁆
          map_add' y z := by rw [MalcevRing.lie_add, map_add]
          map_smul' r y := by rw [MalcevAlgebra.lie_smul, map_smul]; rfl }
      map_add' x y := by ext z; simp [MalcevRing.add_lie]
      map_smul' r x := by ext z; simp [MalcevAlgebra.smul_lie] }
  twist := f.toLinearMap
  bracket_self x := by change f ⁅x, x⁆ = 0; rw [MalcevRing.lie_self, map_zero]
  hom_malcev x y z t := by
    change f ⁅f (f ⁅x, z⁆), f (f ⁅y, t⁆)⁆ =
      f ⁅f ⁅f ⁅x, y⁆, f z⁆, f (f t)⁆ + f ⁅f ⁅f ⁅y, z⁆, f t⁆, f (f x)⁆ +
        f ⁅f ⁅f ⁅z, t⁆, f x⁆, f (f y)⁆ + f ⁅f ⁅f ⁅t, x⁆, f y⁆, f (f z)⁆
    have h0 := congrArg (fun w ↦ f (f (f w))) (sub_eq_zero.mp (hs x y z t))
    simpa only [sagleDefect_apply, map_sub, map_add, MalcevHom.map_lie] using h0

/-- The Yau twist of any Malcev algebra along a `MalcevHom` is multiplicative. -/
theorem isMultiplicative_yauTwist {R : Type u} {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (hs : SatisfiesSagle M) (f : MalcevHom R M M) :
    (yauTwist hs f).IsMultiplicative := fun x y ↦ by
  change f (f ⁅x, y⁆) = f ⁅f x, f y⁆; rw [f.map_lie]

/-- Untwisted `HomMalcevAlgebra` (`α = id`) associated to an ordinary `MalcevAlgebra R M`
satisfying Sagle's identity. -/
def ofMalcevSagle {R : Type u} {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (hs : SatisfiesSagle M) : HomMalcevAlgebra R M :=
  yauTwist hs MalcevHom.id

/-- Genuine 8-dimensional non-Lie multiplicative `HomMalcevAlgebra` over any commutative ring `R`
induced by the commutator Malcev algebra `AltMalcev (TauCeti.Octonion R)` of Zorn's split
octonions along any Malcev endomorphism `f`. -/
def octonionHomMalcev (R : Type u) [CommRing R]
    (f : MalcevHom R (AltMalcev (TauCeti.Octonion R)) (AltMalcev (TauCeti.Octonion R))) :
    HomMalcevAlgebra R (AltMalcev (TauCeti.Octonion R)) :=
  yauTwist AltMalcev.satisfiesSagle f

/-- Over `ℚ`, the split-octonion `HomMalcevAlgebra` (with identity twist) has nonvanishing
Hom-Jacobian `∃ x y z, homJacobian x y z ≠ 0`, confirming that `HomMalcevAlgebra` strictly
generalizes Hom-Lie algebras. -/
theorem octonionHomMalcev_exists_homJacobian_ne_zero :
    ∃ x y z : AltMalcev (TauCeti.Octonion ℚ),
      (octonionHomMalcev ℚ MalcevHom.id).homJacobian x y z ≠ 0 := by
  obtain ⟨x, y, z, hne⟩ := TauCeti.Octonion.exists_malcevJacobian_ne_zero_rat
  exact ⟨x, y, z, hne⟩

end MalcevBridges

end HomMalcevAlgebra

/-- A *regular Hom-Malcev algebra* over `R` equipped with a bundled `R`-linear equivalence
`twistEquiv : A ≃ₗ[R] A` realizing its invertible twisting map `α`. -/
@[ext]
structure RegularHomMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- The underlying `R`-bilinear skew-symmetric bracket. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The invertible twisting linear equivalence `α : A ≃ₗ[R] A`. -/
  twistEquiv : A ≃ₗ[R] A
  /-- Diagonal vanishing `[x, x] = 0`. -/
  bracket_self : ∀ x : A, bracket x x = 0
  /-- The four-variable Hom-Malcev identity with respect to `twistEquiv`. -/
  hom_malcev :
    SatisfiesHomMalcevSagle
      { twist := twistEquiv.toLinearMap, bracket := bracket, bracket_self := bracket_self }

namespace RegularHomMalcevAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying `HomMalcevAlgebra` of a `RegularHomMalcevAlgebra`. -/
def toHomMalcevAlgebra (H : RegularHomMalcevAlgebra R A) : HomMalcevAlgebra R A where
  bracket := H.bracket
  twist := H.twistEquiv.toLinearMap
  bracket_self := H.bracket_self
  hom_malcev := H.hom_malcev

/-- Every `RegularHomMalcevAlgebra` satisfies `IsRegular` (`Function.Bijective α`). -/
theorem isRegular (H : RegularHomMalcevAlgebra R A) : H.toHomMalcevAlgebra.IsRegular :=
  H.twistEquiv.bijective

/-- Shorthand for multiplicativity on a `RegularHomMalcevAlgebra`. -/
abbrev IsMultiplicative (H : RegularHomMalcevAlgebra R A) : Prop :=
  H.toHomMalcevAlgebra.IsMultiplicative

/-- Integer power `α^s : A ≃ₗ[R] A` (`s : ℤ`) of the invertible twisting map of `H`. -/
def twistZPow (H : RegularHomMalcevAlgebra R A) (s : ℤ) : A ≃ₗ[R] A :=
  H.twistEquiv ^ s

/-- Multiplicativity of `α⁻¹` for a multiplicative `RegularHomMalcevAlgebra`. -/
theorem map_symm_bracket {H : RegularHomMalcevAlgebra R A} (hm : H.IsMultiplicative) (x y : A) :
    H.twistEquiv.symm (H.bracket x y) =
      H.bracket (H.twistEquiv.symm x) (H.twistEquiv.symm y) := by
  apply H.twistEquiv.injective
  have h1 : H.twistEquiv (H.twistEquiv.symm (H.bracket x y)) = H.bracket x y :=
    H.twistEquiv.apply_symm_apply _
  have h2 : H.twistEquiv (H.bracket (H.twistEquiv.symm x) (H.twistEquiv.symm y)) =
      H.bracket (H.twistEquiv (H.twistEquiv.symm x)) (H.twistEquiv (H.twistEquiv.symm y)) :=
    hm _ _
  rw [h1, h2, H.twistEquiv.apply_symm_apply, H.twistEquiv.apply_symm_apply]

/-- Every integer power `α^s` (`s : ℤ`) preserves brackets in a multiplicative
`RegularHomMalcevAlgebra`. -/
theorem map_twistZPow_bracket {H : RegularHomMalcevAlgebra R A} (hm : H.IsMultiplicative)
    (s : ℤ) (x y : A) :
    H.twistZPow s (H.bracket x y) = H.bracket (H.twistZPow s x) (H.twistZPow s y) := by
  have hpos : ∀ k : ℕ, ∀ u v : A,
      (H.twistEquiv ^ k) (H.bracket u v) =
        H.bracket ((H.twistEquiv ^ k) u) ((H.twistEquiv ^ k) v) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro u v; simp only [pow_succ', mul_apply_eq_comp, ih]; exact hm _ _
  have hneg : ∀ k : ℕ, ∀ u v : A,
      (H.twistEquiv⁻¹ ^ k) (H.bracket u v) =
        H.bracket ((H.twistEquiv⁻¹ ^ k) u) ((H.twistEquiv⁻¹ ^ k) v) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro u v; simp only [pow_succ', mul_apply_eq_comp, ih]
      exact H.map_symm_bracket hm _ _
  cases s with
  | ofNat n =>
    change (H.twistEquiv ^ (n : ℤ)) (H.bracket x y) = _
    rw [zpow_natCast]; exact hpos n x y
  | negSucc n =>
    have hpow : H.twistZPow (Int.negSucc n) = H.twistEquiv⁻¹ ^ (n + 1) := by
      simp only [twistZPow, zpow_negSucc, inv_pow]
    rw [hpow]; exact hneg (n + 1) x y

end RegularHomMalcevAlgebra

/-- Bundled morphism of Hom-Malcev algebras `f : (A, [-,-], α) → (B, [-,-]', α')`. -/
@[ext]
structure HomMalcevHom {R : Type u} {A : Type v} {B : Type w} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (H₁ : HomMalcevAlgebra R A)
    (H₂ : HomMalcevAlgebra R B) where
  /-- Underlying `R`-linear map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- Preservation of the bracket: `f([x, y]) = [f(x), f(y)]'`. -/
  map_bracket' :
    ∀ x y : A, toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)
  /-- Commutation with twisting maps: `f(α(x)) = α'(f(x))`. -/
  map_twist' : ∀ x : A, toLinearMap (H₁.twist x) = H₂.twist (toLinearMap x)

namespace HomMalcevHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {H₁ : HomMalcevAlgebra R A} {H₂ : HomMalcevAlgebra R B} {H₃ : HomMalcevAlgebra R C}

/-- `FunLike` instance on `HomMalcevHom`. -/
instance instFunLike : FunLike (HomMalcevHom H₁ H₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomMalcevHom`. -/
instance instLinearMapClass : LinearMapClass (HomMalcevHom H₁ H₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem map_bracket (f : HomMalcevHom H₁ H₂) (x y : A) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) := f.map_bracket' x y

@[simp, grind =]
theorem map_twist (f : HomMalcevHom H₁ H₂) (x : A) :
    f (H₁.twist x) = H₂.twist (f x) := f.map_twist' x

/-- Canonical equivalence between `HomMalcevHom H₁ H₂` and upstream
`HomBracketHom H₁.toHomBracketAlgebra H₂.toHomBracketAlgebra`. -/
def equivHomBracketHom :
    HomMalcevHom H₁ H₂ ≃ HomBracketHom H₁.toHomBracketAlgebra H₂.toHomBracketAlgebra where
  toFun f :=
    { toLinearMap := f.toLinearMap
      map_twist' := f.map_twist'
      map_bracket' := f.map_bracket' }
  invFun g :=
    { toLinearMap := g.toLinearMap
      map_bracket' := g.map_bracket'
      map_twist' := g.map_twist' }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivHomBracketHom_apply (f : HomMalcevHom H₁ H₂) (x : A) :
    equivHomBracketHom f x = f x := rfl

/-- Identity `HomMalcevHom` on `H₁`. -/
def id (H₁ : HomMalcevAlgebra R A) : HomMalcevHom H₁ H₁ where
  toLinearMap := LinearMap.id
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

/-- Composition of `HomMalcevHom`s. -/
def comp (g : HomMalcevHom H₂ H₃) (f : HomMalcevHom H₁ H₂) : HomMalcevHom H₁ H₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x y := by change g (f (H₁.bracket x y)) = _; rw [f.map_bracket, g.map_bracket]; rfl
  map_twist' x := by change g (f (H₁.twist x)) = _; rw [f.map_twist, g.map_twist]; rfl

end HomMalcevHom

/-! ### 3. Representations, Adjoint, Dual, Semidirect Product, and $\mathcal{O}$-Operators -/

/-- A *representation* `(V, ρ, β)` of a Hom-Malcev algebra `H = (A, [-,-], α)` on an `R`-module
`V` with respect to `β : Module.End R V`. -/
@[ext]
structure HomMalcevRep {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
    (H : HomMalcevAlgebra R A) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- Action map `ρ : A →ₗ[R] Module.End R V`. -/
  ρ : A →ₗ[R] Module.End R V
  /-- Structure endomorphism `β : Module.End R V` on the representation module. -/
  β : Module.End R V
  /-- Equivariance `ρ(α(x)) ∘ β = β ∘ ρ(x)` for all `x : A`. -/
  comm_twist : ∀ x : A, (ρ (H.twist x)).comp β = β.comp (ρ x)
  /-- Representation Hom-Malcev identity on `Module.End R V`. -/
  map_bracket_bracket :
    ∀ x y z : A,
      (ρ (H.bracket (H.bracket x y) (H.twist z))).comp (β ^ 2) =
        (ρ (H.twist (H.twist x))).comp ((ρ (H.twist y)).comp (ρ z)) -
          (ρ (H.twist (H.twist z))).comp ((ρ (H.twist x)).comp (ρ y)) +
          (ρ (H.twist (H.twist y))).comp ((ρ (H.bracket z x)).comp β) -
          (ρ (H.twist (H.bracket y z))).comp ((ρ (H.twist x)).comp β)

namespace HomMalcevRep

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {H : HomMalcevAlgebra R A}

@[simp, grind =]
theorem comm_twist_apply (rep : HomMalcevRep H V) (x : A) (v : V) :
    rep.ρ (H.twist x) (rep.β v) = rep.β (rep.ρ x v) :=
  LinearMap.congr_fun (rep.comm_twist x) v

/-- Pointwise representation Hom-Malcev identity on `v : V`. -/
theorem map_bracket_bracket_apply (rep : HomMalcevRep H V) (x y z : A) (v : V) :
    rep.ρ (H.bracket (H.bracket x y) (H.twist z)) (rep.β (rep.β v)) =
      rep.ρ (H.twist (H.twist x)) (rep.ρ (H.twist y) (rep.ρ z v)) -
        rep.ρ (H.twist (H.twist z)) (rep.ρ (H.twist x) (rep.ρ y v)) +
        rep.ρ (H.twist (H.twist y)) (rep.ρ (H.bracket z x) (rep.β v)) -
        rep.ρ (H.twist (H.bracket y z)) (rep.ρ (H.twist x) (rep.β v)) := by
  have h := LinearMap.congr_fun (rep.map_bracket_bracket x y z) v
  simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply] using h

end HomMalcevRep

section AdjointRepresentations

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private lemma adjoint_sagle_step (H : HomMalcevAlgebra R A) (hm : H.IsMultiplicative)
    (X Y Z v : A) :
    H.bracket (H.bracket (H.bracket X Y) (H.twist Z)) (H.twist (H.twist v)) =
      H.bracket (H.twist (H.twist X)) (H.bracket (H.twist Y) (H.bracket Z v)) -
        H.bracket (H.twist (H.twist Z)) (H.bracket (H.twist X) (H.bracket Y v)) +
        H.bracket (H.twist (H.twist Y)) (H.bracket (H.bracket Z X) (H.twist v)) -
        H.bracket (H.twist (H.bracket Y Z)) (H.bracket (H.twist X) (H.twist v)) := by
  have hsag := H.bracket_twist_bracket Y X Z v
  rw [hm X v] at hsag
  have hk1 : H.bracket (H.twist (H.twist X)) (H.bracket (H.twist Y) (H.bracket Z v)) =
      H.bracket (H.bracket (H.bracket Z v) (H.twist Y)) (H.twist (H.twist X)) := by
    rw [H.bracket_skew (H.twist (H.twist X)) _, H.bracket_skew (H.twist Y) _]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hk2 : H.bracket (H.twist (H.twist Z)) (H.bracket (H.twist X) (H.bracket Y v)) =
      -H.bracket (H.bracket (H.bracket v Y) (H.twist X)) (H.twist (H.twist Z)) := by
    rw [H.bracket_skew (H.twist (H.twist Z)) _, H.bracket_skew (H.twist X) _, H.bracket_skew Y v]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hk3 : H.bracket (H.twist (H.twist Y)) (H.bracket (H.bracket Z X) (H.twist v)) =
      H.bracket (H.bracket (H.bracket X Z) (H.twist v)) (H.twist (H.twist Y)) := by
    rw [H.bracket_skew (H.twist (H.twist Y)) _, H.bracket_skew Z X]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hk4 : H.bracket (H.bracket (H.bracket X Y) (H.twist Z)) (H.twist (H.twist v)) =
      -H.bracket (H.bracket (H.bracket Y X) (H.twist Z)) (H.twist (H.twist v)) := by
    rw [H.bracket_skew X Y]; simp only [map_neg, LinearMap.neg_apply]
  rw [hk1, hk2, hk3, hk4, hsag]; abel

/-- **$\alpha^s$-adjoint representation (`s : ℕ`)**: for any multiplicative `HomMalcevAlgebra` `H`
and natural number `s`, `ad^s_x(y) = [α^s(x), y]` defines a `HomMalcevRep H A` with `β = α`. -/
def HomMalcevAlgebra.adjointPowNat (H : HomMalcevAlgebra R A) (hm : H.IsMultiplicative)
    (s : ℕ) : HomMalcevRep H A where
  ρ := H.bracket.comp (H.twistPow s)
  β := H.twist
  comm_twist x := by
    ext y
    change H.bracket (H.twistPow s (H.twist x)) (H.twist y) =
      H.twist (H.bracket (H.twistPow s x) y)
    rw [← H.twistPow_succ_apply', H.twistPow_succ_apply, hm]
  map_bracket_bracket x y z := by
    ext v
    simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply]
    have hc : ∀ u : A, H.twistPow s (H.twist u) = H.twist (H.twistPow s u) := fun u ↦ by
      rw [← H.twistPow_succ_apply', H.twistPow_succ_apply]
    simp only [hm.map_twistPow_bracket, hc]
    exact adjoint_sagle_step H hm (H.twistPow s x) (H.twistPow s y) (H.twistPow s z) v

/-- **Adjoint representation (`s = 0`)**: `ad_x(y) = [x, y]` on a multiplicative
`HomMalcevAlgebra` `H`. -/
def HomMalcevAlgebra.adjoint (H : HomMalcevAlgebra R A) (hm : H.IsMultiplicative) :
    HomMalcevRep H A :=
  H.adjointPowNat hm 0

@[simp, grind =]
theorem HomMalcevAlgebra.adjoint_ρ_apply (H : HomMalcevAlgebra R A) (hm : H.IsMultiplicative)
    (x y : A) : (H.adjoint hm).ρ x y = H.bracket x y := rfl

@[simp, grind =]
theorem HomMalcevAlgebra.adjoint_β (H : HomMalcevAlgebra R A) (hm : H.IsMultiplicative) :
    (H.adjoint hm).β = H.twist := rfl

/-- The untwisted adjoint map `x ↦ [x, -]` with `β = α` satisfies the representation
twist-commutation law `ρ(α(x)) ∘ α = α ∘ ρ(x)` if and only if `H` is multiplicative. -/
theorem HomMalcevAlgebra.adjoint_comm_twist_iff_isMultiplicative (H : HomMalcevAlgebra R A) :
    (∀ x : A, (H.bracket (H.twist x)).comp H.twist = H.twist.comp (H.bracket x)) ↔
      H.IsMultiplicative :=
  ⟨fun hc x y ↦ (LinearMap.congr_fun (hc x) y).symm,
    fun hm x ↦ LinearMap.ext fun y ↦ (hm x y).symm⟩

/-- **$\alpha^s$-adjoint representation (`s : ℤ`)**: for any multiplicative
`RegularHomMalcevAlgebra` `H` and integer `s : ℤ`, `ad^s_x(y) = [α^s(x), y]` defines a
`HomMalcevRep H.toHomMalcevAlgebra A` with `β = α`. -/
def RegularHomMalcevAlgebra.adjointPowInt (H : RegularHomMalcevAlgebra R A)
    (hm : H.IsMultiplicative) (s : ℤ) : HomMalcevRep H.toHomMalcevAlgebra A where
  ρ := H.bracket.comp (H.twistZPow s).toLinearMap
  β := H.twistEquiv.toLinearMap
  comm_twist x := by
    ext y
    change H.bracket (H.twistZPow s (H.twistEquiv x)) (H.twistEquiv y) =
      H.twistEquiv (H.bracket (H.twistZPow s x) y)
    have hcomm : H.twistZPow s (H.twistEquiv x) = H.twistEquiv (H.twistZPow s x) := by
      change ((H.twistEquiv ^ s) * H.twistEquiv) x = (H.twistEquiv * (H.twistEquiv ^ s)) x
      rw [← zpow_add_one, ← zpow_one_add, add_comm]
    rw [hcomm]; exact (hm (H.twistZPow s x) y).symm
  map_bracket_bracket x y z := by
    ext v
    simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearEquiv.coe_coe]
    have hc : ∀ u : A, H.twistZPow s (H.twistEquiv u) = H.twistEquiv (H.twistZPow s u) := by
      intro u
      change ((H.twistEquiv ^ s) * H.twistEquiv) u = (H.twistEquiv * (H.twistEquiv ^ s)) u
      rw [← zpow_add_one, ← zpow_one_add, add_comm]
    have hmZ : ∀ u w : A,
        H.twistZPow s (H.toHomMalcevAlgebra.bracket u w) =
          H.toHomMalcevAlgebra.bracket (H.twistZPow s u) (H.twistZPow s w) :=
      H.map_twistZPow_bracket hm s
    have hcT : ∀ u : A,
        H.twistZPow s (H.toHomMalcevAlgebra.twist u) =
          H.toHomMalcevAlgebra.twist (H.twistZPow s u) := hc
    simp only [hmZ, hcT]
    exact adjoint_sagle_step H.toHomMalcevAlgebra hm (H.twistZPow s x) (H.twistZPow s y)
      (H.twistZPow s z) v

end AdjointRepresentations

section DualRepresentation

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Negative dual transpose `f^* : Module.End R (Module.Dual R V)` defined by
`⟨negDualMap f ξ, a⟩ = -⟨ξ, f a⟩`, matching the contragredient sign convention in Sections 2–3. -/
def negDualMap (f : Module.End R V) : Module.End R (Module.Dual R V) :=
  -(Module.Dual.transpose (R := R) f)

@[simp, grind =]
theorem negDualMap_apply (f : Module.End R V) (ξ : Module.Dual R V) (a : V) :
    negDualMap f ξ a = -ξ (f a) := rfl

/-- Action `ρ^⋆ : A →ₗ[R] Module.End R (Module.Dual R V)` of the dual representation with respect
to an invertible module twist `βEquiv : V ≃ₗ[R] V`, defined by
`ρ^⋆(x)(ξ) = ρ^*(α(x))(((β⁻¹)^2)^*(ξ))`. -/
def HomMalcevRep.dualAction {H : HomMalcevAlgebra R A} (rep : HomMalcevRep H V)
    (βEquiv : V ≃ₗ[R] V) : A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x :=
    (negDualMap (rep.ρ (H.twist x))).comp
      (Module.Dual.transpose (R := R) ((βEquiv.symm ^ 2).toLinearMap))
  map_add' x y := by ext ξ a; simp [negDualMap]; abel
  map_smul' r x := by ext ξ a; simp [negDualMap]

/-- Key conjugated evaluation identity `ρ^⋆(x)(ξ)(a) = -ξ(β⁻¹(ρ(x)(β⁻¹(a))))` deduced from
`rep.comm_twist`. -/
theorem HomMalcevRep.dualAction_apply {H : HomMalcevAlgebra R A} (rep : HomMalcevRep H V)
    (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap) (x : A)
    (ξ : Module.Dual R V) (a : V) :
    rep.dualAction βEquiv x ξ a = -ξ (βEquiv.symm (rep.ρ x (βEquiv.symm a))) := by
  have hc : rep.ρ (H.twist x) a = βEquiv (rep.ρ x (βEquiv.symm a)) := by
    have h0 := rep.comm_twist_apply x (βEquiv.symm a)
    rw [hβ] at h0; simpa only [LinearEquiv.coe_coe, βEquiv.apply_symm_apply] using h0
  change -ξ (((βEquiv.symm ^ 2) : V ≃ₗ[R] V) (rep.ρ (H.twist x) a)) = _
  rw [sq, mul_apply_eq_comp, hc, βEquiv.symm_apply_apply]

/-- **Dual representation on `Module.Dual R V`**: for any Hom-Malcev algebra `H` and representation
`rep : HomMalcevRep H V` whose twist `rep.β` is realized by `βEquiv : V ≃ₗ[R] V`,
`(V^*, ρ^⋆, (β⁻¹)^*)` is a `HomMalcevRep H (Module.Dual R V)`. -/
def HomMalcevRep.dual {H : HomMalcevAlgebra R A} (rep : HomMalcevRep H V)
    (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap) :
    HomMalcevRep H (Module.Dual R V) where
  ρ := rep.dualAction βEquiv
  β := Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap
  comm_twist x := by
    ext ξ a
    have hc : βEquiv.symm (rep.ρ (H.twist x) (βEquiv.symm a)) =
        rep.ρ x (βEquiv.symm (βEquiv.symm a)) := by
      apply βEquiv.injective; rw [βEquiv.apply_symm_apply]
      have h0 := rep.comm_twist_apply x (βEquiv.symm (βEquiv.symm a))
      rw [hβ] at h0; simpa only [LinearEquiv.coe_coe, βEquiv.apply_symm_apply] using h0
    simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearEquiv.coe_coe,
      rep.dualAction_apply βEquiv hβ, hc]
  map_bracket_bracket x y z := by
    ext ξ a
    have htw : ∀ (u : A) (v : V), rep.ρ (H.twist u) (βEquiv v) = βEquiv (rep.ρ u v) := by
      intro u v; have h0 := rep.comm_twist_apply u v; rw [hβ] at h0; exact h0
    have hp : ∀ (u : A) (v : V),
        rep.ρ u (βEquiv.symm v) = βEquiv.symm (rep.ρ (H.twist u) v) := by
      intro u v; apply βEquiv.injective
      rw [βEquiv.apply_symm_apply, ← htw u (βEquiv.symm v), βEquiv.apply_symm_apply]
    let b3 : V →ₗ[R] V := (βEquiv.symm ^ 3).toLinearMap
    have hb3_apply : ∀ v : V, b3 v = βEquiv.symm (βEquiv.symm (βEquiv.symm v)) := by
      intro v; change ((βEquiv.symm ^ 3) : V ≃ₗ[R] V) v = _
      rw [pow_succ, sq, mul_apply_eq_comp, mul_apply_eq_comp]
    let w := b3 a
    have hw : βEquiv.symm a = βEquiv (βEquiv w) := by simp [w, hb3_apply]
    have hLHS : ((rep.dualAction βEquiv (H.bracket (H.bracket x y) (H.twist z))).comp
        ((Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap) ^ 2)) ξ a =
        -ξ (b3 (rep.ρ (H.bracket (H.bracket x y) (H.twist z)) (rep.β (rep.β w)))) := by
      simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, Module.Dual.transpose_apply,
        LinearEquiv.coe_coe, rep.dualAction_apply βEquiv hβ]
      rw [hβ]; simp only [LinearEquiv.coe_coe, w, hb3_apply, βEquiv.apply_symm_apply]
    have htriple : ∀ p q r : A,
        ((rep.dualAction βEquiv (H.twist (H.twist p))).comp
          ((rep.dualAction βEquiv (H.twist q)).comp (rep.dualAction βEquiv r))) ξ a =
          -ξ (b3 (rep.ρ (H.twist (H.twist r)) (rep.ρ (H.twist q) (rep.ρ p w)))) := by
      intro p q r
      simp only [LinearMap.comp_apply, rep.dualAction_apply βEquiv hβ, neg_neg]
      congr 2
      rw [hw, htw (H.twist p), htw p, βEquiv.symm_apply_apply, βEquiv.symm_apply_apply,
        hp r, hp (H.twist r), hb3_apply]
    have hT3 : ((rep.dualAction βEquiv (H.twist (H.twist y))).comp
        ((rep.dualAction βEquiv (H.bracket z x)).comp
          (Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap))) ξ a =
        ξ (b3 (rep.ρ (H.twist (H.bracket z x)) (rep.ρ (H.twist y) (rep.β w)))) := by
      simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearEquiv.coe_coe,
        rep.dualAction_apply βEquiv hβ, neg_neg]
      congr 1
      rw [hw, htw (H.twist y), htw y, βEquiv.symm_apply_apply, βEquiv.symm_apply_apply]
      have hyw : rep.ρ y w = βEquiv.symm (rep.ρ (H.twist y) (rep.β w)) := by
        rw [hβ, LinearEquiv.coe_coe, htw y w, βEquiv.symm_apply_apply]
      rw [hyw, hp (H.bracket z x), hb3_apply]
    have hT4 : ((rep.dualAction βEquiv (H.twist (H.bracket y z))).comp
        ((rep.dualAction βEquiv (H.twist x)).comp
          (Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap))) ξ a =
        ξ (b3 (rep.ρ (H.twist (H.twist x)) (rep.ρ (H.bracket y z) (rep.β w)))) := by
      simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearEquiv.coe_coe,
        rep.dualAction_apply βEquiv hβ, neg_neg]
      congr 1
      rw [hw, htw (H.bracket y z), βEquiv.symm_apply_apply, hp (H.twist x),
        ← hb3_apply, hβ]
      rfl
    have hV := rep.map_bracket_bracket_apply y x z w
    rw [H.bracket_skew y x, H.bracket_skew z y, H.bracket_skew x z] at hV
    simp only [map_neg, LinearMap.neg_apply] at hV
    have hV' : rep.ρ (H.bracket (H.bracket x y) (H.twist z)) (rep.β (rep.β w)) =
        rep.ρ (H.twist (H.twist z)) (rep.ρ (H.twist y) (rep.ρ x w)) -
          rep.ρ (H.twist (H.twist y)) (rep.ρ (H.twist x) (rep.ρ z w)) -
          rep.ρ (H.twist (H.bracket z x)) (rep.ρ (H.twist y) (rep.β w)) +
          rep.ρ (H.twist (H.twist x)) (rep.ρ (H.bracket y z) (rep.β w)) := by
      have hneg := congrArg Neg.neg hV; rw [neg_neg] at hneg; rw [hneg]; abel
    change ((rep.dualAction βEquiv (H.bracket (H.bracket x y) (H.twist z))).comp
        ((Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap) ^ 2)) ξ a =
      _ - _ + _ - _
    rw [hLHS, htriple x y z, htriple z x y, hT3, hT4, hV']
    simp only [map_sub, map_add]; abel

/-- **Dual representation on a regular Hom-Malcev algebra**: specializes `HomMalcevRep.dual` to
`H : RegularHomMalcevAlgebra R A` and proves `⟨ρ^⋆(x)(ξ), a⟩ = -⟨ξ, ρ(α⁻¹(x))(β⁻²(a))⟩`. -/
def RegularHomMalcevAlgebra.dualHomMalcevRep (H : RegularHomMalcevAlgebra R A)
    (rep : HomMalcevRep H.toHomMalcevAlgebra V) (βEquiv : V ≃ₗ[R] V)
    (hβ : rep.β = βEquiv.toLinearMap) :
    HomMalcevRep H.toHomMalcevAlgebra (Module.Dual R V) :=
  rep.dual βEquiv hβ

/-- Pairing identity `ρ^⋆(x)(ξ)(a) = -ξ(ρ(α⁻¹(x))(β⁻²(a)))` on a `RegularHomMalcevAlgebra`. -/
theorem RegularHomMalcevAlgebra.dualHomMalcevRep_apply_symm (H : RegularHomMalcevAlgebra R A)
    (rep : HomMalcevRep H.toHomMalcevAlgebra V) (βEquiv : V ≃ₗ[R] V)
    (hβ : rep.β = βEquiv.toLinearMap) (x : A) (ξ : Module.Dual R V) (a : V) :
    (H.dualHomMalcevRep rep βEquiv hβ).ρ x ξ a =
      -ξ (rep.ρ (H.twistEquiv.symm x) ((βEquiv.symm ^ 2) a)) := by
  change rep.dualAction βEquiv x ξ a = _; rw [rep.dualAction_apply βEquiv hβ]; congr 2
  apply βEquiv.injective; rw [βEquiv.apply_symm_apply]
  have h0 := rep.comm_twist_apply (H.twistEquiv.symm x) (βEquiv.symm (βEquiv.symm a))
  change (rep.ρ (H.twistEquiv (H.twistEquiv.symm x))) (rep.β (βEquiv.symm (βEquiv.symm a))) =
    rep.β ((rep.ρ (H.twistEquiv.symm x)) (βEquiv.symm (βEquiv.symm a))) at h0
  rw [hβ, H.twistEquiv.apply_symm_apply, LinearEquiv.coe_coe, βEquiv.apply_symm_apply] at h0
  rw [sq, mul_apply_eq_comp]; exact h0

end DualRepresentation

section SemidirectAndOOperators

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Semidirect `HomBracketAlgebra` `(A × V, [-,-]_ρ, α × β)` defined by the cross-action bracket
`[(x, a), (y, b)]_ρ = ([x, y], ρ(x) b - ρ(y) a)` and direct-sum twist `(α(x), β(a))`. -/
def semidirectHomBracketAlgebra (H : HomMalcevAlgebra R A) (ρ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) : HomBracketAlgebra R (A × V) where
  bracket :=
    { toFun p :=
        { toFun q := (H.bracket p.1 q.1, ρ p.1 q.2 - ρ q.1 p.2)
          map_add' q₁ q₂ := by
            apply Prod.ext
            · simp
            · change ρ p.1 (q₁.2 + q₂.2) - ρ (q₁.1 + q₂.1) p.2 =
                (ρ p.1 q₁.2 - ρ q₁.1 p.2) + (ρ p.1 q₂.2 - ρ q₂.1 p.2)
              simp only [map_add, LinearMap.add_apply]; abel
          map_smul' r q := by
            apply Prod.ext
            · simp
            · change ρ p.1 (r • q.2) - ρ (r • q.1) p.2 = r • (ρ p.1 q.2 - ρ q.1 p.2)
              simp only [map_smul, LinearMap.smul_apply, smul_sub] }
      map_add' p₁ p₂ := by
        apply LinearMap.ext; intro q; apply Prod.ext
        · simp
        · change ρ (p₁.1 + p₂.1) q.2 - ρ q.1 (p₁.2 + p₂.2) =
            (ρ p₁.1 q.2 - ρ q.1 p₁.2) + (ρ p₂.1 q.2 - ρ q.1 p₂.2)
          simp only [map_add, LinearMap.add_apply]; abel
      map_smul' r p := by
        apply LinearMap.ext; intro q; apply Prod.ext
        · simp
        · change ρ (r • p.1) q.2 - ρ q.1 (r • p.2) = r • (ρ p.1 q.2 - ρ q.1 p.2)
          simp only [map_smul, LinearMap.smul_apply, smul_sub] }
  twist := H.twist.prodMap β
  bracket_self p := by ext <;> simp

@[simp, grind =]
theorem semidirectHomBracketAlgebra_bracket (H : HomMalcevAlgebra R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (p q : A × V) :
    (semidirectHomBracketAlgebra H ρ β).bracket p q =
      (H.bracket p.1 q.1, ρ p.1 q.2 - ρ q.1 p.2) := rfl

@[simp, grind =]
theorem semidirectHomBracketAlgebra_twist (H : HomMalcevAlgebra R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (p : A × V) :
    (semidirectHomBracketAlgebra H ρ β).twist p = (H.twist p.1, β p.2) := rfl

private def repDefect (H : HomMalcevAlgebra R A) (ρ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (x y z : A) (v : V) : V :=
  ρ (H.bracket (H.bracket x y) (H.twist z)) (β (β v)) -
    (ρ (H.twist (H.twist x)) (ρ (H.twist y) (ρ z v)) -
      ρ (H.twist (H.twist z)) (ρ (H.twist x) (ρ y v)) +
      ρ (H.twist (H.twist y)) (ρ (H.bracket z x) (β v)) -
      ρ (H.twist (H.bracket y z)) (ρ (H.twist x) (β v)))

private lemma semidirect_homSagleDefect_snd (H : HomMalcevAlgebra R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (hc : ∀ x : A, (ρ (H.twist x)).comp β = β.comp (ρ x)) (p q r s : A × V) :
    (homSagleDefect (semidirectHomBracketAlgebra H ρ β) p q r s).2 =
      repDefect H ρ β r.1 q.1 s.1 p.2 + repDefect H ρ β s.1 r.1 p.1 q.2 +
        repDefect H ρ β p.1 s.1 q.1 r.2 + repDefect H ρ β q.1 p.1 r.1 s.2 := by
  have hc' : ∀ (x : A) (v : V), β (ρ x v) = ρ (H.twist x) (β v) :=
    fun x v ↦ (LinearMap.congr_fun (hc x) v).symm
  simp only [homSagleDefect_def, semidirectHomBracketAlgebra_bracket,
    semidirectHomBracketAlgebra_twist, Prod.snd_sub, Prod.snd_add, map_sub, hc', repDefect]
  rw [H.bracket_skew p.1 r.1, H.bracket_skew q.1 s.1, H.bracket_skew p.1 q.1,
    H.bracket_skew q.1 r.1, H.bracket_skew r.1 s.1, H.bracket_skew p.1 s.1]
  simp only [map_neg, LinearMap.neg_apply]; abel

/-- **Semidirect product characterization**: for a Hom-Malcev algebra `H = (A, [-,-], α)` and
linear maps `ρ : A →ₗ[R] Module.End R V` and `β : Module.End R V` satisfying `ρ(α(x)) ∘ β =
β ∘ ρ(x)`, the semidirect product `(A × V, [-,-]_ρ, α × β)` satisfies the Hom-Malcev identity if
and only if `(V, ρ, β)` satisfies the Hom-Malcev representation identity. -/
theorem isHomMalcevRep_iff_semidirect (H : HomMalcevAlgebra R A) (ρ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hc : ∀ x : A, (ρ (H.twist x)).comp β = β.comp (ρ x)) :
    (∀ x y z : A,
      (ρ (H.bracket (H.bracket x y) (H.twist z))).comp (β ^ 2) =
        (ρ (H.twist (H.twist x))).comp ((ρ (H.twist y)).comp (ρ z)) -
          (ρ (H.twist (H.twist z))).comp ((ρ (H.twist x)).comp (ρ y)) +
          (ρ (H.twist (H.twist y))).comp ((ρ (H.bracket z x)).comp β) -
          (ρ (H.twist (H.bracket y z))).comp ((ρ (H.twist x)).comp β)) ↔
      SatisfiesHomMalcevSagle (semidirectHomBracketAlgebra H ρ β) := by
  rw [satisfiesHomMalcevSagle_iff_defect]
  constructor
  · intro hrep p q r s
    have hd : ∀ x y z : A, ∀ v : V, repDefect H ρ β x y z v = 0 := by
      intro x y z v
      have hv := LinearMap.congr_fun (hrep x y z) v
      simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.add_apply] at hv
      exact sub_eq_zero.mpr hv
    ext
    · exact sub_eq_zero.mpr (H.hom_malcev p.1 q.1 r.1 s.1)
    · rw [semidirect_homSagleDefect_snd H ρ β hc, hd, hd, hd, hd]; simp
  · intro hsag x y z
    ext v
    have h0 := congrArg Prod.snd (hsag (y, 0) (x, 0) (z, 0) (0, v))
    rw [semidirect_homSagleDefect_snd H ρ β hc] at h0
    simp only [repDefect, map_zero, sub_zero, add_zero, zero_add] at h0
    simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply] using eq_of_sub_eq_zero h0

/-- **Semidirect product Hom-Malcev algebra** `A ⋉_ρ V` associated to `rep : HomMalcevRep H V`. -/
def HomMalcevRep.semidirectHomMalcevAlgebra {H : HomMalcevAlgebra R A}
    (rep : HomMalcevRep H V) : HomMalcevAlgebra R (A × V) where
  toHomBracketAlgebra := semidirectHomBracketAlgebra H rep.ρ rep.β
  hom_malcev :=
    (isHomMalcevRep_iff_semidirect H rep.ρ rep.β rep.comm_twist).mp rep.map_bracket_bracket

/-- Multiplicativity of `semidirectHomMalcevAlgebra` when `H` is multiplicative. -/
theorem HomMalcevRep.isMultiplicative_semidirect {H : HomMalcevAlgebra R A}
    (rep : HomMalcevRep H V) (hm : H.IsMultiplicative) :
    rep.semidirectHomMalcevAlgebra.IsMultiplicative := fun p q ↦ by
  ext
  · exact hm p.1 q.1
  · simp [HomMalcevRep.semidirectHomMalcevAlgebra, map_sub]

/-- Predicate asserting that `T : V →ₗ[R] A` is an $\mathcal{O}$-operator on `H` associated to
`rep : HomMalcevRep H V`: `α ∘ T = T ∘ β` and `[T a, T b] = T (ρ(T a) b - ρ(T b) a)`. -/
def IsHomMalcevOOperator {H : HomMalcevAlgebra R A} (rep : HomMalcevRep H V)
    (T : V →ₗ[R] A) : Prop :=
  H.twist.comp T = T.comp rep.β ∧
    ∀ a b : V, H.bracket (T a) (T b) = T (rep.ρ (T a) b - rep.ρ (T b) a)

/-- Bundled $\mathcal{O}$-operator `T : V →ₗ[R] A` associated to `rep : HomMalcevRep H V`. -/
@[ext]
structure HomMalcevOOperator {H : HomMalcevAlgebra R A} (rep : HomMalcevRep H V) where
  /-- Underlying `R`-linear map `V →ₗ[R] A`. -/
  toLinearMap : V →ₗ[R] A
  /-- Twist intertwining `α ∘ T = T ∘ β`. -/
  comm_twist : H.twist.comp toLinearMap = toLinearMap.comp rep.β
  /-- $\mathcal{O}$-operator bracket identity `[T a, T b] = T (ρ(T a) b - ρ(T b) a)`. -/
  map_bracket_eq :
    ∀ a b : V, H.bracket (toLinearMap a) (toLinearMap b) =
      toLinearMap (rep.ρ (toLinearMap a) b - rep.ρ (toLinearMap b) a)

namespace HomMalcevOOperator

variable {H : HomMalcevAlgebra R A} {rep : HomMalcevRep H V}

/-- `FunLike` instance on `HomMalcevOOperator`. -/
instance instFunLike : FunLike (HomMalcevOOperator rep) V A where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by ext v; exact congrFun h v

@[simp, grind =]
theorem twist_apply (T : HomMalcevOOperator rep) (v : V) :
    H.twist (T v) = T (rep.β v) :=
  LinearMap.congr_fun T.comm_twist v

/-- Every bundled `HomMalcevOOperator` satisfies `IsHomMalcevOOperator`. -/
theorem isHomMalcevOOperator (T : HomMalcevOOperator rep) :
    IsHomMalcevOOperator rep T.toLinearMap :=
  ⟨T.comm_twist, T.map_bracket_eq⟩

end HomMalcevOOperator

/-- Predicate asserting that `R_op : A →ₗ[R] A` is a Rota-Baxter operator of weight `0` on `H`:
`R_op ∘ α = α ∘ R_op` and `[R_op x, R_op y] = R_op ([R_op x, y] + [x, R_op y])`. -/
def IsHomMalcevRotaBaxter (H : HomMalcevAlgebra R A) (R_op : A →ₗ[R] A) : Prop :=
  R_op.comp H.twist = H.twist.comp R_op ∧
    ∀ x y : A, H.bracket (R_op x) (R_op y) =
      R_op (H.bracket (R_op x) y + H.bracket x (R_op y))

/-- Bundled Rota-Baxter operator of weight `0` on a `HomMalcevAlgebra` `H`. -/
@[ext]
structure HomMalcevRotaBaxter (H : HomMalcevAlgebra R A) where
  /-- Underlying `R`-linear operator `A →ₗ[R] A`. -/
  toLinearMap : A →ₗ[R] A
  /-- Commutation `R_op ∘ α = α ∘ R_op`. -/
  comm_twist : toLinearMap.comp H.twist = H.twist.comp toLinearMap
  /-- Weight-zero Rota-Baxter identity `[R_op x, R_op y] = R_op ([R_op x, y] + [x, R_op y])`. -/
  rota_baxter :
    ∀ x y : A, H.bracket (toLinearMap x) (toLinearMap y) =
      toLinearMap (H.bracket (toLinearMap x) y + H.bracket x (toLinearMap y))

/-- **Characterization of Rota-Baxter operators as adjoint $\mathcal{O}$-operators**: on any
multiplicative `HomMalcevAlgebra`, `R_op` is a weight-zero Rota-Baxter operator if and only if it
is an $\mathcal{O}$-operator associated to the adjoint representation `H.adjoint hm`. -/
theorem isHomMalcevRotaBaxter_iff_oOperator_adjoint {H : HomMalcevAlgebra R A}
    (hm : H.IsMultiplicative) (R_op : A →ₗ[R] A) :
    IsHomMalcevRotaBaxter H R_op ↔ IsHomMalcevOOperator (H.adjoint hm) R_op := by
  simp only [IsHomMalcevRotaBaxter, IsHomMalcevOOperator, HomMalcevAlgebra.adjoint_β,
    HomMalcevAlgebra.adjoint_ρ_apply]
  refine ⟨fun ⟨hc, hrb⟩ ↦ ⟨hc.symm, fun x y ↦ ?_⟩, fun ⟨hc, ho⟩ ↦ ⟨hc.symm, fun x y ↦ ?_⟩⟩
  · rw [H.bracket_skew (R_op y) x, sub_neg_eq_add, hrb]
  · rw [ho, H.bracket_skew (R_op y) x, sub_neg_eq_add]

end SemidirectAndOOperators

/-! ### 4. Hom-Pre-Malcev Algebras, Sub-Adjacent Algebras, and Construction Theorems -/

/-- A *Hom-pre-Malcev algebra* `(A, ·, α)` over a commutative ring `R`: an `R`-module equipped
with an `R`-bilinear product `mul` and linear twist `twist` satisfying the 5-term Hom-pre-Malcev
identity in terms of the commutator `[x, y] = x · y - y · x`. -/
@[ext]
structure HomPreMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- The `R`-bilinear Hom-pre-Malcev multiplication `· : A →ₗ[R] A →ₗ[R] A`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The `R`-linear twisting endomorphism `α : A →ₗ[R] A`. -/
  twist : A →ₗ[R] A
  /-- Defining 5-term Hom-pre-Malcev identity on `x, y, z, t : A`. -/
  hom_pre_malcev :
    ∀ x y z t : A,
      mul (twist (mul y z - mul z y)) (twist (mul x t)) +
        mul (mul (mul x y - mul y x) (twist z) - mul (twist z) (mul x y - mul y x))
          (twist (twist t)) +
        mul (twist (twist y)) (mul (mul x z - mul z x) (twist t)) -
        mul (twist (twist x)) (mul (twist y) (mul z t)) +
        mul (twist (twist z)) (mul (twist x) (mul y t)) = 0

namespace HomPreMalcevAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Commutator `[x, y] = x · y - y · x` of a `HomPreMalcevAlgebra`. -/
def commutator (P : HomPreMalcevAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  P.mul - P.mul.flip

@[simp, grind =]
theorem commutator_apply (P : HomPreMalcevAlgebra R A) (x y : A) :
    P.commutator x y = P.mul x y - P.mul y x := rfl

/-- The `n`-th iterate `α^n` of the twisting map of a `HomPreMalcevAlgebra`. -/
def twistPow (P : HomPreMalcevAlgebra R A) (n : ℕ) : Module.End R A := P.twist ^ n

/-- Multiplicativity predicate `∀ x y, α(x · y) = α(x) · α(y)` on a `HomPreMalcevAlgebra`. -/
def IsMultiplicative (P : HomPreMalcevAlgebra R A) : Prop :=
  ∀ x y : A, P.twist (P.mul x y) = P.mul (P.twist x) (P.twist y)

/-- Regularity predicate `Function.Bijective P.twist` on a `HomPreMalcevAlgebra`. -/
def IsRegular (P : HomPreMalcevAlgebra R A) : Prop := Function.Bijective P.twist

/-- Ten-term expanded Hom-pre-Malcev expression `HPM(x, y, z, t)`. -/
def hpmDefect (mul : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A) (x y z t : A) : A :=
  mul (twist (mul y z)) (twist (mul x t)) - mul (twist (mul z y)) (twist (mul x t)) +
    mul (mul (mul x y) (twist z)) (twist (twist t)) -
    mul (mul (mul y x) (twist z)) (twist (twist t)) -
    mul (mul (twist z) (mul x y)) (twist (twist t)) +
    mul (mul (twist z) (mul y x)) (twist (twist t)) +
    mul (twist (twist y)) (mul (mul x z) (twist t)) -
    mul (twist (twist y)) (mul (mul z x) (twist t)) -
    mul (twist (twist x)) (mul (twist y) (mul z t)) +
    mul (twist (twist z)) (mul (twist x) (mul y t))

/-- Equivalence between the 5-term commutator Hom-pre-Malcev identity and `hpmDefect = 0`. -/
theorem hom_pre_malcev_iff_hpmDefect_eq_zero (mul : A →ₗ[R] A →ₗ[R] A) (twist : A →ₗ[R] A)
    (x y z t : A) :
    mul (twist (mul y z - mul z y)) (twist (mul x t)) +
        mul (mul (mul x y - mul y x) (twist z) - mul (twist z) (mul x y - mul y x))
          (twist (twist t)) +
        mul (twist (twist y)) (mul (mul x z - mul z x) (twist t)) -
        mul (twist (twist x)) (mul (twist y) (mul z t)) +
        mul (twist (twist z)) (mul (twist x) (mul y t)) = 0 ↔
      hpmDefect mul twist x y z t = 0 :=
  Eq.to_iff <| congrArg (· = 0) (by simp only [hpmDefect, map_sub, LinearMap.sub_apply]; abel)

private def hpmExpr (P : HomPreMalcevAlgebra R A) (x y z t : A) : A :=
  P.mul (P.twist (P.mul y z - P.mul z y)) (P.twist (P.mul x t)) +
    P.mul (P.mul (P.mul x y - P.mul y x) (P.twist z) -
        P.mul (P.twist z) (P.mul x y - P.mul y x)) (P.twist (P.twist t)) +
    P.mul (P.twist (P.twist y)) (P.mul (P.mul x z - P.mul z x) (P.twist t)) -
    P.mul (P.twist (P.twist x)) (P.mul (P.twist y) (P.mul z t)) +
    P.mul (P.twist (P.twist z)) (P.mul (P.twist x) (P.mul y t))

/-- **Sub-adjacent Hom-Malcev algebra $A^C$**: every `HomPreMalcevAlgebra` `(A, ·, α)` induces a
`HomMalcevAlgebra` `(A, [x, y] = x · y - y · x, α)` without requiring multiplicativity. -/
def subAdjacent (P : HomPreMalcevAlgebra R A) : HomMalcevAlgebra R A where
  bracket := P.commutator
  twist := P.twist
  bracket_self x := sub_self (P.mul x x)
  hom_malcev x y z t := eq_of_sub_eq_zero <| by
    have hcomb :
        P.commutator (P.twist (P.commutator x z)) (P.twist (P.commutator y t)) -
          (P.commutator (P.commutator (P.commutator x y) (P.twist z)) (P.twist (P.twist t)) +
            P.commutator (P.commutator (P.commutator y z) (P.twist t)) (P.twist (P.twist x)) +
            P.commutator (P.commutator (P.commutator z t) (P.twist x)) (P.twist (P.twist y)) +
            P.commutator (P.commutator (P.commutator t x) (P.twist y)) (P.twist (P.twist z))) =
          -P.hpmExpr x z t y + P.hpmExpr x t y z - P.hpmExpr x t z y + P.hpmExpr y x z t -
            P.hpmExpr z x t y + P.hpmExpr z y t x - P.hpmExpr z t x y - P.hpmExpr t x z y := by
      simp only [commutator_apply, hpmExpr, map_sub, LinearMap.sub_apply]; abel
    rw [hcomb]; simp only [hpmExpr, P.hom_pre_malcev, neg_zero, add_zero, sub_zero]

@[simp, grind =]
theorem subAdjacent_bracket_apply (P : HomPreMalcevAlgebra R A) (x y : A) :
    P.subAdjacent.bracket x y = P.mul x y - P.mul y x := rfl

@[simp, grind =]
theorem subAdjacent_twist (P : HomPreMalcevAlgebra R A) :
    P.subAdjacent.twist = P.twist := rfl

/-- If `P` is a multiplicative `HomPreMalcevAlgebra`, then its sub-adjacent `HomMalcevAlgebra`
`P.subAdjacent` is also multiplicative. -/
theorem isMultiplicative_subAdjacent {P : HomPreMalcevAlgebra R A} (hm : P.IsMultiplicative) :
    P.subAdjacent.IsMultiplicative := fun x y ↦ by
  simp only [subAdjacent_bracket_apply, subAdjacent_twist, map_sub, hm _ _]

end HomPreMalcevAlgebra

/-- A *regular Hom-pre-Malcev algebra* over `R` equipped with a bundled `R`-linear equivalence
`twistEquiv : A ≃ₗ[R] A`. -/
@[ext]
structure RegularHomPreMalcevAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] where
  /-- The `R`-bilinear Hom-pre-Malcev multiplication. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The invertible twisting linear equivalence `α : A ≃ₗ[R] A`. -/
  twistEquiv : A ≃ₗ[R] A
  /-- The 5-term Hom-pre-Malcev identity with respect to `twistEquiv`. -/
  hom_pre_malcev :
    ∀ x y z t : A,
      mul (twistEquiv (mul y z - mul z y)) (twistEquiv (mul x t)) +
        mul (mul (mul x y - mul y x) (twistEquiv z) - mul (twistEquiv z) (mul x y - mul y x))
          (twistEquiv (twistEquiv t)) +
        mul (twistEquiv (twistEquiv y)) (mul (mul x z - mul z x) (twistEquiv t)) -
        mul (twistEquiv (twistEquiv x)) (mul (twistEquiv y) (mul z t)) +
        mul (twistEquiv (twistEquiv z)) (mul (twistEquiv x) (mul y t)) = 0

namespace RegularHomPreMalcevAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying `HomPreMalcevAlgebra` of a `RegularHomPreMalcevAlgebra`. -/
def toHomPreMalcevAlgebra (P : RegularHomPreMalcevAlgebra R A) : HomPreMalcevAlgebra R A where
  mul := P.mul
  twist := P.twistEquiv.toLinearMap
  hom_pre_malcev := P.hom_pre_malcev

/-- Sub-adjacent `RegularHomMalcevAlgebra` of a `RegularHomPreMalcevAlgebra`. -/
def subAdjacentRegular (P : RegularHomPreMalcevAlgebra R A) : RegularHomMalcevAlgebra R A where
  bracket := P.toHomPreMalcevAlgebra.commutator
  twistEquiv := P.twistEquiv
  bracket_self x := sub_self (P.mul x x)
  hom_malcev := P.toHomPreMalcevAlgebra.subAdjacent.hom_malcev

end RegularHomPreMalcevAlgebra

/-- Bundled morphism of Hom-pre-Malcev algebras `f : (A, ·, α) → (B, ·', α')`. -/
@[ext]
structure HomPreMalcevHom {R : Type u} {A : Type v} {B : Type w} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (P₁ : HomPreMalcevAlgebra R A)
    (P₂ : HomPreMalcevAlgebra R B) where
  /-- Underlying `R`-linear map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- Product preservation `f(x · y) = f(x) ·' f(y)`. -/
  map_mul' : ∀ x y : A, toLinearMap (P₁.mul x y) = P₂.mul (toLinearMap x) (toLinearMap y)
  /-- Twist commutation `f(α(x)) = α'(f(x))`. -/
  map_twist' : ∀ x : A, toLinearMap (P₁.twist x) = P₂.twist (toLinearMap x)

namespace HomPreMalcevHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {P₁ : HomPreMalcevAlgebra R A} {P₂ : HomPreMalcevAlgebra R B}
variable {P₃ : HomPreMalcevAlgebra R C}

/-- `FunLike` instance on `HomPreMalcevHom`. -/
instance instFunLike : FunLike (HomPreMalcevHom P₁ P₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomPreMalcevHom`. -/
instance instLinearMapClass : LinearMapClass (HomPreMalcevHom P₁ P₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem map_mul (f : HomPreMalcevHom P₁ P₂) (x y : A) :
    f (P₁.mul x y) = P₂.mul (f x) (f y) := f.map_mul' x y

@[simp, grind =]
theorem map_twist (f : HomPreMalcevHom P₁ P₂) (x : A) :
    f (P₁.twist x) = P₂.twist (f x) := f.map_twist' x

/-- Identity `HomPreMalcevHom` on `P₁`. -/
def id (P₁ : HomPreMalcevAlgebra R A) : HomPreMalcevHom P₁ P₁ where
  toLinearMap := LinearMap.id
  map_mul' _ _ := rfl
  map_twist' _ := rfl

/-- Composition of `HomPreMalcevHom`s. -/
def comp (g : HomPreMalcevHom P₂ P₃) (f : HomPreMalcevHom P₁ P₂) : HomPreMalcevHom P₁ P₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mul' x y := by change g (f (P₁.mul x y)) = _; rw [f.map_mul, g.map_mul]; rfl
  map_twist' x := by change g (f (P₁.twist x)) = _; rw [f.map_twist, g.map_twist]; rfl

/-- Every `HomPreMalcevHom` induces a `HomMalcevHom` between sub-adjacent Hom-Malcev algebras. -/
def toSubAdjacentHom (f : HomPreMalcevHom P₁ P₂) :
    HomMalcevHom P₁.subAdjacent P₂.subAdjacent where
  toLinearMap := f.toLinearMap
  map_bracket' x y := by
    change f (P₁.mul x y - P₁.mul y x) = P₂.mul (f x) (f y) - P₂.mul (f y) (f x)
    rw [map_sub, f.map_mul, f.map_mul]
  map_twist' := f.map_twist'

end HomPreMalcevHom

section OOperatorConstructions

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- **Hom-pre-Malcev algebra induced by an $\mathcal{O}$-operator**: given `rep : HomMalcevRep H V`
and `T : HomMalcevOOperator rep`, `(V, a · b := ρ(T a) b, β)` is a `HomPreMalcevAlgebra R V`. -/
def HomMalcevOOperator.toHomPreMalcevAlgebra {H : HomMalcevAlgebra R A} {rep : HomMalcevRep H V}
    (T : HomMalcevOOperator rep) : HomPreMalcevAlgebra R V where
  mul := rep.ρ.comp T.toLinearMap
  twist := rep.β
  hom_pre_malcev x y z t := by
    simp only [LinearMap.comp_apply]
    have hcomm : ∀ u v : V,
        T.toLinearMap (rep.ρ (T.toLinearMap u) v - rep.ρ (T.toLinearMap v) u) =
          H.bracket (T.toLinearMap u) (T.toLinearMap v) :=
      fun u v ↦ (T.map_bracket_eq u v).symm
    have htw : ∀ u : V, T.toLinearMap (rep.β u) = H.twist (T.toLinearMap u) :=
      fun u ↦ (T.twist_apply u).symm
    rw [htw (rep.ρ (T.toLinearMap y) z - rep.ρ (T.toLinearMap z) y), hcomm y z,
      ← rep.comm_twist_apply (T.toLinearMap x) t, ← htw x,
      hcomm (rep.ρ (T.toLinearMap x) y - rep.ρ (T.toLinearMap y) x) (rep.β z), hcomm x y, htw z,
      htw (rep.β y), htw y, hcomm x z, htw (rep.β x), htw x, htw (rep.β z), htw z]
    have hrep := rep.map_bracket_bracket_apply (T.toLinearMap x) (T.toLinearMap y)
      (T.toLinearMap z) t
    have hzx : rep.ρ (H.bracket (T.toLinearMap x) (T.toLinearMap z)) (rep.β t) =
        -rep.ρ (H.bracket (T.toLinearMap z) (T.toLinearMap x)) (rep.β t) := by
      rw [H.bracket_skew (T.toLinearMap x) (T.toLinearMap z), map_neg, LinearMap.neg_apply]
    rw [hzx, hrep, map_neg]; abel

/-- Every `T : HomMalcevOOperator rep` is a `HomMalcevHom` from the sub-adjacent Hom-Malcev
algebra `T.toHomPreMalcevAlgebra.subAdjacent` to `H`. -/
def HomMalcevOOperator.homMalcevHom {H : HomMalcevAlgebra R A} {rep : HomMalcevRep H V}
    (T : HomMalcevOOperator rep) :
    HomMalcevHom T.toHomPreMalcevAlgebra.subAdjacent H where
  toLinearMap := T.toLinearMap
  map_bracket' a b := (T.map_bracket_eq a b).symm
  map_twist' a := (T.twist_apply a).symm

/-- **Hom-pre-Malcev algebra induced by a weight-zero Rota-Baxter operator**: for any
`HomMalcevAlgebra` `H` (without requiring multiplicativity) and `R_op : HomMalcevRotaBaxter H`,
`(A, x · y := [R_op x, y], α)` is a `HomPreMalcevAlgebra R A`. -/
def HomMalcevRotaBaxter.toHomPreMalcevAlgebra {H : HomMalcevAlgebra R A}
    (R_op : HomMalcevRotaBaxter H) : HomPreMalcevAlgebra R A where
  mul := H.bracket.comp R_op.toLinearMap
  twist := H.twist
  hom_pre_malcev x y z t := by
    simp only [LinearMap.comp_apply]
    have htw : ∀ u : A, R_op.toLinearMap (H.twist u) = H.twist (R_op.toLinearMap u) :=
      fun u ↦ LinearMap.congr_fun R_op.comm_twist u
    have hcomm : ∀ u v : A,
        R_op.toLinearMap (H.bracket (R_op.toLinearMap u) v - H.bracket (R_op.toLinearMap v) u) =
          H.bracket (R_op.toLinearMap u) (R_op.toLinearMap v) := by
      intro u v
      rw [H.bracket_skew (R_op.toLinearMap v) u, sub_neg_eq_add, ← R_op.rota_baxter]
    rw [htw, hcomm y z, hcomm, hcomm x y, htw z, htw (H.twist y), htw y, hcomm x z,
      htw (H.twist x), htw x, htw (H.twist z), htw z]
    let Rx := R_op.toLinearMap x; let Ry := R_op.toLinearMap y; let Rz := R_op.toLinearMap z
    have hsag := H.bracket_twist_bracket Ry Rx Rz t
    have hk2 : H.bracket (H.bracket (H.bracket Rx Ry) (H.twist Rz)) (H.twist (H.twist t)) =
        -H.bracket (H.bracket (H.bracket Ry Rx) (H.twist Rz)) (H.twist (H.twist t)) := by
      rw [H.bracket_skew Rx Ry]; simp only [map_neg, LinearMap.neg_apply]
    have hk3 : H.bracket (H.twist (H.twist Ry)) (H.bracket (H.bracket Rx Rz) (H.twist t)) =
        -H.bracket (H.bracket (H.bracket Rx Rz) (H.twist t)) (H.twist (H.twist Ry)) :=
      H.bracket_skew _ _
    have hk4 : H.bracket (H.twist (H.twist Rx)) (H.bracket (H.twist Ry) (H.bracket Rz t)) =
        H.bracket (H.bracket (H.bracket Rz t) (H.twist Ry)) (H.twist (H.twist Rx)) := by
      rw [H.bracket_skew (H.twist (H.twist Rx)) _, H.bracket_skew (H.twist Ry) _]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    have hk5 : H.bracket (H.twist (H.twist Rz)) (H.bracket (H.twist Rx) (H.bracket Ry t)) =
        -H.bracket (H.bracket (H.bracket t Ry) (H.twist Rx)) (H.twist (H.twist Rz)) := by
      rw [H.bracket_skew (H.twist (H.twist Rz)) _, H.bracket_skew (H.twist Rx) _,
        H.bracket_skew Ry t]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    change H.bracket (H.twist (H.bracket Ry Rz)) (H.twist (H.bracket Rx t)) +
        H.bracket (H.bracket (H.bracket Rx Ry) (H.twist Rz)) (H.twist (H.twist t)) +
        H.bracket (H.twist (H.twist Ry)) (H.bracket (H.bracket Rx Rz) (H.twist t)) -
        H.bracket (H.twist (H.twist Rx)) (H.bracket (H.twist Ry) (H.bracket Rz t)) +
        H.bracket (H.twist (H.twist Rz)) (H.bracket (H.twist Rx) (H.bracket Ry t)) = 0
    rw [hk2, hk3, hk4, hk5, hsag]; abel

end OOperatorConstructions

/-! ### 5. Finite-Dimensional Characteristic-Zero Counterexamples for Source Discrepancies -/

section Counterexamples

/-- Five-dimensional regular `HomBracketAlgebra` over `ℚ` with 2-step nilpotent bracket
`[e₀, e₁] = e₃`, `[e₀, e₂] = e₄` and involution twist swapping `e₀ ↔ e₃` and `e₁ ↔ e₄` while
fixing `e₂`. -/
def nonMultCounterexample : HomBracketAlgebra ℚ (Fin 5 → ℚ) where
  bracket :=
    { toFun x :=
        { toFun y := ![0, 0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0]
          map_add' y z := by ext i; fin_cases i <;> simp <;> ring
          map_smul' r y := by ext i; fin_cases i <;> simp <;> ring }
      map_add' x y := by ext z i; fin_cases i <;> simp <;> ring
      map_smul' r x := by ext z i; fin_cases i <;> simp <;> ring }
  twist :=
    { toFun x := ![x 3, x 4, x 2, x 0, x 1]
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' r x := by ext i; fin_cases i <;> simp }
  bracket_self x := by ext i; fin_cases i <;> simp <;> ring

/-- `nonMultCounterexample` is regular (`Function.Bijective twist`, since `twist² = id`). -/
theorem nonMultCounterexample_isRegular : IsRegularBracket nonMultCounterexample := by
  refine Function.bijective_iff_has_inverse.mpr ⟨nonMultCounterexample.twist, ?_, ?_⟩ <;>
    (intro x; ext i; fin_cases i <;> rfl)

/-- Every Hom-Jacobian vanishes identically on `nonMultCounterexample`, so the three-variable
Hom-Malcev Jacobian identity `SatisfiesHomMalcevJacobian` (and `HomBracketAlgebra.IsHomMalcev`)
holds on `nonMultCounterexample`. -/
theorem nonMultCounterexample_satisfiesJacobian :
    SatisfiesHomMalcevJacobian nonMultCounterexample := by
  have hJ : ∀ x y z : Fin 5 → ℚ, homJacobian nonMultCounterexample x y z = 0 := fun x y z ↦ by
    ext i; fin_cases i <;> simp [homJacobian_def, nonMultCounterexample]
  intro x y z; rw [hJ, hJ, map_zero, LinearMap.zero_apply]

/-- `nonMultCounterexample` violates the four-variable Hom-Malcev identity
`SatisfiesHomMalcevSagle` over `ℚ`, proving that the three-variable and four-variable Hom-Malcev
identities are not equivalent without multiplicativity even for regular algebras over `ℚ`. -/
theorem nonMultCounterexample_not_satisfiesSagle :
    ¬ SatisfiesHomMalcevSagle nonMultCounterexample := fun hs ↦ by
  have h3 := congrFun (hs ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0] ![0, 1, 0, 0, 0] ![0, 0, 1, 0, 0]) 3
  norm_num [nonMultCounterexample] at h3

/-- Three-dimensional Heisenberg `RegularHomMalcevAlgebra` over `ℚ` (`[e₀, e₁] = e₂`) with
invertible non-multiplicative twist `α(x₀, x₁, x₂) = (x₀, x₁, 2 x₂)`. -/
def nonMultAdjointCounterexample : RegularHomMalcevAlgebra ℚ (Fin 3 → ℚ) where
  bracket :=
    { toFun x :=
        { toFun y := ![0, 0, x 0 * y 1 - x 1 * y 0]
          map_add' y z := by ext i; fin_cases i <;> simp; ring
          map_smul' r y := by ext i; fin_cases i <;> simp; ring }
      map_add' x y := by ext z i; fin_cases i <;> simp; ring
      map_smul' r x := by ext z i; fin_cases i <;> simp; ring }
  twistEquiv :=
    { toFun x := ![x 0, x 1, 2 * x 2], invFun x := ![x 0, x 1, (1 / 2 : ℚ) * x 2]
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv x := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp; ring
      map_smul' r x := by ext i; fin_cases i <;> simp; ring }
  bracket_self x := by ext i; fin_cases i <;> simp; ring
  hom_malcev x y z t := by ext i; fin_cases i <;> simp

/-- `nonMultAdjointCounterexample` also satisfies the three-variable Hom-Jacobian identity, while
its `ad^0` map `x ↦ [x, -]` with `β = α` violates representation twist-commutation over `ℚ`
because `α([e₀, e₁]) = 2 e₂ ≠ e₂ = [α(e₀), α(e₁)]`. -/
theorem nonMultAdjointCounterexample_fails_adjoint_comm_twist :
    SatisfiesHomMalcevJacobian nonMultAdjointCounterexample.toHomMalcevAlgebra.toHomBracketAlgebra ∧
      ¬ (∀ x : Fin 3 → ℚ,
        (nonMultAdjointCounterexample.bracket (nonMultAdjointCounterexample.twistEquiv x)).comp
          nonMultAdjointCounterexample.twistEquiv.toLinearMap =
        nonMultAdjointCounterexample.twistEquiv.toLinearMap.comp
          (nonMultAdjointCounterexample.bracket x)) := by
  refine ⟨fun x y z ↦ ?_, fun hc ↦ ?_⟩
  · ext i; fin_cases i <;> simp [homJacobian_def, nonMultAdjointCounterexample,
      RegularHomMalcevAlgebra.toHomMalcevAlgebra]
  · have h2 := congrFun (LinearMap.congr_fun (hc ![1, 0, 0]) ![0, 1, 0]) 2
    norm_num [nonMultAdjointCounterexample] at h2

/-- Raw printed semidirect bracket expression `[x + a, y + b]_printed = ([x, y], ρ(x) a - ρ(y) b)`
pairing `x` with `a` from the same summand rather than cross-acting. -/
def printedSemidirectBracket {R : Type u} {A : Type v} {V : Type w} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V] (H : HomMalcevAlgebra R A)
    (ρ : A →ₗ[R] Module.End R V) (p q : A × V) : A × V :=
  (H.bracket p.1 q.1, ρ p.1 p.2 - ρ q.1 q.2)

/-- Over `ℚ`, for the 1-dimensional representation `ρ(x)(v) = x * v` of the abelian Hom-Malcev
algebra `(ℚ, 0, id)` on `(ℚ, id)`, `printedSemidirectBracket` maps `((1, 1), (0, 0))` to
`(0, 1) ≠ (0, 0)`, failing right zero preservation (and hence `ℚ`-bilinearity). -/
theorem printedSemidirectBracket_not_right_zero :
    ∃ (H : HomMalcevAlgebra ℚ ℚ) (rep : HomMalcevRep H ℚ),
      printedSemidirectBracket H rep.ρ (1, 1) (0, 0) ≠ (0, 0) := by
  let H : HomMalcevAlgebra ℚ ℚ := HomMalcevAlgebra.abelian LinearMap.id
  let rep : HomMalcevRep H ℚ :=
    { ρ := LinearMap.mul ℚ ℚ, β := LinearMap.id, comm_twist := fun _ ↦ rfl
      map_bracket_bracket := fun _ _ _ ↦ LinearMap.ext fun v ↦ by
        simp [H, HomMalcevAlgebra.abelian, sq]; ring }
  refine ⟨H, rep, fun h ↦ ?_⟩
  have h2 := congrArg Prod.snd h
  norm_num [printedSemidirectBracket, H, rep] at h2

end Counterexamples
end Papers.arxiv_2205_11002
