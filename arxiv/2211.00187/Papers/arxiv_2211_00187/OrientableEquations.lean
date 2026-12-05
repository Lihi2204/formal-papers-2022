module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A Cummings, Brian Ortega, "On a
   reformulation of the commutator subgroup", arXiv:2211.00187 (v1),
   https://arxiv.org/abs/2211.00187. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00187.Defs

/-!
# Orientable Equations and the Orientable Congruence on Semigroups

This module recalls 1-to-1 the Section 0 and Section 1 results of `arXiv:2211.00187v1` in
`namespace Papers.arxiv_2211_00187` from the canonical semigroup theory in
`PaperLib.GroupTheory.Semigroup.OrientableEquations` and
`PaperLib.GroupTheory.Semigroup.OrientableCongruence`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Because a general semigroup `S` need not possess an identity element, potentially empty words are
modeled canonically in `WithOne S` ($S^1$) via `withOneProd`, while non-empty words reside in `S`.
The quotient `(orientableCon S).Quotient` inherits its `CommSemigroup`, `IsCancelMul`,
`IsMulCommutative`, and (over a monoid) `CommMonoid` instances directly from
`Semigroup.orientableCon` in `PaperLib`.

## Main declarations

* `withOneProd_nil`, `withOneProd_cons`, `withOneProd_singleton`, `withOneProd_append`,
  `withOneProd_eq_one_iff`, `withOneProd_ne_one_iff`, `withOneProd_eq_coe_prod_of_ne_nil`,
  `withOneProd_mul_coe_mul_withOneProd`: word products in `WithOne S`.
* `SimpleEquation.isSatisfiedBy_iff`, `SimpleEquation.isSatisfiedBy_coe_coe_iff`,
  `SimpleEquation.isSatisfiedBy_one_coe_iff`, `SimpleEquation.isSatisfiedBy_coe_one_iff`,
  `SimpleEquation.isOrientable_iff_exists_list_perm`, `SimpleEquation.IsOrientable.length_pos`:
  one-variable orientable equations $a = b t c$.
* `mem_orientable_iff`, `mem_orientable_iff_exists_list_perm`, `orientable_mul_mem`,
  `mem_orientable_monoid_iff_exists_list_perm`, `orientableSubsemigroup_carrier`,
  `mem_orientableSubsemigroup`, `idempotent_mem_orientable`: `Orientable(S)` as a subsemigroup.
* `TwoVarSimpleEquation.isSatisfiedBy_iff`, `TwoVarSimpleEquation.isSatisfiedBy_coe_iff`,
  `TwoVarSimpleEquation.isOrientable_iff_exists_list_perm`,
  `orientablyEquivalent_iff_exists_list_perm`,
  `orientablyEquivalent_iff_exists_nonempty_list_perm`,
  `orientablyEquivalent_monoid_iff_exists_list_perm`: two-variable orientable equations
  $a t_1 b = c t_2 d$ and $\sigma_{\mathrm{orient}}$.
* `orientablyEquivalent_refl`, `OrientablyEquivalent.symm`, `OrientablyEquivalent.trans`,
  `orientablyEquivalent_mul_comm`, `OrientablyEquivalent.mul_right`,
  `OrientablyEquivalent.mul_left`, `OrientablyEquivalent.mul`,
  `OrientablyEquivalent.cancel_left`, `OrientablyEquivalent.cancel_right`, `orientableCon_rel`,
  `orientableCon_eq`, `orientableCon_quotient_mul_comm`,
  `orientableCon_quotient_mul_left_cancel`, `orientableCon_quotient_mul_right_cancel`: congruence,
  commutativity, and cancellativity properties of $\sigma_{\mathrm{orient}}$.
* `orientablyEquivalent_mul_right_self_of_mem_orientable`,
  `orientablyEquivalent_mul_left_self_of_mem_orientable`,
  `orientableCon_quotient_mul_left_of_mem_orientable`,
  `orientableCon_quotient_mul_right_of_mem_orientable`, `orientablyEquivalent_of_mem_orientable`,
  `mem_orientable_of_orientablyEquivalent`, `orientable_eq_equivClass_of_mem`,
  `existsUnique_identity_of_orientable_nonempty`,
  `orientableQuotientCommMonoid_coe_eq_one_of_mem`, `orientableQuotientCommMonoid_eq_one_set`,
  `mem_orientable_of_mul_left_mem`, `mem_orientable_of_mul_right_mem`: quotient identity class and
  left/right unitarity of `Orientable(S)`.
* `mem_orientable_of_isId`, `mem_orientable_iff_orientablyEquivalent_of_isId`,
  `one_mem_orientable`, `mem_orientable_monoid_iff_orientablyEquivalent_one`,
  `mem_orientable_monoid_iff_quotient_eq_one`: identity and monoid characterizations.
* `exists_simpleEquation_orientable_and_not_orientable`,
  `orientable_multiplicative_pnat_eq_empty`, `orientablyEquivalent_multiplicative_pnat_iff`,
  `not_exists_left_id_orientableCon_pnat`, `not_exists_right_id_orientableCon_pnat`,
  `exists_nonMonoid_semigroup_orientable_nonempty`: sharpness and non-vacuity benchmarks.

## Source correspondence

*  (Introduction monoid remark, line 74 of `arXiv:2211.00187v1`):
  `one_mem_orientable`, `mem_orientable_monoid_iff_orientablyEquivalent_one`,
  `mem_orientable_monoid_iff_quotient_eq_one`.
*  (Section 1 definitions, lines 89–117 of `arXiv:2211.00187v1`):
  `SimpleEquation.isOrientable_iff_exists_list_perm`, `SimpleEquation.IsOrientable.length_pos`,
  `TwoVarSimpleEquation.isOrientable_iff_exists_list_perm`,
  `orientablyEquivalent_iff_exists_list_perm`,
  `orientablyEquivalent_iff_exists_nonempty_list_perm`.
*  (Section 1 subsemigroup proposition and unitarity remark, lines 99–102):
  `orientable_mul_mem`, `mem_orientable_of_mul_left_mem`, `mem_orientable_of_mul_right_mem`.
*  (Section 1 congruence proposition, line 122): `orientablyEquivalent_refl`,
  `OrientablyEquivalent.symm`, `OrientablyEquivalent.trans`, `OrientablyEquivalent.mul`.
*  (Section 1 commutativity proposition and cancellativity remark,
  lines 127–130): `orientablyEquivalent_mul_comm`, `OrientablyEquivalent.cancel_left`,
  `OrientablyEquivalent.cancel_right`, `orientableCon_quotient_mul_comm`,
  `orientableCon_quotient_mul_left_cancel`, `orientableCon_quotient_mul_right_cancel`.
*  (Section 1 quotient identity proposition, line 134):
  `orientable_eq_equivClass_of_mem`, `existsUnique_identity_of_orientable_nonempty`,
  `orientableQuotientCommMonoid_coe_eq_one_of_mem`, `orientableQuotientCommMonoid_eq_one_set`.
-/

public section

namespace Papers.arxiv_2211_00187

/-! ### Products of semigroup words in `WithOne S` -/

/-- Evaluating `withOneProd` on the empty list yields `1` in `WithOne S`. -/
theorem withOneProd_nil {S : Type*} [Semigroup S] :
    withOneProd ([] : List S) = 1 :=
  Semigroup.withOneProd_nil

/-- Evaluating `withOneProd` on `a :: l` multiplies `(a : WithOne S)` by `withOneProd l`. -/
theorem withOneProd_cons {S : Type*} [Semigroup S] (a : S) (l : List S) :
    withOneProd (a :: l) = (a : WithOne S) * withOneProd l :=
  Semigroup.withOneProd_cons a l

/-- Evaluating `withOneProd` on a singleton list `[a]` yields `(a : WithOne S)`. -/
theorem withOneProd_singleton {S : Type*} [Semigroup S] (a : S) :
    withOneProd [a] = (a : WithOne S) :=
  Semigroup.withOneProd_singleton a

/-- Evaluating `withOneProd` on a concatenation `l₁ ++ l₂` equals the product of evaluations. -/
theorem withOneProd_append {S : Type*} [Semigroup S] (l₁ l₂ : List S) :
    withOneProd (l₁ ++ l₂) = withOneProd l₁ * withOneProd l₂ :=
  Semigroup.withOneProd_append l₁ l₂

/-- The product `withOneProd l` in `WithOne S` equals `1` if and only if `l` is empty. -/
theorem withOneProd_eq_one_iff {S : Type*} [Semigroup S] {l : List S} :
    withOneProd l = 1 ↔ l = [] :=
  Semigroup.withOneProd_eq_one_iff

/-- The product `withOneProd l` in `WithOne S` is distinct from `1` if and only if `l` is
non-empty. -/
theorem withOneProd_ne_one_iff {S : Type*} [Semigroup S] {l : List S} :
    withOneProd l ≠ 1 ↔ l ≠ [] :=
  Semigroup.withOneProd_ne_one_iff

/-- Over a monoid `M`, `withOneProd l` on any non-empty list `l` agrees with the monoid product
`l.prod` coerced into `WithOne M`. -/
theorem withOneProd_eq_coe_prod_of_ne_nil {M : Type*} [Monoid M] {l : List M} (hl : l ≠ []) :
    withOneProd l = ((l.prod : M) : WithOne M) :=
  Semigroup.withOneProd_eq_coe_prod_of_ne_nil hl

/-- Over a monoid `M`, flanking a coerced element `(m : WithOne M)` by `withOneProd l₁` and
`withOneProd l₂` always evaluates to `((l₁.prod * m * l₂.prod : M) : WithOne M)`, whether or not
`l₁` or `l₂` is empty. -/
theorem withOneProd_mul_coe_mul_withOneProd {M : Type*} [Monoid M]
    (l₁ : List M) (m : M) (l₂ : List M) :
    withOneProd l₁ * (m : WithOne M) * withOneProd l₂ =
      ((l₁.prod * m * l₂.prod : M) : WithOne M) :=
  Semigroup.withOneProd_mul_coe_mul_withOneProd l₁ m l₂

/-! ### One-variable simple and orientable equations and `orientable S` -/

section OneVar

variable {S : Type*} [Semigroup S]

/-- Satisfaction of a one-variable simple equation $a = b t c$ by `w` in `WithOne S`. -/
theorem SimpleEquation.isSatisfiedBy_iff (eq : SimpleEquation S) (w : S) :
    eq.IsSatisfiedBy w ↔
      (eq.lhs : WithOne S) = eq.leftCoeff * (w : WithOne S) * eq.rightCoeff :=
  Semigroup.SimpleEquation.isSatisfiedBy_iff eq w

/-- When both coefficients $b, c \in S$ are non-empty, `w` satisfies $a = b t c$ if and only if
`a = b * w * c` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_coe_coe_iff (a b c w : S) :
    (⟨a, (b : WithOne S), (c : WithOne S), Or.inl WithOne.coe_ne_one⟩ :
      SimpleEquation S).IsSatisfiedBy w ↔ a = b * w * c :=
  Semigroup.SimpleEquation.isSatisfiedBy_coe_coe_iff a b c w

/-- When $b$ is empty (`1`) and $c \in S$ is non-empty, `w` satisfies $a = t c$ if and only if
`a = w * c` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_one_coe_iff (a c w : S) :
    (⟨a, 1, (c : WithOne S), Or.inr WithOne.coe_ne_one⟩ :
      SimpleEquation S).IsSatisfiedBy w ↔ a = w * c :=
  Semigroup.SimpleEquation.isSatisfiedBy_one_coe_iff a c w

/-- When $b \in S$ is non-empty and $c$ is empty (`1`), `w` satisfies $a = b t$ if and only if
`a = b * w` in `S`. -/
theorem SimpleEquation.isSatisfiedBy_coe_one_iff (a b w : S) :
    (⟨a, (b : WithOne S), 1, Or.inl WithOne.coe_ne_one⟩ :
      SimpleEquation S).IsSatisfiedBy w ↔ a = b * w :=
  Semigroup.SimpleEquation.isSatisfiedBy_coe_one_iff a b w

/-- A one-variable simple equation `eq` over `S` is orientable if and only if its left-hand side
and coefficients admit factor lists `la`, `lb`, `lc` in `S` such that `la` is a permutation of
`lb ++ lc`. -/
theorem SimpleEquation.isOrientable_iff_exists_list_perm (eq : SimpleEquation S) :
    eq.IsOrientable ↔
      ∃ (la lb lc : List S),
        la.Perm (lb ++ lc) ∧
        (eq.lhs : WithOne S) = withOneProd la ∧
        eq.leftCoeff = withOneProd lb ∧
        eq.rightCoeff = withOneProd lc :=
  Semigroup.SimpleEquation.isOrientable_iff_exists_list_perm eq

/-- Any orientable one-variable simple equation admits a witness factorization of positive length
`1 ≤ n`, because `eq.lhs` lies in `S` and cannot be represented by an empty product in
`WithOne S`. -/
theorem SimpleEquation.IsOrientable.length_pos
    {eq : SimpleEquation S} (h : eq.IsOrientable) :
    ∃ (n n₁ n₂ n₃ : ℕ) (x : Fin n → S)
      (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S) (cFactor : Fin n₃ → S)
      (σ : Fin n ≃ Fin n₁) (τ : Fin n ≃ Fin n₂ ⊕ Fin n₃),
      1 ≤ n ∧ n₁ + n₂ + n₃ = 2 * n ∧ n₁ = n₂ + n₃ ∧
      (eq.lhs : WithOne S) = withOneProd (List.ofFn aFactor) ∧
      eq.leftCoeff = withOneProd (List.ofFn bFactor) ∧
      eq.rightCoeff = withOneProd (List.ofFn cFactor) ∧
      (∀ ν : Fin n, aFactor (σ ν) = x ν) ∧
      (∀ ν : Fin n, Sum.elim bFactor cFactor (τ ν) = x ν) :=
  Semigroup.SimpleEquation.IsOrientable.length_pos h

/-- Membership in `orientable S` is equivalent to `IsOrientableElement`. -/
theorem mem_orientable_iff {w : S} : w ∈ orientable S ↔ IsOrientableElement w :=
  Semigroup.mem_orientable_iff

/-- An element `w : S` belongs to `orientable S` if and only if there exist lists `la, lb, lc` of
elements of `S` with `la` non-empty, `la` a permutation of `lb ++ lc`, and
`withOneProd la = withOneProd lb * (w : WithOne S) * withOneProd lc`. -/
theorem mem_orientable_iff_exists_list_perm {w : S} :
    w ∈ orientable S ↔
      ∃ (la lb lc : List S),
        la ≠ [] ∧
        la.Perm (lb ++ lc) ∧
        withOneProd la = withOneProd lb * (w : WithOne S) * withOneProd lc :=
  Semigroup.mem_orientable_iff_exists_list_perm

/-- The subset `orientable S` of a semigroup `S` is closed under multiplication. -/
theorem orientable_mul_mem {u v : S} (hu : u ∈ orientable S) (hv : v ∈ orientable S) :
    u * v ∈ orientable S :=
  Semigroup.orientable_mul_mem hu hv

end OneVar

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if there exist lists
`la, lb, lc` in `M` with `la` non-empty, `la` a permutation of `lb ++ lc`, and
`la.prod = lb.prod * w * lc.prod` in `M`. -/
theorem mem_orientable_monoid_iff_exists_list_perm {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔
      ∃ (la lb lc : List M),
        la ≠ [] ∧ la.Perm (lb ++ lc) ∧ la.prod = lb.prod * w * lc.prod :=
  Semigroup.mem_orientable_monoid_iff_exists_list_perm

/-- The underlying carrier set of `orientableSubsemigroup S` is `orientable S`. -/
theorem orientableSubsemigroup_carrier (S : Type*) [Semigroup S] :
    (orientableSubsemigroup S : Set S) = orientable S :=
  Semigroup.orientableSubsemigroup_carrier S

/-- Membership in `orientableSubsemigroup S` coincides with membership in `orientable S`. -/
theorem mem_orientableSubsemigroup {S : Type*} [Semigroup S] {w : S} :
    w ∈ orientableSubsemigroup S ↔ w ∈ orientable S :=
  Semigroup.mem_orientableSubsemigroup

/-- Every idempotent element `e` (`e * e = e`) of a semigroup `S` is orientable, witnessed by the
one-variable orientable equation `e = e * t`. -/
theorem idempotent_mem_orientable {S : Type*} [Semigroup S] {e : S} (he : e * e = e) :
    e ∈ orientable S :=
  Semigroup.idempotent_mem_orientable he

/-! ### Two-variable simple and orientable equations and `OrientablyEquivalent` -/

section TwoVar

variable {S : Type*} [Semigroup S]

/-- Satisfaction of a two-variable simple equation $a t_1 b = c t_2 d$ by `p` in `WithOne S`. -/
theorem TwoVarSimpleEquation.isSatisfiedBy_iff (eq : TwoVarSimpleEquation S) (p : S × S) :
    eq.IsSatisfiedBy p ↔
      eq.lhsLeft * (p.1 : WithOne S) * eq.lhsRight =
        eq.rhsLeft * (p.2 : WithOne S) * eq.rhsRight :=
  Semigroup.TwoVarSimpleEquation.isSatisfiedBy_iff eq p

/-- When all four coefficients $a, b, c, d \in S$ are non-empty, `(u, v)` satisfies
$a t_1 b = c t_2 d$ if and only if `a * u * b = c * v * d` in `S`. -/
theorem TwoVarSimpleEquation.isSatisfiedBy_coe_iff (a b c d u v : S) :
    (⟨(a : WithOne S), (b : WithOne S), (c : WithOne S), (d : WithOne S)⟩ :
      TwoVarSimpleEquation S).IsSatisfiedBy (u, v) ↔ a * u * b = c * v * d :=
  Semigroup.TwoVarSimpleEquation.isSatisfiedBy_coe_iff a b c d u v

/-- A two-variable simple equation `eq` over `S` is orientable if and only if its four coefficients
admit factor lists `la, lb, lc, ld` in `S` such that `la ++ lb` is a permutation of `lc ++ ld`. -/
theorem TwoVarSimpleEquation.isOrientable_iff_exists_list_perm (eq : TwoVarSimpleEquation S) :
    eq.IsOrientable ↔
      ∃ (la lb lc ld : List S),
        (la ++ lb).Perm (lc ++ ld) ∧
        eq.lhsLeft = withOneProd la ∧
        eq.lhsRight = withOneProd lb ∧
        eq.rhsLeft = withOneProd lc ∧
        eq.rhsRight = withOneProd ld :=
  Semigroup.TwoVarSimpleEquation.isOrientable_iff_exists_list_perm eq

/-- Elements `u, v : S` are orientably equivalent if and only if there exist factor lists
`la, lb, lc, ld` in `S` with `(la ++ lb).Perm (lc ++ ld)` and
`withOneProd la * (u : WithOne S) * withOneProd lb =
  withOneProd lc * (v : WithOne S) * withOneProd ld`. -/
theorem orientablyEquivalent_iff_exists_list_perm {u v : S} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List S),
        (la ++ lb).Perm (lc ++ ld) ∧
        withOneProd la * (u : WithOne S) * withOneProd lb =
          withOneProd lc * (v : WithOne S) * withOneProd ld :=
  Semigroup.orientablyEquivalent_iff_exists_list_perm

/-- Requiring at least one non-empty coefficient (`la ++ lb ≠ []`) yields the exact same
`OrientablyEquivalent` relation, since `u = v` satisfies $u t_1 = u t_2$. -/
theorem orientablyEquivalent_iff_exists_nonempty_list_perm {u v : S} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List S),
        la ++ lb ≠ [] ∧
        (la ++ lb).Perm (lc ++ ld) ∧
        withOneProd la * (u : WithOne S) * withOneProd lb =
          withOneProd lc * (v : WithOne S) * withOneProd ld :=
  Semigroup.orientablyEquivalent_iff_exists_nonempty_list_perm

end TwoVar

/-- Over a monoid `M`, elements `u, v : M` are orientably equivalent if and only if there exist
lists `la, lb, lc, ld` in `M` with `(la ++ lb).Perm (lc ++ ld)` and
`la.prod * u * lb.prod = lc.prod * v * ld.prod` in `M`. -/
theorem orientablyEquivalent_monoid_iff_exists_list_perm {M : Type*} [Monoid M] {u v : M} :
    OrientablyEquivalent u v ↔
      ∃ (la lb lc ld : List M),
        (la ++ lb).Perm (lc ++ ld) ∧ la.prod * u * lb.prod = lc.prod * v * ld.prod :=
  Semigroup.orientablyEquivalent_monoid_iff_exists_list_perm

/-! ### Congruence, commutativity, and cancellativity of `(orientableCon S).Quotient` -/

section OrientablyEquivalentRel

variable {S : Type*} [Semigroup S]

/-- Orientable equivalence is reflexive on any semigroup `S`. -/
theorem orientablyEquivalent_refl (u : S) : OrientablyEquivalent u u :=
  Semigroup.orientablyEquivalent_refl u

/-- Orientable equivalence is symmetric on any semigroup `S`. -/
theorem OrientablyEquivalent.symm {u v : S} (h : OrientablyEquivalent u v) :
    OrientablyEquivalent v u :=
  Semigroup.OrientablyEquivalent.symm h

/-- Orientable equivalence is transitive on any semigroup `S`. -/
theorem OrientablyEquivalent.trans {u v w : S}
    (huv : OrientablyEquivalent u v) (hvw : OrientablyEquivalent v w) :
    OrientablyEquivalent u w :=
  Semigroup.OrientablyEquivalent.trans huv hvw

/-- Every product `x * y` in `S` is orientably equivalent to `y * x`, witnessed by the orientable
equation $(x y) x = x (y x)$. -/
theorem orientablyEquivalent_mul_comm (x y : S) : OrientablyEquivalent (x * y) (y * x) :=
  Semigroup.orientablyEquivalent_mul_comm x y

/-- Orientable equivalence is preserved under right multiplication in `S`. -/
theorem OrientablyEquivalent.mul_right {u v : S} (h : OrientablyEquivalent u v) (x : S) :
    OrientablyEquivalent (u * x) (v * x) :=
  Semigroup.OrientablyEquivalent.mul_right h x

/-- Orientable equivalence is preserved under left multiplication in `S`. -/
theorem OrientablyEquivalent.mul_left {u v : S} (h : OrientablyEquivalent u v) (x : S) :
    OrientablyEquivalent (x * u) (x * v) :=
  Semigroup.OrientablyEquivalent.mul_left h x

/-- Orientable equivalence is compatible with multiplication in both arguments. -/
theorem OrientablyEquivalent.mul {u₁ u₂ v₁ v₂ : S}
    (hu : OrientablyEquivalent u₁ u₂) (hv : OrientablyEquivalent v₁ v₂) :
    OrientablyEquivalent (u₁ * v₁) (u₂ * v₂) :=
  Semigroup.OrientablyEquivalent.mul hu hv

/-- Left cancellation for orientable equivalence: if `x * u` is orientably equivalent to `x * v`,
then `u` is orientably equivalent to `v`. -/
theorem OrientablyEquivalent.cancel_left {x u v : S}
    (h : OrientablyEquivalent (x * u) (x * v)) : OrientablyEquivalent u v :=
  Semigroup.OrientablyEquivalent.cancel_left h

/-- Right cancellation for orientable equivalence: if `u * x` is orientably equivalent to `v * x`,
then `u` is orientably equivalent to `v`. -/
theorem OrientablyEquivalent.cancel_right {x u v : S}
    (h : OrientablyEquivalent (u * x) (v * x)) : OrientablyEquivalent u v :=
  Semigroup.OrientablyEquivalent.cancel_right h

/-- Two elements are related by `orientableCon S` if and only if they are orientably equivalent. -/
theorem orientableCon_rel {u v : S} :
    orientableCon S u v ↔ OrientablyEquivalent u v :=
  Semigroup.orientableCon_rel

/-- Two elements of `S` project to the same congruence class in `(orientableCon S).Quotient` if and
only if they are orientably equivalent. -/
theorem orientableCon_eq {u v : S} :
    ((u : (orientableCon S).Quotient) = (v : (orientableCon S).Quotient)) ↔
      OrientablyEquivalent u v :=
  Semigroup.orientableCon_eq

/-- Multiplication in `(orientableCon S).Quotient` ($S / \sigma_{\mathrm{orient}}$) is
commutative. -/
theorem orientableCon_quotient_mul_comm (p q : (orientableCon S).Quotient) :
    p * q = q * p :=
  mul_comm p q

/-- Multiplication in `(orientableCon S).Quotient` ($S / \sigma_{\mathrm{orient}}$) is
left-cancellative. -/
theorem orientableCon_quotient_mul_left_cancel {a b c : (orientableCon S).Quotient}
    (h : a * b = a * c) : b = c :=
  mul_left_cancel h

/-- Multiplication in `(orientableCon S).Quotient` ($S / \sigma_{\mathrm{orient}}$) is
right-cancellative. -/
theorem orientableCon_quotient_mul_right_cancel {a b c : (orientableCon S).Quotient}
    (h : a * b = c * b) : a = c :=
  mul_right_cancel h

/-! ### Identity class in `(orientableCon S).Quotient` and unitarity -/

/-- Multiplying on the left by any orientable element `w ∈ orientable S` yields an element
orientably equivalent to `x`. -/
theorem orientablyEquivalent_mul_right_self_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (x : S) : OrientablyEquivalent (w * x) x :=
  Semigroup.orientablyEquivalent_mul_right_self_of_mem_orientable hw x

/-- Multiplying on the right by any orientable element `w ∈ orientable S` yields an element
orientably equivalent to `x`. -/
theorem orientablyEquivalent_mul_left_self_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (x : S) : OrientablyEquivalent (x * w) x :=
  Semigroup.orientablyEquivalent_mul_left_self_of_mem_orientable hw x

/-- The congruence class of any orientable element `w ∈ orientable S` acts as a left identity in
`(orientableCon S).Quotient`. -/
theorem orientableCon_quotient_mul_left_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (q : (orientableCon S).Quotient) :
    (w : (orientableCon S).Quotient) * q = q :=
  Semigroup.orientableCon_quotient_mul_left_of_mem_orientable hw q

/-- The congruence class of any orientable element `w ∈ orientable S` acts as a right identity in
`(orientableCon S).Quotient`. -/
theorem orientableCon_quotient_mul_right_of_mem_orientable
    {w : S} (hw : w ∈ orientable S) (q : (orientableCon S).Quotient) :
    q * (w : (orientableCon S).Quotient) = q :=
  Semigroup.orientableCon_quotient_mul_right_of_mem_orientable hw q

/-- Any two orientable elements of `S` are orientably equivalent to one another. -/
theorem orientablyEquivalent_of_mem_orientable
    {u v : S} (hu : u ∈ orientable S) (hv : v ∈ orientable S) :
    OrientablyEquivalent u v :=
  Semigroup.orientablyEquivalent_of_mem_orientable hu hv

/-- Membership in `orientable S` is saturated under `OrientablyEquivalent`: any element orientably
equivalent to an orientable element is itself orientable. -/
theorem mem_orientable_of_orientablyEquivalent
    {u w : S} (huw : OrientablyEquivalent u w) (hw : w ∈ orientable S) :
    u ∈ orientable S :=
  Semigroup.mem_orientable_of_orientablyEquivalent huw hw

/-- For any `w ∈ orientable S`, the set `orientable S` coincides with the congruence class of `w`
in `(orientableCon S).Quotient`. -/
theorem orientable_eq_equivClass_of_mem {w : S} (hw : w ∈ orientable S) :
    orientable S =
      {u : S | (u : (orientableCon S).Quotient) = (w : (orientableCon S).Quotient)} :=
  Semigroup.orientable_eq_equivClass_of_mem hw

/-- When `orientable S` is non-empty, `(orientableCon S).Quotient` possesses a unique two-sided
multiplicative identity element `e`, whose underlying congruence class in `S` is `orientable S`. -/
theorem existsUnique_identity_of_orientable_nonempty (h : (orientable S).Nonempty) :
    ∃! e : (orientableCon S).Quotient,
      (∀ q : (orientableCon S).Quotient, e * q = q ∧ q * e = q) ∧
        {u : S | (u : (orientableCon S).Quotient) = e} = orientable S :=
  Semigroup.existsUnique_identity_of_orientable_nonempty h

/-- Relative to `orientableQuotientCommMonoid h`, every orientable element of `S` maps to `1` in
`(orientableCon S).Quotient`. -/
theorem orientableQuotientCommMonoid_coe_eq_one_of_mem
    (h : (orientable S).Nonempty) {w : S} (hw : w ∈ orientable S) :
    let _ := orientableQuotientCommMonoid h
    (w : (orientableCon S).Quotient) = 1 :=
  Semigroup.orientableQuotientCommMonoid_coe_eq_one_of_mem h hw

/-- Relative to `orientableQuotientCommMonoid h`, the fiber over `1` in `S` is `orientable S`. -/
theorem orientableQuotientCommMonoid_eq_one_set (h : (orientable S).Nonempty) :
    let _ := orientableQuotientCommMonoid h
    {u : S | (u : (orientableCon S).Quotient) = 1} = orientable S :=
  Semigroup.orientableQuotientCommMonoid_eq_one_set h

/-- Left unitarity of `orientable S`: if `u` and `u * v` are orientable in `S`, then `v` is
orientable in `S`. -/
theorem mem_orientable_of_mul_left_mem
    {u v : S} (hu : u ∈ orientable S) (huv : u * v ∈ orientable S) :
    v ∈ orientable S :=
  Semigroup.mem_orientable_of_mul_left_mem hu huv

/-- Right unitarity of `orientable S`: if `v` and `u * v` are orientable in `S`, then `u` is
orientable in `S`. -/
theorem mem_orientable_of_mul_right_mem
    {u v : S} (hv : v ∈ orientable S) (huv : u * v ∈ orientable S) :
    u ∈ orientable S :=
  Semigroup.mem_orientable_of_mul_right_mem hv huv

end OrientablyEquivalentRel

/-! ### Identity element and monoid characterizations -/

section Monoids

/-- Any two-sided multiplicative identity element `e` of a semigroup `S` is orientable, witnessed
by the equation $e = e \cdot t$. -/
theorem mem_orientable_of_isId {S : Type*} [Semigroup S] {e : S}
    (he : ∀ x : S, e * x = x ∧ x * e = x) : e ∈ orientable S :=
  Semigroup.mem_orientable_of_isId he

/-- When `e` is a two-sided identity element of a semigroup `S`, an element `w : S` is orientable
if and only if `w` is orientably equivalent to `e`. -/
theorem mem_orientable_iff_orientablyEquivalent_of_isId {S : Type*} [Semigroup S] {e : S}
    (he : ∀ x : S, e * x = x ∧ x * e = x) {w : S} :
    w ∈ orientable S ↔ OrientablyEquivalent w e :=
  Semigroup.mem_orientable_iff_orientablyEquivalent_of_isId he

/-- In any monoid `M`, the identity element `1` is orientable, witnessed by $1 = 1 \cdot t$. -/
theorem one_mem_orientable (M : Type*) [Monoid M] : (1 : M) ∈ orientable M :=
  Semigroup.one_mem_orientable M

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if `w` is orientably
equivalent to `1`. -/
theorem mem_orientable_monoid_iff_orientablyEquivalent_one {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔ OrientablyEquivalent w 1 :=
  Semigroup.mem_orientable_monoid_iff_orientablyEquivalent_one

/-- Over a monoid `M`, an element `w : M` belongs to `orientable M` if and only if its class in the
quotient monoid `(orientableCon M).Quotient` is `1`. -/
theorem mem_orientable_monoid_iff_quotient_eq_one {M : Type*} [Monoid M] {w : M} :
    w ∈ orientable M ↔ ((w : (orientableCon M).Quotient) = 1) :=
  Semigroup.mem_orientable_monoid_iff_quotient_eq_one

end Monoids

/-! ### Sharpness and non-vacuity benchmarks -/

section Benchmarks

/-- Over the symmetric group `Equiv.Perm (Fin 3)`, there exist both an orientable one-variable
simple equation and a non-orientable one-variable simple equation. -/
theorem exists_simpleEquation_orientable_and_not_orientable :
    ∃ eq₁ eq₂ : SimpleEquation (Equiv.Perm (Fin 3)), eq₁.IsOrientable ∧ ¬ eq₂.IsOrientable :=
  Semigroup.exists_simpleEquation_orientable_and_not_orientable

/-- For the additive semigroup `ℕ+` of positive natural numbers (viewed multiplicatively as
`Multiplicative ℕ+`), the set of orientable elements is empty, demonstrating that the non-emptiness
hypothesis in `existsUnique_identity_of_orientable_nonempty` is non-vacuous and sharp. -/
theorem orientable_multiplicative_pnat_eq_empty :
    orientable (Multiplicative ℕ+) = ∅ :=
  Semigroup.orientable_multiplicative_pnat_eq_empty

/-- On `Multiplicative ℕ+`, orientable equivalence reduces to equality. -/
theorem orientablyEquivalent_multiplicative_pnat_iff {u v : Multiplicative ℕ+} :
    OrientablyEquivalent u v ↔ u = v :=
  Semigroup.orientablyEquivalent_multiplicative_pnat_iff

/-- The quotient semigroup `(orientableCon (Multiplicative ℕ+)).Quotient` admits no left identity
element. -/
theorem not_exists_left_id_orientableCon_pnat :
    ¬ ∃ e : (orientableCon (Multiplicative ℕ+)).Quotient, ∀ q, e * q = q :=
  Semigroup.not_exists_left_id_orientableCon_pnat

/-- The quotient semigroup `(orientableCon (Multiplicative ℕ+)).Quotient` admits no right identity
element. -/
theorem not_exists_right_id_orientableCon_pnat :
    ¬ ∃ e : (orientableCon (Multiplicative ℕ+)).Quotient, ∀ q, q * e = q :=
  Semigroup.not_exists_right_id_orientableCon_pnat

/-- There exists a semigroup without an identity element whose set of orientable elements is
non-empty (witnessed by non-bijective self-maps on `Fin 3`). -/
theorem exists_nonMonoid_semigroup_orientable_nonempty :
    ∃ (S : Type) (_ : Semigroup S),
      (¬ ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) ∧ (orientable S).Nonempty :=
  Semigroup.exists_nonMonoid_semigroup_orientable_nonempty

end Benchmarks

end Papers.arxiv_2211_00187
