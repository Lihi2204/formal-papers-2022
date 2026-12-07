module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A Cummings, Brian Ortega, "On a
   reformulation of the commutator subgroup", arXiv:2211.00187 (v3),
   https://arxiv.org/abs/2211.00187. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.OrientableEquations
public import PaperLib.GroupTheory.Semigroup.OrientableCongruence

/-!
# Canonical Definitions for Orientable Equations and the Orientable Congruence

This module recalls the Section 0 and Section 1 definitions of `arXiv:2211.00187v3` in
`namespace Papers.arxiv_2211_00187` via 1-to-1 `public abbrev` aliases to the canonical
library definitions in `PaperLib.GroupTheory.Semigroup.OrientableEquations` and
`PaperLib.GroupTheory.Semigroup.OrientableCongruence`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `withOneProd`, `SimpleEquation`, `SimpleEquation.IsSatisfiedBy`, `SimpleEquation.IsOrientable`,
  `IsOrientableElement`, `orientable`, `orientableSubsemigroup`: one-variable orientable equations
  $a = b t c$ and $\mathrm{Orientable}(S)$.
* `TwoVarSimpleEquation`, `TwoVarSimpleEquation.IsSatisfiedBy`,
  `TwoVarSimpleEquation.IsOrientable`, `OrientablyEquivalent`, `orientableCon`,
  `orientableQuotientCommMonoidOfMem`, `orientableQuotientCommMonoid`: two-variable orientable
  equations $a t_1 b = c t_2 d$ and the orientable congruence $\sigma_{\mathrm{orient}}$.
-/

@[expose] public section

namespace Papers.arxiv_2211_00187

/-! ### Products of semigroup words in `WithOne S` -/

/-- Product in `WithOne S` of a list of elements of a semigroup `S`. -/
abbrev withOneProd {S : Type*} [Semigroup S] (l : List S) : WithOne S :=
  Semigroup.withOneProd l

/-- Definitional unfolding of `withOneProd`. -/
theorem withOneProd_def {S : Type*} [Semigroup S] (l : List S) :
    withOneProd l = (l.map WithOne.coe).prod :=
  rfl

/-! ### One-variable simple and orientable equations and `orientable S` -/

/-- A one-variable simple equation $a = b t c$ over `S` with $a \in S$ and $b, c \in S^1$ not
both equal to `1`. -/
abbrev SimpleEquation (S : Type*) : Type _ :=
  Semigroup.SimpleEquation S

/-- An element `w : S` satisfies $a = b t c$ if $a = b w c$ holds in `WithOne S`. -/
abbrev SimpleEquation.IsSatisfiedBy {S : Type*} [Semigroup S]
    (eq : SimpleEquation S) (w : S) : Prop :=
  Semigroup.SimpleEquation.IsSatisfiedBy eq w

/-- Definitional unfolding of `SimpleEquation.IsSatisfiedBy`. -/
theorem SimpleEquation.isSatisfiedBy_def {S : Type*} [Semigroup S]
    (eq : SimpleEquation S) (w : S) :
    eq.IsSatisfiedBy w =
      ((eq.lhs : WithOne S) = eq.leftCoeff * (w : WithOne S) * eq.rightCoeff) :=
  rfl

/-- A one-variable simple equation $a = b t c$ over `S` is orientable if its coefficients admit
bijectively paired factorizations of lengths $n_1 = n_2 + n_3$ with $n_1 + n_2 + n_3 = 2n$. -/
abbrev SimpleEquation.IsOrientable {S : Type*} [Semigroup S] (eq : SimpleEquation S) : Prop :=
  Semigroup.SimpleEquation.IsOrientable eq

/-- Definitional unfolding of `SimpleEquation.IsOrientable`. -/
theorem SimpleEquation.isOrientable_def {S : Type*} [Semigroup S] (eq : SimpleEquation S) :
    eq.IsOrientable =
      ∃ (n n₁ n₂ n₃ : ℕ) (x : Fin n → S)
        (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S) (cFactor : Fin n₃ → S)
        (σ : Fin n ≃ Fin n₁) (τ : Fin n ≃ Fin n₂ ⊕ Fin n₃),
        n₁ + n₂ + n₃ = 2 * n ∧ n₁ = n₂ + n₃ ∧
        (eq.lhs : WithOne S) = withOneProd (List.ofFn aFactor) ∧
        eq.leftCoeff = withOneProd (List.ofFn bFactor) ∧
        eq.rightCoeff = withOneProd (List.ofFn cFactor) ∧
        (∀ ν : Fin n, aFactor (σ ν) = x ν) ∧
        (∀ ν : Fin n, Sum.elim bFactor cFactor (τ ν) = x ν) :=
  rfl

/-- An element `w : S` is orientable if it satisfies some one-variable orientable equation. -/
abbrev IsOrientableElement {S : Type*} [Semigroup S] (w : S) : Prop :=
  Semigroup.IsOrientableElement w

/-- Definitional unfolding of `IsOrientableElement`. -/
theorem isOrientableElement_def {S : Type*} [Semigroup S] (w : S) :
    IsOrientableElement w = ∃ eq : SimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy w :=
  rfl

/-- The set $\mathrm{Orientable}(S)$ of orientable elements of a semigroup `S`. -/
abbrev orientable (S : Type*) [Semigroup S] : Set S :=
  Semigroup.orientable S

/-- Definitional unfolding of `orientable`. -/
theorem orientable_def (S : Type*) [Semigroup S] :
    orientable S = {w : S | IsOrientableElement w} :=
  rfl

/-- The orientable elements of a semigroup `S`, bundled as a `Subsemigroup S`. -/
abbrev orientableSubsemigroup (S : Type*) [Semigroup S] : Subsemigroup S :=
  Semigroup.orientableSubsemigroup S

/-! ### Two-variable simple and orientable equations and the orientable congruence -/

/-- A two-variable simple equation $a t_1 b = c t_2 d$ over `S` with $a, b, c, d \in S^1$. -/
abbrev TwoVarSimpleEquation (S : Type*) : Type _ :=
  Semigroup.TwoVarSimpleEquation S

/-- A pair `(u, v) : S × S` satisfies $a t_1 b = c t_2 d$ if $a u b = c v d$ in `WithOne S`. -/
abbrev TwoVarSimpleEquation.IsSatisfiedBy {S : Type*} [Semigroup S]
    (eq : TwoVarSimpleEquation S) (p : S × S) : Prop :=
  Semigroup.TwoVarSimpleEquation.IsSatisfiedBy eq p

/-- Definitional unfolding of `TwoVarSimpleEquation.IsSatisfiedBy`. -/
theorem TwoVarSimpleEquation.isSatisfiedBy_def {S : Type*} [Semigroup S]
    (eq : TwoVarSimpleEquation S) (p : S × S) :
    eq.IsSatisfiedBy p =
      (eq.lhsLeft * (p.1 : WithOne S) * eq.lhsRight =
        eq.rhsLeft * (p.2 : WithOne S) * eq.rhsRight) :=
  rfl

/-- A two-variable simple equation $a t_1 b = c t_2 d$ over `S` is orientable if $(a, b)$ and
$(c, d)$ admit bijectively paired factorizations of lengths $n_1 + n_2 = n_3 + n_4 = n$. -/
abbrev TwoVarSimpleEquation.IsOrientable {S : Type*} [Semigroup S]
    (eq : TwoVarSimpleEquation S) : Prop :=
  Semigroup.TwoVarSimpleEquation.IsOrientable eq

/-- Definitional unfolding of `TwoVarSimpleEquation.IsOrientable`. -/
theorem TwoVarSimpleEquation.isOrientable_def {S : Type*} [Semigroup S]
    (eq : TwoVarSimpleEquation S) :
    eq.IsOrientable =
      ∃ (n n₁ n₂ n₃ n₄ : ℕ) (x : Fin n → S)
        (aFactor : Fin n₁ → S) (bFactor : Fin n₂ → S)
        (cFactor : Fin n₃ → S) (dFactor : Fin n₄ → S)
        (σ : Fin n ≃ Fin n₁ ⊕ Fin n₂) (τ : Fin n ≃ Fin n₃ ⊕ Fin n₄),
        n₁ + n₂ + n₃ + n₄ = 2 * n ∧ n₁ + n₂ = n₃ + n₄ ∧
        eq.lhsLeft = withOneProd (List.ofFn aFactor) ∧
        eq.lhsRight = withOneProd (List.ofFn bFactor) ∧
        eq.rhsLeft = withOneProd (List.ofFn cFactor) ∧
        eq.rhsRight = withOneProd (List.ofFn dFactor) ∧
        (∀ ν : Fin n, Sum.elim aFactor bFactor (σ ν) = x ν) ∧
        (∀ ν : Fin n, Sum.elim cFactor dFactor (τ ν) = x ν) :=
  rfl

/-- Two elements `u, v : S` are orientably equivalent ($u \, \sigma_{\mathrm{orient}} \, v$) if
`(u, v)` satisfies some two-variable orientable equation over `S`. -/
abbrev OrientablyEquivalent {S : Type*} [Semigroup S] (u v : S) : Prop :=
  Semigroup.OrientablyEquivalent u v

/-- Definitional unfolding of `OrientablyEquivalent`. -/
theorem orientablyEquivalent_def {S : Type*} [Semigroup S] (u v : S) :
    OrientablyEquivalent u v =
      ∃ eq : TwoVarSimpleEquation S, eq.IsOrientable ∧ eq.IsSatisfiedBy (u, v) :=
  rfl

/-- The orientable congruence $\sigma_{\mathrm{orient}}$ on a semigroup `S`. -/
abbrev orientableCon (S : Type*) [Semigroup S] : Con S :=
  Semigroup.orientableCon S

/-- Commutative monoid structure on `(orientableCon S).Quotient` with identity
`w ∈ orientable S`. -/
abbrev orientableQuotientCommMonoidOfMem {S : Type*} [Semigroup S]
    {w : S} (hw : w ∈ orientable S) : CommMonoid (orientableCon S).Quotient :=
  Semigroup.orientableQuotientCommMonoidOfMem hw

/-- Commutative monoid structure on `(orientableCon S).Quotient` when `orientable S` is
non-empty. -/
noncomputable abbrev orientableQuotientCommMonoid {S : Type*} [Semigroup S]
    (h : (orientable S).Nonempty) : CommMonoid (orientableCon S).Quotient :=
  Semigroup.orientableQuotientCommMonoid h

end Papers.arxiv_2211_00187
