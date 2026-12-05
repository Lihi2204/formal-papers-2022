/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aslanbek Naziev, "On the independence of
   conditions in the linear mapping definition (revised)", arXiv:2208.12648 (v3),
   https://arxiv.org/abs/2208.12648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12648.FromAddToHom
public import Papers.arxiv_2208_12648.FromHomToAdd
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Independence Classification and Intended-Domain Witnesses

This module combines the results of `FromAddToHom` and `FromHomToAdd` to establish the complete
independence classification for additivity `(A)` and homogeneity `(H)` in the theory of vector
spaces over a field `F`, together with joint consistency and concrete non-degenerate witnesses
inhabiting every regime:

- **Prime fields (`IsPrimeField F`)**: `(A)` implies `(H)` while `(H)` does not imply `(A)`, so
  `(A)` and `(H)` are not independent (`not_conditionsIndependent_of_isPrimeField`).
- **Non-prime fields (`¬ IsPrimeField F`)**: neither `(A)` nor `(H)` implies the other, so `(A)`
  and `(H)` are independent (`conditionsIndependent_of_not_isPrimeField`).
- **Complete characterization**: over any field `F`, `(A)` and `(H)` are independent if and only
  if `F` is not a prime field (`conditionsIndependent_iff_not_isPrimeField`), in Lean with standard
  axioms.
- **Joint consistency**: over every field `F`, `id : F → F` is simultaneously additive,
  `F`-homogeneous, and `F`-linear (`exists_additive_and_isHomogeneous`).
- **Concrete intended-domain witnesses**: explicit verifications on `ℚ`, `ZMod 3`, `ZMod 2`,
  `GaloisField 3 2` (`𝔽_9`), `GaloisField 2 2` (`𝔽_4`), and `RatFunc ℚ` (`ℚ(X)`).

## Main results

- `Papers.«arxiv-2208.12648».not_conditionsIndependent_of_isPrimeField`
- `Papers.«arxiv-2208.12648».conditionsIndependent_of_not_isPrimeField`
- `Papers.«arxiv-2208.12648».conditionsIndependent_iff_not_isPrimeField`
- `Papers.«arxiv-2208.12648».exists_additive_and_isHomogeneous`
- `Papers.«arxiv-2208.12648».rat_not_conditionsIndependent`
- `Papers.«arxiv-2208.12648».zmod_three_not_conditionsIndependent`
- `Papers.«arxiv-2208.12648».zmod_two_not_conditionsIndependent`
- `Papers.«arxiv-2208.12648».galoisField_three_two_not_isPrimeField`
- `Papers.«arxiv-2208.12648».galoisField_three_two_conditionsIndependent`
- `Papers.«arxiv-2208.12648».galoisField_two_two_not_isPrimeField`
- `Papers.«arxiv-2208.12648».galoisField_two_two_conditionsIndependent`
- `Papers.«arxiv-2208.12648».ratFunc_rat_not_isPrimeField`
- `Papers.«arxiv-2208.12648».ratFunc_rat_conditionsIndependent`

## Source correspondence

- `main.tex` (`arXiv:2208.12648v3`), Abstract and Section 1
  (independence classification across prime and non-prime fields):
  `not_conditionsIndependent_of_isPrimeField`,
  `conditionsIndependent_of_not_isPrimeField`,
  `conditionsIndependent_iff_not_isPrimeField`.

## References

- Aslanbek Naziev, *On the dependence of conditions in the linear mapping definition* (arXiv
  metadata title: *On the independence of conditions in the linear mapping definition (revised)*),
  `arXiv:2208.12648v3` (`main.tex`, Abstract and Section 1).
-/

public section

namespace Papers.arxiv_2208_12648

universe u

/-! ### Complete Independence Classification -/

section Classification

/-- Over a prime field `F`, additivity implies homogeneity and homogeneity does not imply
additivity, so `(A)` and `(H)` are not independent. -/
theorem not_conditionsIndependent_of_isPrimeField {F : Type*} [Field F]
    (hpk : IsPrimeField F) :
    ImpliesAddToHom F ∧ ¬ ImpliesHomToAdd F ∧ ¬ ConditionsIndependent F := by
  have hAH : ImpliesAddToHom F := impliesAddToHom_of_isPrimeField hpk
  have hHA : ¬ ImpliesHomToAdd F := not_impliesHomToAdd F
  refine ⟨hAH, hHA, ?_⟩
  rw [conditionsIndependent_iff]
  exact fun ⟨hnAH, _⟩ ↦ hnAH hAH

/-- Over any non-prime field `F`, conditions `(A)` and `(H)` are independent. -/
theorem conditionsIndependent_of_not_isPrimeField {F : Type*} [Field F]
    (hne : ¬ IsPrimeField F) :
    ConditionsIndependent F :=
  (conditionsIndependent_iff F).mpr
    ⟨not_impliesAddToHom_of_not_isPrimeField hne, not_impliesHomToAdd F⟩

/-- Over an arbitrary field `F`, additivity `(A)` and homogeneity `(H)` are independent in the
theory of vector spaces over `F` if and only if `F` is not a prime field. -/
theorem conditionsIndependent_iff_not_isPrimeField (F : Type*) [Field F] :
    ConditionsIndependent F ↔ ¬ IsPrimeField F :=
  ⟨fun hind hpk ↦ (not_conditionsIndependent_of_isPrimeField hpk).2.2 hind,
    conditionsIndependent_of_not_isPrimeField⟩

/-- Over any field `F`, conditions `(A)` and `(H)` are jointly consistent: `id : F → F` is
both additive and `F`-homogeneous (hence `F`-linear). -/
theorem exists_additive_and_isHomogeneous (F : Type u) [Field F] :
    ∃ (U V : Type u) (_ : AddCommGroup U) (_ : Module F U)
      (_ : AddCommGroup V) (_ : Module F V) (φ : U → V),
      IsAdditive φ ∧ IsHomogeneousMap F φ ∧ IsLinearMap F φ :=
  ⟨F, F, inferInstance, inferInstance, inferInstance, inferInstance, id,
    LinearMap.isAdditive (LinearMap.id : F →ₗ[F] F),
    IsHomogeneousMap.id, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

end Classification

/-! ### Concrete Intended-Domain Witnesses -/

section Witnesses

private lemma not_isPrimeField_of_finite_card_not_prime {F : Type*} [Field F] [Finite F]
    (hnot : ¬ Nat.Prime (Nat.card F)) : ¬ IsPrimeField F := by
  rw [isPrimeField_iff_iso_rat_or_zmod]
  rintro (h | ⟨p, hp, h⟩)
  · obtain ⟨e⟩ := h
    have : Finite ℚ := Finite.of_equiv F e.symm.toEquiv
    exact not_finite ℚ
  · obtain ⟨e⟩ := h
    have hcard : Nat.card (ZMod p) = Nat.card F := Nat.card_congr e.toEquiv
    rw [Nat.card_zmod] at hcard
    rw [← hcard] at hnot
    exact hnot hp

/-- Prime field witness in characteristic `0`: over `ℚ`, `(A)` implies `(H)` while `(H)` does
not imply `(A)`, so `(A)` and `(H)` are not independent. -/
theorem rat_not_conditionsIndependent :
    IsPrimeField ℚ ∧ ImpliesAddToHom ℚ ∧ ¬ ImpliesHomToAdd ℚ ∧ ¬ ConditionsIndependent ℚ :=
  ⟨isPrimeField_rat, not_conditionsIndependent_of_isPrimeField isPrimeField_rat⟩

/-- Prime field witness in odd prime characteristic: over `ZMod 3`, `(A)` implies `(H)` while `(H)`
does not imply `(A)`, so `(A)` and `(H)` are not independent. -/
theorem zmod_three_not_conditionsIndependent :
    IsPrimeField (ZMod 3) ∧ ringChar (ZMod 3) ≠ 2 ∧
      ImpliesAddToHom (ZMod 3) ∧ ¬ ImpliesHomToAdd (ZMod 3) ∧
      ¬ ConditionsIndependent (ZMod 3) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpk : IsPrimeField (ZMod 3) := isPrimeField_zmod 3
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ringChar.eq (ZMod 3) 3]
    decide
  exact ⟨hpk, hchar, not_conditionsIndependent_of_isPrimeField hpk⟩

/-- Prime field witness in characteristic `2`: over `ZMod 2`, `(A)` implies `(H)` while `(H)`
does not imply `(A)`, so `(A)` and `(H)` are not independent. -/
theorem zmod_two_not_conditionsIndependent :
    IsPrimeField (ZMod 2) ∧ ringChar (ZMod 2) = 2 ∧
      ImpliesAddToHom (ZMod 2) ∧ ¬ ImpliesHomToAdd (ZMod 2) ∧
      ¬ ConditionsIndependent (ZMod 2) := by
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpk : IsPrimeField (ZMod 2) := isPrimeField_zmod 2
  have hchar : ringChar (ZMod 2) = 2 := ringChar.eq (ZMod 2) 2
  exact ⟨hpk, hchar, not_conditionsIndependent_of_isPrimeField hpk⟩

/-- `GaloisField 3 2` (`𝔽_9`) is not a prime field. -/
theorem galoisField_three_two_not_isPrimeField : ¬ IsPrimeField (GaloisField 3 2) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine not_isPrimeField_of_finite_card_not_prime ?_
  rw [GaloisField.card 3 2 (by decide)]
  decide

/-- Non-prime finite field witness in characteristic `≠ 2`: over `GaloisField 3 2` (`𝔽_9`),
`F` is non-prime of characteristic `3 ≠ 2` and `(A)` and `(H)` are independent. -/
theorem galoisField_three_two_conditionsIndependent :
    ¬ IsPrimeField (GaloisField 3 2) ∧ ringChar (GaloisField 3 2) ≠ 2 ∧
      ConditionsIndependent (GaloisField 3 2) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : ¬ IsPrimeField (GaloisField 3 2) := galoisField_three_two_not_isPrimeField
  have hchar : ringChar (GaloisField 3 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 2) 3]
    decide
  exact ⟨hne, hchar, conditionsIndependent_of_not_isPrimeField hne⟩

/-- `GaloisField 2 2` (`𝔽_4`) is not a prime field. -/
theorem galoisField_two_two_not_isPrimeField : ¬ IsPrimeField (GaloisField 2 2) := by
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine not_isPrimeField_of_finite_card_not_prime ?_
  rw [GaloisField.card 2 2 (by decide)]
  decide

/-- Non-prime finite field witness in characteristic `2`: over `GaloisField 2 2` (`𝔽_4`), `F` is
non-prime of characteristic `2` and `(A)` and `(H)` are independent. -/
theorem galoisField_two_two_conditionsIndependent :
    ¬ IsPrimeField (GaloisField 2 2) ∧ ringChar (GaloisField 2 2) = 2 ∧
      ConditionsIndependent (GaloisField 2 2) := by
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : ¬ IsPrimeField (GaloisField 2 2) := galoisField_two_two_not_isPrimeField
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  exact ⟨hne, hchar, conditionsIndependent_of_not_isPrimeField hne⟩

/-- The rational function field `RatFunc ℚ` (`ℚ(X)`) is not a prime field. -/
theorem ratFunc_rat_not_isPrimeField : ¬ IsPrimeField (RatFunc ℚ) := by
  rw [isPrimeField_iff_iso_rat_or_zmod]
  rintro (h | ⟨p, hp, h⟩)
  · obtain ⟨e⟩ := h
    let q : ℚ := e.symm RatFunc.X
    have hX : RatFunc.X = RatFunc.C q := by
      have h1 : e q = RatFunc.X := e.apply_symm_apply RatFunc.X
      have h2 : e q = (q : RatFunc ℚ) := eq_ratCast e q
      have h3 : (RatFunc.C : ℚ →+* RatFunc ℚ) q = (q : RatFunc ℚ) := eq_ratCast _ q
      exact h1.symm.trans (h2.trans h3.symm)
    have hnum := congrArg RatFunc.num hX
    rw [RatFunc.num_X, RatFunc.num_C] at hnum
    exact Polynomial.X_ne_C q hnum
  · obtain ⟨e⟩ := h
    have hp0 : (p : RatFunc ℚ) = 0 := by
      calc
        (p : RatFunc ℚ) = e (p : ZMod p) := (map_natCast e p).symm
        _ = e 0 := by rw [ZMod.natCast_self]
        _ = 0 := map_zero e
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)

/-- Infinite non-prime field witness in characteristic `0`: over `RatFunc ℚ` (`ℚ(X)`), `F` is
non-prime of characteristic `0` and `(A)` and `(H)` are independent. -/
theorem ratFunc_rat_conditionsIndependent :
    ¬ IsPrimeField (RatFunc ℚ) ∧ ringChar (RatFunc ℚ) = 0 ∧
      ConditionsIndependent (RatFunc ℚ) := by
  have hne : ¬ IsPrimeField (RatFunc ℚ) := ratFunc_rat_not_isPrimeField
  have hchar : ringChar (RatFunc ℚ) = 0 := ringChar.eq_zero
  exact ⟨hne, hchar, conditionsIndependent_of_not_isPrimeField hne⟩

end Witnesses

end Papers.arxiv_2208_12648

end
