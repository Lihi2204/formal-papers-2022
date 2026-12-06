module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Formal Noncommutative Power Series, Resolvent, and Shuffle Identities

This module develops the algebraic identities of Section 2.1 (`\label{sec:shuff gen}`,
lines 165–196), Section 4 (Eq. 31), and Section 4.1 (line 605) of Gowdridge, Dervilis, and
Worden (`arXiv:2209.05169v1`) on the canonical noncommutative formal power series carrier
`TauCeti.WordSeries X R` ($R\langle\langle X \rangle\rangle$):

- Word and letter multiplication lemmas on `TauCeti.WordSeries X R` (`toList_of_pow`,
  `ofMonoidAlgebra`, `coeff_X_mul`, `coeff_mul_X`, `smul_X_eq_monomial`, `monomial_of_pow_one`).
- Two-sided inverse laws, coefficient extraction, power recurrence (Eq. 31), and partial-fraction
  identity for `resolvent a x₀ = TauCeti.WordSeries.invOneSub (a • TauCeti.WordSeries.X x₀)`.
- Shuffle product identities for `TauCeti.WordSeries.shuffleMul` (`⧢`), including unit laws,
  commutativity, associativity (line 605), left and right letter-product recursions (Eq. 7),
  single-letter power shuffles $x^k \shuffle x^{n-k} = \binom{n}{k} x^n$, and the four-letter
  riffle-shuffle expansion $ab \shuffle cd$ (line 189).
-/

@[expose] public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

/-! ### 1. Word and Letter Multiplication on `TauCeti.WordSeries X R` -/

section WordOperations

variable {R X : Type*}

private lemma X_eq_monomial_one [Semiring R] (x : X) :
    (TauCeti.WordSeries.X x : TauCeti.WordSeries X R) =
      TauCeti.WordSeries.monomial (FreeMonoid.of x) 1 := by
  classical
  ext w
  rw [TauCeti.WordSeries.coeff_X, TauCeti.WordSeries.coeff_monomial]

private lemma monomial_one_one [Semiring R] :
    TauCeti.WordSeries.monomial (1 : FreeMonoid X) (1 : R) = 1 := by
  classical
  ext w
  rw [TauCeti.WordSeries.coeff_monomial, TauCeti.WordSeries.coeff_one]

/-- The list representation of the `n`-th power of a single-letter word is `List.replicate n x`. -/
theorem toList_of_pow (x : X) :
    ∀ n : ℕ, ((FreeMonoid.of x) ^ n).toList = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.replicate_succ, toList_of_pow x n]

/-- `R`-linear embedding of finitely supported noncommutative polynomials
`MonoidAlgebra R (FreeMonoid X)` into `TauCeti.WordSeries X R`. -/
noncomputable def ofMonoidAlgebra [Semiring R] :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] TauCeti.WordSeries X R where
  toFun p := TauCeti.WordSeries.mk (fun w ↦ p.coeff w)
  map_add' p q := by
    ext w
    rw [TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_mk,
      TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_mk,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r p := by
    ext w
    rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_mk,
      TauCeti.WordSeries.coeff_mk, RingHom.id_apply,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply]

/-- Coefficient extraction for `ofMonoidAlgebra`. -/
theorem coeff_ofMonoidAlgebra [Semiring R] (p : MonoidAlgebra R (FreeMonoid X))
    (w : FreeMonoid X) :
    TauCeti.WordSeries.coeff w (ofMonoidAlgebra p) = p.coeff w :=
  TauCeti.WordSeries.coeff_mk _ w

/-- Coefficient extraction after left multiplication by a single letter `X x`. -/
theorem coeff_X_mul [Semiring R] [DecidableEq X] (x : X) (f : TauCeti.WordSeries X R)
    (w : FreeMonoid X) :
    TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x * f) =
      match w.toList with
      | [] => 0
      | y :: rest => if y = x then TauCeti.WordSeries.coeff (FreeMonoid.ofList rest) f else 0 := by
  classical
  cases hw : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.toListEquiv.injective hw
    subst hw1
    rw [← TauCeti.WordSeries.constantCoeff_apply, map_mul,
      TauCeti.WordSeries.constantCoeff_X, zero_mul]
  | cons y rest =>
    have hweq : w = FreeMonoid.of y * FreeMonoid.ofList rest := by
      apply FreeMonoid.toListEquiv.injective
      change w.toList = (FreeMonoid.of y * FreeMonoid.ofList rest).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        FreeMonoid.toList_ofList, hw]
    by_cases hyx : y = x
    · subst hyx
      rw [hweq, X_eq_monomial_one, TauCeti.WordSeries.coeff_monomial_mul, one_mul]
      simp only [↓reduceIte]
    · simp only [hyx, ↓reduceIte]
      rw [TauCeti.WordSeries.coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hmul := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      rw [FreeMonoid.toList_mul, hw] at hmul
      have hp1 : p.1 ≠ FreeMonoid.of x := by
        intro h
        rw [h, FreeMonoid.toList_of, List.singleton_append, List.cons.injEq] at hmul
        exact hyx hmul.1.symm
      rw [TauCeti.WordSeries.coeff_X]
      simp only [hp1, ↓reduceIte, zero_mul]

/-- Coefficient extraction after right multiplication by a single letter `X x`. -/
theorem coeff_mul_X [Semiring R] [DecidableEq X] (f : TauCeti.WordSeries X R) (x : X)
    (w : FreeMonoid X) :
    TauCeti.WordSeries.coeff w (f * TauCeti.WordSeries.X x) =
      match w.toList.reverse with
      | [] => 0
      | y :: revRest =>
        if y = x then TauCeti.WordSeries.coeff (FreeMonoid.ofList revRest.reverse) f else 0 := by
  classical
  cases hw : w.toList.reverse with
  | nil =>
    have hnil : w.toList = [] := List.reverse_eq_nil_iff.mp hw
    have hw1 : w = 1 := FreeMonoid.toListEquiv.injective hnil
    subst hw1
    rw [← TauCeti.WordSeries.constantCoeff_apply, map_mul,
      TauCeti.WordSeries.constantCoeff_X, mul_zero]
  | cons y revRest =>
    have hlist : w.toList = revRest.reverse ++ [y] := by
      have := congrArg List.reverse hw
      simpa using this
    have hweq : w = FreeMonoid.ofList revRest.reverse * FreeMonoid.of y := by
      apply FreeMonoid.toListEquiv.injective
      change w.toList = (FreeMonoid.ofList revRest.reverse * FreeMonoid.of y).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of, hlist]
    by_cases hyx : y = x
    · subst hyx
      rw [hweq, X_eq_monomial_one, TauCeti.WordSeries.coeff_mul_monomial, mul_one]
      simp only [↓reduceIte]
    · simp only [hyx, ↓reduceIte]
      rw [TauCeti.WordSeries.coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hmul := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      rw [FreeMonoid.toList_mul, hlist] at hmul
      have hp2 : p.2 ≠ FreeMonoid.of x := by
        intro h
        rw [h, FreeMonoid.toList_of] at hmul
        have hlast := List.append_inj_right' hmul rfl
        rw [List.cons.injEq] at hlast
        exact hyx hlast.1.symm
      rw [TauCeti.WordSeries.coeff_X]
      simp only [hp2, ↓reduceIte, mul_zero]

/-- Scalar multiple of a single letter `a • X x` as a monomial `monomial (of x) a`. -/
theorem smul_X_eq_monomial [Semiring R] (a : R) (x : X) :
    a • (TauCeti.WordSeries.X x : TauCeti.WordSeries X R) =
      TauCeti.WordSeries.monomial (FreeMonoid.of x) a := by
  classical
  ext w
  rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_X, TauCeti.WordSeries.coeff_monomial]
  split_ifs <;> simp

/-- Unit-coefficient single-letter power monomial `(of x₀) ^ n` equals `(X x₀) ^ n`. -/
theorem monomial_of_pow_one [Semiring R] (x₀ : X) :
    ∀ n : ℕ,
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ n) (1 : R) =
        (TauCeti.WordSeries.X x₀) ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    exact monomial_one_one
  | n + 1 => by
    rw [pow_succ, pow_succ, ← one_mul (1 : R), ← TauCeti.WordSeries.monomial_mul_monomial,
      monomial_of_pow_one x₀ n, ← X_eq_monomial_one]

end WordOperations

/-! ### 2. Geometric-Series Resolvent $(1 - a x_0)^{-1}$ -/

section Resolvent

variable {R X : Type*}

private lemma constantCoeff_smul_X [Semiring R] (a : R) (x₀ : X) :
    TauCeti.WordSeries.constantCoeff
        (a • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) = 0 := by
  rw [TauCeti.WordSeries.constantCoeff_apply, TauCeti.WordSeries.coeff_smul,
    TauCeti.WordSeries.coeff_X]
  have hne : (1 : FreeMonoid X) ≠ FreeMonoid.of x₀ := by
    intro h
    have hl := congrArg FreeMonoid.toList h
    simp at hl
  simp [hne]

private lemma smul_X_pow_eq_monomial [Semiring R] (a : R) (x₀ : X) :
    ∀ k : ℕ,
      (a • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) ^ k =
        TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ k) (a ^ k)
  | 0 => by
    rw [pow_zero, pow_zero, pow_zero]
    exact monomial_one_one.symm
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, smul_X_pow_eq_monomial a x₀ k, smul_X_eq_monomial,
      TauCeti.WordSeries.monomial_mul_monomial]

private lemma smul_mul_assoc_ws [Ring R] (a : R) (f g : TauCeti.WordSeries X R) :
    (a • f) * g = a • (f * g) := by
  ext w
  simp [TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_smul, Finset.mul_sum, mul_assoc]

/-- Left inverse identity `(1 - a • X x₀) * resolvent a x₀ = 1` over any ring `R`. -/
theorem one_sub_mul_resolvent [Ring R] (a : R) (x₀ : X) :
    (1 - a • TauCeti.WordSeries.X x₀) * resolvent a x₀ = 1 :=
  TauCeti.WordSeries.one_sub_mul_invOneSub (constantCoeff_smul_X a x₀)

/-- Right inverse identity `resolvent a x₀ * (1 - a • X x₀) = 1` over any ring `R`. -/
theorem resolvent_mul_one_sub [Ring R] (a : R) (x₀ : X) :
    resolvent a x₀ * (1 - a • TauCeti.WordSeries.X x₀) = 1 :=
  TauCeti.WordSeries.invOneSub_mul_one_sub (constantCoeff_smul_X a x₀)

/-- Evaluating `resolvent` at pole parameter `0` yields `1`. -/
@[simp] theorem resolvent_zero [Ring R] (x₀ : X) :
    resolvent (0 : R) x₀ = 1 := by
  ext w
  rw [resolvent_def, zero_smul, TauCeti.WordSeries.coeff_invOneSub, TauCeti.WordSeries.coeff_one]
  by_cases hw : w = 1
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => rw [pow_zero, TauCeti.WordSeries.coeff_one, ite_eq_right hw]
    | succ k => rw [pow_succ, mul_zero, TauCeti.WordSeries.coeff_zero]

/-- Explicit coefficient formula for `resolvent a x₀`. -/
theorem resolvent_coeff [Ring R] [DecidableEq X] (a : R) (x₀ : X) (w : FreeMonoid X) :
    TauCeti.WordSeries.coeff w (resolvent a x₀) =
      if w = (FreeMonoid.of x₀) ^ w.toList.length then a ^ w.toList.length else 0 := by
  rw [resolvent_def, TauCeti.WordSeries.coeff_invOneSub]
  simp_rw [smul_X_pow_eq_monomial, TauCeti.WordSeries.coeff_monomial]
  have hlen_pow : ∀ k : ℕ, ((FreeMonoid.of x₀) ^ k).toList.length = k := fun k ↦ by
    rw [toList_of_pow, List.length_replicate]
  by_cases hw : w = (FreeMonoid.of x₀) ^ w.toList.length
  · have hite : (if w = (FreeMonoid.of x₀) ^ w.toList.length then a ^ w.toList.length else 0) =
        a ^ w.toList.length := ite_eq_left_iff.mpr fun h ↦ absurd hw h
    rw [hite, Finset.sum_eq_single w.toList.length]
    · split_ifs
      rfl
    · intro k _ hkne
      have hne : w ≠ (FreeMonoid.of x₀) ^ k := fun h ↦
        hkne (by
          simpa [hlen_pow] using congrArg (fun u : FreeMonoid X ↦ u.toList.length) h :
            w.toList.length = k).symm
      rw [ite_eq_right hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : w ≠ (FreeMonoid.of x₀) ^ k := by
      intro h
      have hk : w.toList.length = k := by
        simpa [hlen_pow] using congrArg (fun u : FreeMonoid X ↦ u.toList.length) h
      exact hw (hk ▸ h)
    rw [ite_eq_right hne]

/-- Constant coefficient of `resolvent a x₀` equals `1`. -/
@[simp] theorem resolvent_coeff_one [Ring R] (a : R) (x₀ : X) :
    TauCeti.WordSeries.coeff 1 (resolvent a x₀) = 1 := by
  rw [resolvent_def, ← TauCeti.WordSeries.constantCoeff_apply,
    TauCeti.WordSeries.constantCoeff_invOneSub]

/-- Coefficient of `(FreeMonoid.of x₀) ^ n` in `resolvent a x₀` equals `a ^ n`. -/
@[simp] theorem resolvent_coeff_of_pow [Ring R] (a : R) (x₀ : X) (n : ℕ) :
    TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ n) (resolvent a x₀) = a ^ n := by
  classical
  have hlen : ((FreeMonoid.of x₀) ^ n).toList.length = n := by
    rw [toList_of_pow, List.length_replicate]
  rw [resolvent_coeff, hlen]
  simp

/-- Resolvent power identity `(resolvent a x₀) ^ (α + 1) = (resolvent a x₀) ^ α +
a • (X x₀ * (resolvent a x₀) ^ (α + 1))`. -/
theorem resolvent_pow_succ_eq [Ring R] (a : R) (x₀ : X) (α : ℕ) :
    (resolvent a x₀) ^ (α + 1) =
      (resolvent a x₀) ^ α + a • (TauCeti.WordSeries.X x₀ * (resolvent a x₀) ^ (α + 1)) := by
  have h1 : (1 - a • TauCeti.WordSeries.X x₀) * (resolvent a x₀) ^ (α + 1) =
      (resolvent a x₀) ^ α := by
    rw [pow_succ', ← mul_assoc, one_sub_mul_resolvent, one_mul]
  calc
    (resolvent a x₀) ^ (α + 1)
      = ((1 - a • TauCeti.WordSeries.X x₀) + a • TauCeti.WordSeries.X x₀) *
          (resolvent a x₀) ^ (α + 1) := by
      rw [sub_add_cancel, one_mul]
    _ = (1 - a • TauCeti.WordSeries.X x₀) * (resolvent a x₀) ^ (α + 1) +
          a • (TauCeti.WordSeries.X x₀ * (resolvent a x₀) ^ (α + 1)) := by
      rw [add_mul, smul_mul_assoc_ws]
    _ = (resolvent a x₀) ^ α +
          a • (TauCeti.WordSeries.X x₀ * (resolvent a x₀) ^ (α + 1)) := by
      rw [h1]

/-- Partial-fraction identity for distinct resolvents:
`(a - b) • (resolvent a x₀ * X x₀ * resolvent b x₀) = resolvent a x₀ - resolvent b x₀`. -/
theorem resolvent_mul_X_mul_resolvent [CommRing R] (a b : R) (x₀ : X) :
    (a - b) • (resolvent a x₀ * TauCeti.WordSeries.X x₀ * resolvent b x₀) =
      resolvent a x₀ - resolvent b x₀ := by
  have hdiff :
      (1 - b • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) -
        (1 - a • TauCeti.WordSeries.X x₀) =
      (a - b) • TauCeti.WordSeries.X x₀ := by
    rw [sub_smul]
    abel
  calc
    (a - b) • (resolvent a x₀ * TauCeti.WordSeries.X x₀ * resolvent b x₀)
      = resolvent a x₀ * ((a - b) • TauCeti.WordSeries.X x₀) * resolvent b x₀ := by
      rw [← smul_mul_assoc, ← mul_smul_comm]
    _ = resolvent a x₀ * ((1 - b • TauCeti.WordSeries.X x₀) -
          (1 - a • TauCeti.WordSeries.X x₀)) * resolvent b x₀ := by
      rw [hdiff]
    _ = resolvent a x₀ * ((1 - b • TauCeti.WordSeries.X x₀) * resolvent b x₀) -
          (resolvent a x₀ * (1 - a • TauCeti.WordSeries.X x₀)) * resolvent b x₀ := by
      rw [mul_sub, sub_mul, mul_assoc]
    _ = resolvent a x₀ - resolvent b x₀ := by
      rw [one_sub_mul_resolvent, resolvent_mul_one_sub, mul_one, one_mul]

end Resolvent

/-! ### 3. Shuffle Product Identities on `TauCeti.WordSeries.shuffleMul` (`⧢`) -/

section ShuffleIdentities

variable {R X : Type*}

/-- Empty-word shuffle identity `1 ⧢ 1 = 1`. -/
theorem one_shuffleMul_one [CommSemiring R] :
    (1 : TauCeti.WordSeries X R) ⧢ 1 = 1 :=
  TauCeti.WordSeries.one_shuffleMul 1

/-- Left multiplicative identity for the shuffle product: `1 ⧢ f = f`. -/
theorem one_shuffleMul_eq [CommSemiring R] (f : TauCeti.WordSeries X R) :
    1 ⧢ f = f :=
  TauCeti.WordSeries.one_shuffleMul f

/-- Right multiplicative identity for the shuffle product: `f ⧢ 1 = f`. -/
theorem shuffleMul_one_eq [CommSemiring R] (f : TauCeti.WordSeries X R) :
    f ⧢ 1 = f :=
  TauCeti.WordSeries.shuffleMul_one f

/-- Commutativity of the shuffle product: `f ⧢ g = g ⧢ f`. -/
theorem shuffleMul_comm_eq [CommSemiring R] (f g : TauCeti.WordSeries X R) :
    f ⧢ g = g ⧢ f :=
  TauCeti.WordSeries.shuffleMul_comm f g

/-- Associativity of the shuffle product: `(f ⧢ g) ⧢ h = f ⧢ (g ⧢ h)`. -/
theorem shuffleMul_assoc_eq [CommSemiring R] (f g h : TauCeti.WordSeries X R) :
    (f ⧢ g) ⧢ h = f ⧢ (g ⧢ h) :=
  TauCeti.WordSeries.shuffleMul_assoc f g h

/-- Recursive left-letter shuffle product identity:
`(X a * f) ⧢ (X b * g) = X a * (f ⧢ (X b * g)) + X b * ((X a * f) ⧢ g)`. -/
theorem of_mul_shuffleMul_of_mul [CommSemiring R] (a b : X) (f g : TauCeti.WordSeries X R) :
    (TauCeti.WordSeries.X a * f) ⧢ (TauCeti.WordSeries.X b * g) =
      TauCeti.WordSeries.X a * (f ⧢ (TauCeti.WordSeries.X b * g)) +
        TauCeti.WordSeries.X b * ((TauCeti.WordSeries.X a * f) ⧢ g) :=
  TauCeti.WordSeries.X_mul_shuffleMul_X_mul a b f g

private lemma unshuffleSplits_append_singleton (l : List X) (c : X) :
    (List.unshuffleSplits (l ++ [c])).Perm
      ((List.unshuffleSplits l).map (fun p ↦ (p.1 ++ [c], p.2)) ++
        (List.unshuffleSplits l).map (fun p ↦ (p.1, p.2 ++ [c]))) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.unshuffleSplits_cons]
    have h1 := ih.map (fun p : List X × List X ↦ (a :: p.1, p.2))
    have h2 := ih.map (fun p : List X × List X ↦ (p.1, a :: p.2))
    simp only [List.map_append, List.map_map, Function.comp_def] at h1 h2 ⊢
    refine (h1.append h2).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private lemma coeff_ofList_append_singleton_mul_X [Semiring R] [DecidableEq X]
    (u : List X) (c a : X) (f : TauCeti.WordSeries X R) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList (u ++ [c])) (f * TauCeti.WordSeries.X a) =
      if c = a then TauCeti.WordSeries.coeff (FreeMonoid.ofList u) f else 0 := by
  rw [coeff_mul_X]
  simp

/-- Recursive right-letter shuffle product identity:
`(f * X a) ⧢ (g * X b) = (f ⧢ (g * X b)) * X a + ((f * X a) ⧢ g) * X b`. -/
theorem mul_of_shuffleMul_mul_of [CommSemiring R] (f g : TauCeti.WordSeries X R) (a b : X) :
    (f * TauCeti.WordSeries.X a) ⧢ (g * TauCeti.WordSeries.X b) =
      (f ⧢ (g * TauCeti.WordSeries.X b)) * TauCeti.WordSeries.X a +
        ((f * TauCeti.WordSeries.X a) ⧢ g) * TauCeti.WordSeries.X b := by
  classical
  ext w
  obtain ⟨l, rfl⟩ := FreeMonoid.toListEquiv.symm.surjective w
  cases l using List.reverseRecOn with
  | nil =>
    have hw : FreeMonoid.toListEquiv.symm ([] : List X) = 1 := rfl
    rw [hw, TauCeti.WordSeries.coeff_add, coeff_mul_X, coeff_mul_X,
      TauCeti.WordSeries.coeff_shuffleMul]
    simp [coeff_mul_X]
  | append_singleton u c =>
    have hw : FreeMonoid.toListEquiv.symm (u ++ [c]) = FreeMonoid.ofList (u ++ [c]) := rfl
    rw [hw, TauCeti.WordSeries.coeff_add, coeff_mul_X, coeff_mul_X,
      TauCeti.WordSeries.coeff_shuffleMul, FreeMonoid.toList_ofList]
    have hperm := (unshuffleSplits_append_singleton u c).map
      (fun p ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) (f * TauCeti.WordSeries.X a) *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) (g * TauCeti.WordSeries.X b))
    rw [hperm.sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, coeff_ofList_append_singleton_mul_X, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.reverse_reverse]
    have hs1 :
        ((List.unshuffleSplits u).map (fun p ↦
          (if c = a then TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) f else 0) *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) (g * TauCeti.WordSeries.X b))).sum =
        if c = a then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList u) (f ⧢ (g * TauCeti.WordSeries.X b))
        else 0 := by
      by_cases hca : c = a <;> simp [hca, TauCeti.WordSeries.coeff_shuffleMul]
    have hs2 :
        ((List.unshuffleSplits u).map (fun p ↦
          TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) (f * TauCeti.WordSeries.X a) *
            if c = b then TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) g else 0)).sum =
        if c = b then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList u) ((f * TauCeti.WordSeries.X a) ⧢ g)
        else 0 := by
      by_cases hcb : c = b <;> simp [hcb, TauCeti.WordSeries.coeff_shuffleMul]
    rw [hs1, hs2]

private lemma mem_shuffleWords_replicate (x : X) :
    ∀ (k l : ℕ) {z : List X},
      z ∈ List.shuffleWords (List.replicate k x) (List.replicate l x) →
        z = List.replicate (k + l) x
  | 0, l, z, hz => by
    simp [List.shuffleWords_nil_left] at hz
    simpa using hz
  | k + 1, 0, z, hz => by
    simp only [List.replicate_zero, List.shuffleWords_nil_right, List.mem_singleton] at hz
    exact hz
  | k + 1, l + 1, z, hz => by
    rw [List.replicate_succ, List.replicate_succ, List.shuffleWords_cons_cons,
      List.mem_append, List.mem_map, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have ih := mem_shuffleWords_replicate x k (l + 1) hw
      rw [ih, ← List.replicate_succ]
      congr 1
      omega
    · have ih := mem_shuffleWords_replicate x (k + 1) l hw
      rw [ih, ← List.replicate_succ]
      congr 1

private lemma length_shuffleWords_replicate (x : X) :
    ∀ k l : ℕ,
      (List.shuffleWords (List.replicate k x) (List.replicate l x)).length =
        Nat.choose (k + l) k
  | 0, l => by simp [List.shuffleWords_nil_left]
  | k + 1, 0 => by simp [List.shuffleWords_nil_right]
  | k + 1, l + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.shuffleWords_cons_cons,
      List.length_append, List.length_map, List.length_map]
    change ((List.replicate k x).shuffleWords (List.replicate (l + 1) x)).length +
      ((List.replicate (k + 1) x).shuffleWords (List.replicate l x)).length = _
    rw [length_shuffleWords_replicate x k (l + 1),
      length_shuffleWords_replicate x (k + 1) l]
    have hidx : k + (l + 1) = k + l + 1 := by omega
    have hidx2 : k + 1 + l = k + l + 1 := by omega
    have hidx3 : k + 1 + (l + 1) = k + l + 1 + 1 := by omega
    rw [hidx, hidx2, hidx3, Nat.choose_succ_succ (k + l + 1) k]

private lemma count_shuffleWords_replicate [DecidableEq X] (x : X) (k l : ℕ) :
    (List.shuffleWords (List.replicate k x) (List.replicate l x)).count
      (List.replicate (k + l) x) = Nat.choose (k + l) k := by
  have hall : ∀ z ∈ List.shuffleWords (List.replicate k x) (List.replicate l x),
      List.replicate (k + l) x = z := fun _ hz ↦ (mem_shuffleWords_replicate x k l hz).symm
  rw [List.count_eq_length.mpr hall, length_shuffleWords_replicate]

/-- Single-letter power shuffle identity: $x^k \shuffle x^{n-k} = \binom{n}{k} x^n$. -/
theorem of_pow_shuffleMul_of_pow {R : Type*} [CommSemiring R] (x : X)
    {k n : ℕ} (hk : k ≤ n) :
    TauCeti.WordSeries.monomial (FreeMonoid.of x ^ k) (1 : R) ⧢
        TauCeti.WordSeries.monomial (FreeMonoid.of x ^ (n - k)) (1 : R) =
      Nat.choose n k • TauCeti.WordSeries.monomial (FreeMonoid.of x ^ n) (1 : R) := by
  classical
  ext w
  rw [TauCeti.WordSeries.coeff_monomial_shuffleMul_monomial,
    ← Nat.cast_smul_eq_nsmul R, TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_monomial,
    toList_of_pow, toList_of_pow, mul_one, mul_one, smul_eq_mul]
  have hkn : k + (n - k) = n := Nat.add_sub_of_le hk
  by_cases hw : w = FreeMonoid.of x ^ n
  · subst hw
    have hcnt := count_shuffleWords_replicate x k (n - k)
    rw [hkn] at hcnt
    rw [toList_of_pow, hcnt]
    simp
  · simp only [hw, ↓reduceIte, mul_zero]
    have h0 : (List.shuffleWords (List.replicate k x) (List.replicate (n - k) x)).count
        w.toList = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      have heq := mem_shuffleWords_replicate x k (n - k) hmem
      rw [hkn, ← toList_of_pow] at heq
      exact hw (FreeMonoid.toListEquiv.injective heq)
    rw [h0, Nat.cast_zero]

private lemma X_shuffleMul_X_mul [CommSemiring R] (u v w : X) :
    (TauCeti.WordSeries.X u : TauCeti.WordSeries X R) ⧢
        (TauCeti.WordSeries.X v * TauCeti.WordSeries.X w) =
      TauCeti.WordSeries.X u * TauCeti.WordSeries.X v * TauCeti.WordSeries.X w +
        TauCeti.WordSeries.X v * TauCeti.WordSeries.X u * TauCeti.WordSeries.X w +
        TauCeti.WordSeries.X v * TauCeti.WordSeries.X w * TauCeti.WordSeries.X u := by
  have h1 : (TauCeti.WordSeries.X u : TauCeti.WordSeries X R) ⧢ TauCeti.WordSeries.X w =
      TauCeti.WordSeries.X u * TauCeti.WordSeries.X w +
        TauCeti.WordSeries.X w * TauCeti.WordSeries.X u := by
    simpa only [mul_one, one_shuffleMul_eq, shuffleMul_one_eq] using
      of_mul_shuffleMul_of_mul u w (1 : TauCeti.WordSeries X R) 1
  calc
    (TauCeti.WordSeries.X u : TauCeti.WordSeries X R) ⧢
        (TauCeti.WordSeries.X v * TauCeti.WordSeries.X w)
      = (TauCeti.WordSeries.X u * (1 : TauCeti.WordSeries X R)) ⧢
          (TauCeti.WordSeries.X v * TauCeti.WordSeries.X w) := by rw [mul_one]
    _ = TauCeti.WordSeries.X u *
          ((1 : TauCeti.WordSeries X R) ⧢ (TauCeti.WordSeries.X v * TauCeti.WordSeries.X w)) +
        TauCeti.WordSeries.X v *
          ((TauCeti.WordSeries.X u * (1 : TauCeti.WordSeries X R)) ⧢ TauCeti.WordSeries.X w) :=
      of_mul_shuffleMul_of_mul u v 1 (TauCeti.WordSeries.X w)
    _ = TauCeti.WordSeries.X u * (TauCeti.WordSeries.X v * TauCeti.WordSeries.X w) +
          TauCeti.WordSeries.X v * (TauCeti.WordSeries.X u * TauCeti.WordSeries.X w +
            TauCeti.WordSeries.X w * TauCeti.WordSeries.X u) := by
      rw [one_shuffleMul_eq, mul_one, h1]
    _ = TauCeti.WordSeries.X u * TauCeti.WordSeries.X v * TauCeti.WordSeries.X w +
          TauCeti.WordSeries.X v * TauCeti.WordSeries.X u * TauCeti.WordSeries.X w +
          TauCeti.WordSeries.X v * TauCeti.WordSeries.X w * TauCeti.WordSeries.X u := by
      rw [mul_add]
      simp only [mul_assoc, add_assoc]

private lemma X_mul_shuffleMul_X [CommSemiring R] (u v w : X) :
    (TauCeti.WordSeries.X u * TauCeti.WordSeries.X v : TauCeti.WordSeries X R) ⧢
        TauCeti.WordSeries.X w =
      TauCeti.WordSeries.X u * TauCeti.WordSeries.X v * TauCeti.WordSeries.X w +
        TauCeti.WordSeries.X u * TauCeti.WordSeries.X w * TauCeti.WordSeries.X v +
        TauCeti.WordSeries.X w * TauCeti.WordSeries.X u * TauCeti.WordSeries.X v := by
  rw [shuffleMul_comm_eq, X_shuffleMul_X_mul]
  ac_rfl

/-- Four-letter riffle-shuffle expansion:
$ab \shuffle cd = abcd + acbd + acdb + cabd + cadb + cdab$. -/
theorem shuffleMul_example_abcd [CommSemiring R] (a b c d : X) :
    (TauCeti.WordSeries.X a * TauCeti.WordSeries.X b) ⧢
        (TauCeti.WordSeries.X c * TauCeti.WordSeries.X d) =
      (TauCeti.WordSeries.X a * TauCeti.WordSeries.X b *
          TauCeti.WordSeries.X c * TauCeti.WordSeries.X d : TauCeti.WordSeries X R) +
        TauCeti.WordSeries.X a * TauCeti.WordSeries.X c *
          TauCeti.WordSeries.X b * TauCeti.WordSeries.X d +
        TauCeti.WordSeries.X a * TauCeti.WordSeries.X c *
          TauCeti.WordSeries.X d * TauCeti.WordSeries.X b +
        TauCeti.WordSeries.X c * TauCeti.WordSeries.X a *
          TauCeti.WordSeries.X b * TauCeti.WordSeries.X d +
        TauCeti.WordSeries.X c * TauCeti.WordSeries.X a *
          TauCeti.WordSeries.X d * TauCeti.WordSeries.X b +
        TauCeti.WordSeries.X c * TauCeti.WordSeries.X d *
          TauCeti.WordSeries.X a * TauCeti.WordSeries.X b := by
  rw [of_mul_shuffleMul_of_mul a c (TauCeti.WordSeries.X b) (TauCeti.WordSeries.X d),
    X_shuffleMul_X_mul, X_mul_shuffleMul_X, mul_add, mul_add, mul_add, mul_add]
  simp only [mul_assoc, add_assoc]

end ShuffleIdentities

end Papers.arxiv_2209_05169
