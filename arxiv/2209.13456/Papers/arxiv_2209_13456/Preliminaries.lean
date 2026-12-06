module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjiang Qu, Kangquan Li, "More infinite
   classes of APN-like Power Functions", arXiv:2209.13456 (v1),
   https://arxiv.org/abs/2209.13456. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.CharP.ArtinSchreier
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import PaperLib.Algebra.CharP.Two
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Section 2 Preliminaries: Dickson Polynomials, Quadratic Equations, and Subfield Traces

This module formalizes the preliminary results of Section 2 of Longjiang Qu and Kangquan Li,
*"More infinite classes of APN-like Power Functions"* (`arXiv:2209.13456v1`, lines 232–259),
together with shared finite-field subfield cardinality helpers used across Sections 2 and 3:

1. **Dickson polynomials of the first kind (Lemma 2.1)**:
   Waring identity $D_k(x_1 + x_2, x_1 x_2) = x_1^k + x_2^k$ (`dickson_one_eval_add_mul`),
   weighted homogeneity $D_k(b x, b^2 a) = b^k D_k(x, a)$ (`dickson_one_eval_mul_sq`), Dickson's
   permutation criterion over $\mathbb{F}_{2^n}$ (`isPermutation_dickson_one_card_two_pow_iff`), and
   the permutation criterion for $x \mapsto D_k(x, 1)$ on the trace-one inverse set
   $T_1 = \{x \in \mathbb{F}_{2^m}^* \mid \mathrm{Tr}_m(x^{-1}) = 1\}$ by
   $\gcd(k, 2^m + 1) = 1$ (`bijOn_dickson_one_subfieldTraceOneInvSet_iff`,
   `bijOn_dickson_one_traceOneInvSet_iff`).
2. **Characteristic-$2$ quadratic equations and conjugate roots (Lemma 2.2, line 249, and
   Remark 2.3, line 255)**:
   solvability of $x^2 + \alpha x + \beta = 0$ ($\alpha \neq 0$) via
   $\mathrm{Tr}_m(\beta / \alpha^2) = 0$
   (`exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`,
   `exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`), subfield trace identities,
   and conjugate roots in $\mathbb{F}_{2^{2m}} \setminus \mathbb{F}_{2^m}$
   (`quadratic_trace_one_of_not_mem_subfield`, `quadratic_roots_of_trace_one`).
3. **Subfield cardinality helpers**:
   cardinality of the degree-$m$ Frobenius-fixed subfield of $\mathbb{F}_{2^{2m}}$
   (`natCard_frobeniusFixedSubring_eq`, `card_filter_pow_two_pow_eq_self`,
   `card_filter_pow_two_pow_eq_self_and_ne`).

## Main declarations

* `dickson_one_eval_add_mul`, `dickson_one_eval_mul_sq`,
  `isPermutation_dickson_one_card_two_pow_iff`.
* `traceOneInvSet`, `traceOneInvSet_def`, `mem_traceOneInvSet`, `ne_zero_of_mem_traceOneInvSet`,
  `subfieldTraceOneInvSet`, `subfieldTraceOneInvSet_def`, `mem_subfieldTraceOneInvSet`,
  `ne_zero_of_mem_subfieldTraceOneInvSet`.
* `exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`,
  `frobeniusTrace_two_mul_eq_zero_of_pow_eq_self`, `frobeniusTrace_eq_zero_or_one`,
  `frobeniusTrace_sq_eq`, `frobeniusTrace_add_sq_eq_zero`,
  `frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero`,
  `exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`,
  `quadratic_trace_one_of_not_mem_subfield`, `quadratic_roots_of_trace_one`.
* `bijOn_dickson_one_subfieldTraceOneInvSet_iff`, `bijOn_dickson_one_traceOneInvSet_iff`.
* `natCard_frobeniusFixedSubring_eq`, `card_filter_pow_two_pow_eq_self`,
  `card_filter_pow_two_pow_eq_self_and_ne`.

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Section 2 (Preliminaries, lines 232–259):
  * Lemma 2.1: `dickson_one_eval_add_mul`, `dickson_one_eval_mul_sq`,
    `isPermutation_dickson_one_card_two_pow_iff`, `traceOneInvSet`, `subfieldTraceOneInvSet`,
    `bijOn_dickson_one_subfieldTraceOneInvSet_iff`, `bijOn_dickson_one_traceOneInvSet_iff`.
  * Lemma 2.2:
    `exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`,
    `exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`.
  * Remark 2.3: `frobeniusTrace_two_mul_eq_zero_of_pow_eq_self`,
    `frobeniusTrace_eq_zero_or_one`, `frobeniusTrace_sq_eq`, `frobeniusTrace_add_sq_eq_zero`,
    `quadratic_trace_one_of_not_mem_subfield`, `quadratic_roots_of_trace_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13456

open Finset FiniteField Polynomial

/-! ### 1. Dickson Polynomial Identities (Lemma 2.1, Parts 1–3) -/

section DicksonIdentities

variable {R : Type*} [CommRing R]

/-- **Lemma 2.1(1)** (Waring identity for Dickson polynomials of the first
kind): over any commutative ring $R$, $D_k(x_1 + x_2, x_1 x_2) = x_1^k + x_2^k$. -/
theorem dickson_one_eval_add_mul (x₁ x₂ : R) (k : ℕ) :
    (Polynomial.dickson 1 (x₁ * x₂) k).eval (x₁ + x₂) = x₁ ^ k + x₂ ^ k :=
  Polynomial.dickson_one_eval_add rfl k

/-- **Lemma 2.1(2)** (weighted homogeneity of Dickson polynomials of the first
kind): over any commutative ring $R$, $D_k(b x, b^2 a) = b^k D_k(x, a)$. -/
theorem dickson_one_eval_mul_sq (a b x : R) (k : ℕ) :
    (Polynomial.dickson 1 (b ^ 2 * a) k).eval (b * x) =
      b ^ k * (Polynomial.dickson 1 a k).eval x :=
  Polynomial.dickson_sq_mul_eval_mul 1 b x a k

end DicksonIdentities

/-! ### 2. Trace-One Inverse Sets, Quadratic Equations, and Dickson Permutations on $T_1$ -/

section QuadraticAndTrace

/-- **Lemma 2.1(3)** (Dickson's permutation theorem over $\mathbb{F}_{2^n}$):
over a finite field $K$ of cardinality $2^n$, for any nonzero parameter $a \in K^\times$ and degree
$k \in \mathbb{N}$, the Dickson polynomial $D_k(X, a)$ permutes $K$ if and only if
$\gcd(k, 2^{2n} - 1) = 1$. -/
theorem isPermutation_dickson_one_card_two_pow_iff {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) {k : ℕ} {a : K} (ha : a ≠ 0) :
    (Polynomial.dickson 1 a k).IsPermutation ↔ Nat.Coprime k (2 ^ (2 * n) - 1) := by
  rw [isPermutation_dickson_one_iff ha, Nat.card_eq_fintype_card, hcard, ← pow_mul, mul_comm n 2]

/-- The set $T_1 = \{x \in F^* \mid \mathrm{Tr}_m(x^{-1}) = 1\}$ of nonzero elements in a
characteristic-$2$ field $F$ whose inverse has $m$-step absolute Frobenius trace equal to $1$. -/
def traceOneInvSet (F : Type*) [Field F] [CharP F 2] (m : ℕ) : Set F :=
  {x : F | x ≠ 0 ∧ ExpChar.frobeniusTrace F 2 m x⁻¹ = 1}

/-- Definitional expansion of `traceOneInvSet`. -/
theorem traceOneInvSet_def (F : Type*) [Field F] [CharP F 2] (m : ℕ) :
    traceOneInvSet F m = {x : F | x ≠ 0 ∧ ExpChar.frobeniusTrace F 2 m x⁻¹ = 1} := by rfl

/-- Membership characterization for `traceOneInvSet`. -/
@[simp, grind =]
theorem mem_traceOneInvSet {F : Type*} [Field F] [CharP F 2] {m : ℕ} {x : F} :
    x ∈ traceOneInvSet F m ↔ x ≠ 0 ∧ ExpChar.frobeniusTrace F 2 m x⁻¹ = 1 := by exact Iff.rfl

/-- Every element of `traceOneInvSet F m` is nonzero. -/
theorem ne_zero_of_mem_traceOneInvSet {F : Type*} [Field F] [CharP F 2] {m : ℕ} {x : F}
    (hx : x ∈ traceOneInvSet F m) : x ≠ 0 :=
  (mem_traceOneInvSet.mp hx).1

/-- The embedded subfield version
$T_1 = \{x \in K^* \mid x^{2^m} = x \land \mathrm{Tr}_m(x^{-1}) = 1\}$ of the trace-one inverse
set inside an ambient characteristic-$2$ field $K$. -/
def subfieldTraceOneInvSet (K : Type*) [Field K] [CharP K 2] (m : ℕ) : Set K :=
  {x : K | x ^ 2 ^ m = x ∧ x ≠ 0 ∧ ExpChar.frobeniusTrace K 2 m x⁻¹ = 1}

/-- Definitional expansion of `subfieldTraceOneInvSet`. -/
theorem subfieldTraceOneInvSet_def (K : Type*) [Field K] [CharP K 2] (m : ℕ) :
    subfieldTraceOneInvSet K m =
      {x : K | x ^ 2 ^ m = x ∧ x ≠ 0 ∧ ExpChar.frobeniusTrace K 2 m x⁻¹ = 1} := by rfl

/-- Membership characterization for `subfieldTraceOneInvSet`. -/
@[simp, grind =]
theorem mem_subfieldTraceOneInvSet {K : Type*} [Field K] [CharP K 2] {m : ℕ} {x : K} :
    x ∈ subfieldTraceOneInvSet K m ↔
      x ^ 2 ^ m = x ∧ x ≠ 0 ∧ ExpChar.frobeniusTrace K 2 m x⁻¹ = 1 := by exact Iff.rfl

/-- Every element of `subfieldTraceOneInvSet K m` is nonzero. -/
theorem ne_zero_of_mem_subfieldTraceOneInvSet {K : Type*} [Field K] [CharP K 2] {m : ℕ} {x : K}
    (hx : x ∈ subfieldTraceOneInvSet K m) : x ≠ 0 :=
  (mem_subfieldTraceOneInvSet.mp hx).2.1

/-- **Lemma 2.2** (solvability of characteristic-$2$ quadratic
equations via absolute trace): over a finite field $F$ of characteristic $2$ and cardinality $2^m$,
for $\alpha, \beta \in F$ with $\alpha \neq 0$, the quadratic equation $x^2 + \alpha x + \beta = 0$
has a solution in $F$ if and only if $\mathrm{Tr}_m(\beta / \alpha^2) = 0$. -/
theorem exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {m : ℕ} (hcard : Fintype.card F = 2 ^ m) {α : F} (hα : α ≠ 0) (β : F) :
    (∃ x : F, x ^ 2 + α * x + β = 0) ↔ ExpChar.frobeniusTrace F 2 m (β / α ^ 2) = 0 := by
  have heq : (∃ x : F, x ^ 2 + α * x + β = 0) ↔ ∃ x : F, x ^ 2 + α * x = β :=
    exists_congr fun _ ↦ TauCeti.add_eq_zero_iff_eq_of_charTwo F
  rw [heq, Field.exists_sq_add_mul_eq_iff hα β,
    ← ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero 2 hcard (β / α ^ 2)]
  refine exists_congr fun y ↦ ?_
  rw [ExpChar.artinSchreierHom_apply, sub_eq_add_neg, CharTwo.neg_eq]

variable {K : Type*} [Field K] [CharP K 2]

/-- In a field $K$ of characteristic $2$, if $u^{2^m} = u$, then the $(2m)$-step absolute Frobenius
trace $\mathrm{Tr}_{2m}(u)$ vanishes. -/
theorem frobeniusTrace_two_mul_eq_zero_of_pow_eq_self {m : ℕ} {u : K} (hu : u ^ 2 ^ m = u) :
    ExpChar.frobeniusTrace K 2 (2 * m) u = 0 := by
  rw [two_mul, ExpChar.frobeniusTrace_apply, Finset.sum_range_add]
  have hshift : ∑ i ∈ Finset.range m, u ^ 2 ^ (m + i) = ∑ i ∈ Finset.range m, u ^ 2 ^ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_mul, hu]
  rw [hshift, TauCeti.add_self_eq_zero_of_charTwo K]

/-- In a field $K$ of characteristic $2$, if $u^{2^m} = u$, then $\mathrm{Tr}_m(u) \in \{0, 1\}$. -/
theorem frobeniusTrace_eq_zero_or_one {m : ℕ} {u : K} (hu : u ^ 2 ^ m = u) :
    ExpChar.frobeniusTrace K 2 m u = 0 ∨ ExpChar.frobeniusTrace K 2 m u = 1 := by
  have h := ExpChar.artinSchreierHom_frobeniusTrace K 2 m u
  rw [ExpChar.iterateArtinSchreierHom_apply, hu, sub_self, ExpChar.artinSchreierHom_apply,
    sub_eq_zero] at h
  have hfac : ExpChar.frobeniusTrace K 2 m u * (ExpChar.frobeniusTrace K 2 m u - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, h, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- In a field $K$ of characteristic $2$, if $u^{2^m} = u$, then
$\mathrm{Tr}_m(u^2) = \mathrm{Tr}_m(u)$. -/
theorem frobeniusTrace_sq_eq {m : ℕ} {u : K} (hu : u ^ 2 ^ m = u) :
    ExpChar.frobeniusTrace K 2 m (u ^ 2) = ExpChar.frobeniusTrace K 2 m u := by
  have h := ExpChar.frobeniusTrace_artinSchreierHom K 2 m u
  rw [ExpChar.iterateArtinSchreierHom_apply, hu, sub_self, ExpChar.artinSchreierHom_apply,
    map_sub, sub_eq_zero] at h
  exact h

/-- In a field $K$ of characteristic $2$, if $u^{2^m} = u$, then $\mathrm{Tr}_m(u^2 + u) = 0$. -/
theorem frobeniusTrace_add_sq_eq_zero {m : ℕ} {u : K} (hu : u ^ 2 ^ m = u) :
    ExpChar.frobeniusTrace K 2 m (u ^ 2 + u) = 0 := by
  rw [map_add, frobeniusTrace_sq_eq hu, TauCeti.add_self_eq_zero_of_charTwo K]

/-- In a field $K$ of characteristic $2$, if $\alpha^{2^m} = \alpha$, $\alpha \neq 0$, and $x \in K$
satisfies $x^2 + \alpha x + \beta = 0$, then
$\mathrm{Tr}_m(\beta / \alpha^2) = (x^{2^m} + x) / \alpha$. -/
theorem frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero {m : ℕ} {α β x : K}
    (hα_pow : α ^ 2 ^ m = α) (hα : α ≠ 0) (hx : x ^ 2 + α * x + β = 0) :
    ExpChar.frobeniusTrace K 2 m (β / α ^ 2) = (x ^ 2 ^ m + x) / α := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hβ : x ^ 2 + α * x = β := (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hx
  have has : ExpChar.artinSchreierHom K 2 (x / α) = β / α ^ 2 := by
    rw [ExpChar.artinSchreierHom_apply, sub_eq_add_neg, CharTwo.neg_eq, eq_div_iff hα2]
    calc ((x / α) ^ 2 + x / α) * α ^ 2 = (x / α * α) ^ 2 + α * (x / α * α) := by ring
      _ = x ^ 2 + α * x := by rw [div_mul_cancel₀ x hα]
      _ = β := hβ
  rw [← has, ExpChar.frobeniusTrace_artinSchreierHom, ExpChar.iterateArtinSchreierHom_apply,
    sub_eq_add_neg, CharTwo.neg_eq, div_pow, hα_pow, add_div]

/-- **Subfield quadratic solvability criterion inside $\mathbb{F}_{2^{2m}}$**: over a finite field
$K$ of characteristic $2$ and cardinality $2^{2m}$, for $\alpha, \beta \in K$ with
$\alpha^{2^m} = \alpha$, $\beta^{2^m} = \beta$, and $\alpha \neq 0$, the quadratic equation
$x^2 + \alpha x + \beta = 0$ has a solution $x \in K$ satisfying $x^{2^m} = x$ if and only if
$\mathrm{Tr}_m(\beta / \alpha^2) = 0$. -/
theorem exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {α β : K} (hα_pow : α ^ 2 ^ m = α)
    (hβ_pow : β ^ 2 ^ m = β) (hα : α ≠ 0) :
    (∃ x : K, x ^ 2 ^ m = x ∧ x ^ 2 + α * x + β = 0) ↔
      ExpChar.frobeniusTrace K 2 m (β / α ^ 2) = 0 := by
  refine ⟨?_, fun htr ↦ ?_⟩
  · rintro ⟨x, hx_pow, hx_eq⟩
    rw [frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero hα_pow hα hx_eq, hx_pow,
      TauCeti.add_self_eq_zero_of_charTwo K, zero_div]
  · have hu_pow : (β / α ^ 2) ^ 2 ^ m = β / α ^ 2 := by
      rw [div_pow, pow_right_comm, hα_pow, hβ_pow]
    have htr2 : ExpChar.frobeniusTrace K 2 (2 * m) (β / α ^ 2) = 0 :=
      frobeniusTrace_two_mul_eq_zero_of_pow_eq_self hu_pow
    obtain ⟨x, hx⟩ :=
      (exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero hcard hα β).mpr htr2
    refine ⟨x, ?_, hx⟩
    have hdiv := frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero hα_pow hα hx
    rw [htr, eq_comm, div_eq_zero_iff] at hdiv
    exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp (hdiv.resolve_right hα)

/-- **Remark 2.3** (conjugate quadratic package for an element outside
the degree-$m$ subfield): over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$,
for any $x_0 \in K$ with $x_0^{2^m} \neq x_0$, setting $\alpha = x_0 + x_0^{2^m}$ and
$\beta = x_0^{2^m + 1}$ yields $\alpha^{2^m} = \alpha \neq 0$, $\beta^{2^m} = \beta \neq 0$, both
$x_0$ and $x_0^{2^m}$ are roots of $x^2 + \alpha x + \beta = 0$, and
$\mathrm{Tr}_m(\beta / \alpha^2) = 1$. -/
theorem quadratic_trace_one_of_not_mem_subfield [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {x₀ : K} (hx₀ : x₀ ^ 2 ^ m ≠ x₀) :
    let α := x₀ + x₀ ^ 2 ^ m
    let β := x₀ ^ (2 ^ m + 1)
    α ^ 2 ^ m = α ∧
      β ^ 2 ^ m = β ∧
      α ≠ 0 ∧
      β ≠ 0 ∧
      x₀ ^ 2 + α * x₀ + β = 0 ∧
      (x₀ ^ 2 ^ m) ^ 2 + α * x₀ ^ 2 ^ m + β = 0 ∧
      ExpChar.frobeniusTrace K 2 m (β / α ^ 2) = 1 := by
  dsimp only
  have hx₀_2m : (x₀ ^ 2 ^ m) ^ 2 ^ m = x₀ := by
    rw [← pow_mul, ← pow_add, ← two_mul, ← hcard, FiniteField.pow_card]
  have hα_pow : (x₀ + x₀ ^ 2 ^ m) ^ 2 ^ m = x₀ + x₀ ^ 2 ^ m := by
    rw [add_pow_expChar_pow, hx₀_2m, add_comm]
  have hβ_eq : x₀ ^ (2 ^ m + 1) = x₀ * x₀ ^ 2 ^ m := by rw [pow_add, pow_one, mul_comm]
  have hβ_pow : (x₀ ^ (2 ^ m + 1)) ^ 2 ^ m = x₀ ^ (2 ^ m + 1) := by
    rw [hβ_eq, mul_pow, hx₀_2m, mul_comm]
  have hα_ne : x₀ + x₀ ^ 2 ^ m ≠ 0 := fun h0 ↦
    hx₀ ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h0).symm
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀ (by rw [h0, zero_pow (Nat.two_pow_pos m).ne'])
  have hroot₁ : x₀ ^ 2 + (x₀ + x₀ ^ 2 ^ m) * x₀ + x₀ ^ (2 ^ m + 1) = 0 := by
    rw [hβ_eq]
    calc x₀ ^ 2 + (x₀ + x₀ ^ 2 ^ m) * x₀ + x₀ * x₀ ^ 2 ^ m =
        (x₀ ^ 2 + x₀ ^ 2) + (x₀ * x₀ ^ 2 ^ m + x₀ * x₀ ^ 2 ^ m) := by ring
      _ = 0 := by
        rw [TauCeti.add_self_eq_zero_of_charTwo K,
          TauCeti.add_self_eq_zero_of_charTwo K, add_zero]
  have hroot₂ : (x₀ ^ 2 ^ m) ^ 2 + (x₀ + x₀ ^ 2 ^ m) * x₀ ^ 2 ^ m + x₀ ^ (2 ^ m + 1) = 0 := by
    rw [hβ_eq]
    calc (x₀ ^ 2 ^ m) ^ 2 + (x₀ + x₀ ^ 2 ^ m) * x₀ ^ 2 ^ m + x₀ * x₀ ^ 2 ^ m =
        ((x₀ ^ 2 ^ m) ^ 2 + (x₀ ^ 2 ^ m) ^ 2) + (x₀ * x₀ ^ 2 ^ m + x₀ * x₀ ^ 2 ^ m) := by ring
      _ = 0 := by
        rw [TauCeti.add_self_eq_zero_of_charTwo K,
          TauCeti.add_self_eq_zero_of_charTwo K, add_zero]
  have htr : ExpChar.frobeniusTrace K 2 m (x₀ ^ (2 ^ m + 1) / (x₀ + x₀ ^ 2 ^ m) ^ 2) = 1 := by
    rw [frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero hα_pow hα_ne hroot₁,
      add_comm (x₀ ^ 2 ^ m) x₀, div_self hα_ne]
  exact ⟨hα_pow, hβ_pow, hα_ne, pow_ne_zero _ hx₀_ne, hroot₁, hroot₂, htr⟩

/-- **Remark 2.3** (converse conjugate-root and trace-one
characterization): in a field $K$ of characteristic $2$, if $\alpha^{2^m} = \alpha$,
$\beta^{2^m} = \beta$, $\alpha \neq 0$, and $x_0 \in K$ satisfies $x_0^2 + \alpha x_0 + \beta = 0$
with $x_0^{2^m} \neq x_0$, then $x_0 + x_0^{2^m} = \alpha$, $x_0^{2^m + 1} = \beta$, and
$\mathrm{Tr}_m(\beta / \alpha^2) = 1$. -/
theorem quadratic_roots_of_trace_one {m : ℕ} {α β x₀ : K} (hα_pow : α ^ 2 ^ m = α)
    (hβ_pow : β ^ 2 ^ m = β) (hα : α ≠ 0) (hroot : x₀ ^ 2 + α * x₀ + β = 0)
    (hx₀ : x₀ ^ 2 ^ m ≠ x₀) :
    x₀ + x₀ ^ 2 ^ m = α ∧
      x₀ ^ (2 ^ m + 1) = β ∧
      ExpChar.frobeniusTrace K 2 m (β / α ^ 2) = 1 := by
  have hroot₁ : x₀ ^ 2 + α * x₀ = β := (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hroot
  have hroot₂ : (x₀ ^ 2 ^ m) ^ 2 + α * x₀ ^ 2 ^ m = β := by
    have hpow := congrArg (fun z : K ↦ z ^ 2 ^ m) hroot₁
    simpa only [add_pow_expChar_pow, mul_pow, pow_right_comm x₀ 2 (2 ^ m), hα_pow, hβ_pow]
      using hpow
  have hconj := (TauCeti.eq_or_eq_add_of_sq_add_mul_eq_of_charTwo hroot₁ hroot₂).resolve_left hx₀
  have hsum : x₀ + x₀ ^ 2 ^ m = α := by
    rw [hconj, ← add_assoc, TauCeti.add_self_eq_zero_of_charTwo K x₀, zero_add]
  have hprod : x₀ ^ (2 ^ m + 1) = β := by
    rw [pow_add, pow_one, mul_comm, hconj]
    exact CommSemiring.mul_add_eq_of_sq_add_mul_eq hroot₁
  have htr : ExpChar.frobeniusTrace K 2 m (β / α ^ 2) = 1 := by
    rw [frobeniusTrace_div_sq_eq_of_sq_add_mul_add_eq_zero hα_pow hα hroot,
      add_comm (x₀ ^ 2 ^ m) x₀, hsum, div_self hα]
  exact ⟨hsum, hprod, htr⟩

private lemma eq_one_of_pow_eq_one_of_coprime {M : Type*} [Monoid M] {u : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (uk : u ^ k = 1) (un : u ^ n = 1) : u = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one uk) (orderOf_dvd_of_pow_eq_one un)

private lemma ne_zero_of_pow_succ_eq_one {E : Type*} [Field E] {z : E} {n : ℕ}
    (h : z ^ (n + 1) = 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow (Nat.succ_ne_zero n)] at h
  exact zero_ne_one h

private lemma exists_norm_one_rep_of_mem_subfieldTraceOneInvSet [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {x : K} (hx : x ∈ subfieldTraceOneInvSet K m) :
    ∃ z : K, z ^ (2 ^ m + 1) = 1 ∧ z ≠ 1 ∧ z + z⁻¹ = x := by
  rcases mem_subfieldTraceOneInvSet.mp hx with ⟨hx_pow, hx_ne, hx_tr⟩
  have hinv_pow : (x⁻¹) ^ 2 ^ m = x⁻¹ := by rw [inv_pow, hx_pow]
  have htr_sq : ExpChar.frobeniusTrace K 2 m (1 / x ^ 2) = 1 := by
    rw [one_div, ← inv_pow, frobeniusTrace_sq_eq hinv_pow, hx_tr]
  have hinv2_pow : (1 / x ^ 2) ^ 2 ^ m = 1 / x ^ 2 := by
    rw [one_div, ← inv_pow, pow_right_comm, hinv_pow]
  have htr_2m : ExpChar.frobeniusTrace K 2 (2 * m) (1 / x ^ 2) = 0 :=
    frobeniusTrace_two_mul_eq_zero_of_pow_eq_self hinv2_pow
  obtain ⟨z, hz_eq⟩ :=
    (exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero hcard hx_ne 1).mpr htr_2m
  have hz_not_sub : z ^ 2 ^ m ≠ z := fun hz_sub ↦ by
    have h0 := (exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero hcard hx_pow
      (one_pow (2 ^ m)) hx_ne).mp ⟨z, hz_sub, hz_eq⟩
    exact one_ne_zero (htr_sq.symm.trans h0)
  obtain ⟨hsum, hprod, -⟩ :=
    quadratic_roots_of_trace_one hx_pow (one_pow (2 ^ m)) hx_ne hz_eq hz_not_sub
  have hz0 : z ≠ 0 := ne_zero_of_pow_succ_eq_one hprod
  have hz_inv : z ^ 2 ^ m = z⁻¹ :=
    mul_left_cancel₀ hz0 (by rw [← pow_succ', hprod, mul_inv_cancel₀ hz0])
  exact ⟨z, hprod, fun h1 ↦ hz_not_sub (by rw [h1, one_pow]), by rwa [← hz_inv]⟩

private lemma add_inv_mem_subfieldTraceOneInvSet_of_norm_one [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {z : K} (hz_norm : z ^ (2 ^ m + 1) = 1)
    (hz1 : z ≠ 1) :
    z + z⁻¹ ∈ subfieldTraceOneInvSet K m := by
  have hz0 : z ≠ 0 := ne_zero_of_pow_succ_eq_one hz_norm
  have hz_inv : z ^ 2 ^ m = z⁻¹ :=
    mul_left_cancel₀ hz0 (by rw [← pow_succ', hz_norm, mul_inv_cancel₀ hz0])
  have hz_not_sub : z ^ 2 ^ m ≠ z := by
    rw [hz_inv]
    intro hinv
    have hsq1 : z ^ 2 = 1 := by
      calc z ^ 2 = z * z⁻¹ := by rw [sq]; nth_rw 2 [← hinv]
        _ = 1 := mul_inv_cancel₀ hz0
    exact hz1 (CharTwo.eq_of_sq_eq_of_sq_eq hsq1 (one_pow 2))
  obtain ⟨hα_pow, -, hα_ne, -, -, -, htr⟩ :=
    quadratic_trace_one_of_not_mem_subfield hcard hz_not_sub
  rw [hz_inv] at hα_pow hα_ne
  rw [hz_norm, hz_inv] at htr
  rw [mem_subfieldTraceOneInvSet]
  refine ⟨hα_pow, hα_ne, ?_⟩
  have hinv_pow : ((z + z⁻¹)⁻¹) ^ 2 ^ m = (z + z⁻¹)⁻¹ := by rw [inv_pow, hα_pow]
  rw [← frobeniusTrace_sq_eq hinv_pow, inv_pow, ← one_div]
  exact htr

private lemma add_inv_eq_iff {E : Type*} [Field E] {z₁ z₂ : E} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    z₁ + z₁⁻¹ = z₂ + z₂⁻¹ ↔ z₁ = z₂ ∨ z₁ * z₂ = 1 := by
  have hdiff : (z₁ + z₁⁻¹ - (z₂ + z₂⁻¹)) * (z₁ * z₂) = (z₁ - z₂) * (z₁ * z₂ - 1) := by
    field_simp [hz₁, hz₂]
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hz₁ hz₂), hdiff, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

private lemma bijOn_of_mapsTo_of_injOn {α : Type*} [Finite α] {f : α → α} {s : Set α}
    (hmaps : Set.MapsTo f s s) (hinj : Set.InjOn f s) : Set.BijOn f s s := by
  refine ⟨hmaps, hinj, ?_⟩
  let g : s → s := fun x ↦ ⟨f x.1, hmaps x.2⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
    Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val h))
  have hsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  intro y hy
  obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

private lemma bijOn_image_iff_of_injective {α β : Type*} {f : α → α} {g : β → β} {φ : α → β}
    (hφ : Function.Injective φ) (hcomm : ∀ x, φ (f x) = g (φ x)) (s : Set α) :
    Set.BijOn g (φ '' s) (φ '' s) ↔ Set.BijOn f s s := by
  refine ⟨fun hg ↦ ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ h12 ↦ ?_, fun y hy ↦ ?_⟩,
    fun hf ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨x', hx', heq⟩ := hg.mapsTo ⟨x, hx, rfl⟩
    rw [← hcomm] at heq
    rwa [hφ heq] at hx'
  · apply hφ
    apply hg.injOn ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    rw [← hcomm, ← hcomm, h12]
  · obtain ⟨_, ⟨x, hx, rfl⟩, heq⟩ := hg.surjOn ⟨y, hy, rfl⟩
    rw [← hcomm] at heq
    exact ⟨x, hx, hφ heq⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf.mapsTo hx, hcomm x⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [← hcomm, ← hcomm] at heq
    exact congrArg φ (hf.injOn hx₁ hx₂ (hφ heq))
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    exact ⟨φ x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩

/-- **Lemma 2.1(4) (`More_APN-like_Power_Functions.tex:245`, embedded subfield form)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m}$, the map $x \mapsto D_k(x, 1)$
induces a permutation of `subfieldTraceOneInvSet K m` $= \{x \in K^* \mid x^{2^m} = x \land
\mathrm{Tr}_m(x^{-1}) = 1\}$ if and only if $\gcd(k, 2^m + 1) = 1$. -/
theorem bijOn_dickson_one_subfieldTraceOneInvSet_iff [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (k : ℕ) :
    Set.BijOn (fun x : K ↦ (Polynomial.dickson 1 (1 : K) k).eval x)
      (subfieldTraceOneInvSet K m) (subfieldTraceOneInvSet K m) ↔
      Nat.Coprime k (2 ^ m + 1) := by
  refine ⟨fun hbij ↦ ?_, fun hcop ↦ ?_⟩
  · by_contra hnotcop
    obtain ⟨r, hr_prime, hr_dvd_k, hr_dvd_m⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
    let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
    have hr_card : r ∣ Fintype.card Kˣ := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
      have hfac : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
        zify [Nat.one_le_two_pow (n := m), Nat.one_le_two_pow (n := 2 * m)]
        rw [two_mul, pow_add]
        ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hr_dvd_m (2 ^ m - 1)
    have : Fact r.Prime := ⟨hr_prime⟩
    obtain ⟨ζ, hζ_ord⟩ := exists_prime_orderOf_dvd_card r hr_card
    have hζ_ne1 : (ζ : K) ≠ 1 := fun h1 ↦ by
      have hζ1 : ζ = 1 := Units.ext (by simpa using h1)
      exact hr_prime.ne_one ((hζ_ord.symm.trans (congrArg orderOf hζ1)).trans orderOf_one)
    have hζ_norm : (ζ : K) ^ (2 ^ m + 1) = 1 := by
      rcases hr_dvd_m with ⟨c, hc⟩
      rw [hc, pow_mul, ← Units.val_pow_eq_pow_val, ← hζ_ord, pow_orderOf_eq_one, Units.val_one,
        one_pow]
    have hζ_k : (ζ : K) ^ k = 1 := by
      rcases hr_dvd_k with ⟨c, rfl⟩
      rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hζ_ord, pow_orderOf_eq_one, Units.val_one,
        one_pow]
    have hx_mem : (ζ : K) + (ζ : K)⁻¹ ∈ subfieldTraceOneInvSet K m :=
      add_inv_mem_subfieldTraceOneInvSet_of_norm_one hcard hζ_norm hζ_ne1
    have heval : (Polynomial.dickson 1 (1 : K) k).eval ((ζ : K) + (ζ : K)⁻¹) = 0 := by
      rw [Polynomial.dickson_one_eval_add (mul_inv_cancel₀ ζ.ne_zero) k, inv_pow, hζ_k, inv_one,
        TauCeti.add_self_eq_zero_of_charTwo K]
    exact ne_zero_of_mem_subfieldTraceOneInvSet (heval ▸ hbij.mapsTo hx_mem) rfl
  · have hmaps : Set.MapsTo (fun x : K ↦ (Polynomial.dickson 1 (1 : K) k).eval x)
        (subfieldTraceOneInvSet K m) (subfieldTraceOneInvSet K m) := by
      intro x hx
      obtain ⟨z, hz_norm, hz1, rfl⟩ := exists_norm_one_rep_of_mem_subfieldTraceOneInvSet hcard hx
      have hz0 : z ≠ 0 := ne_zero_of_pow_succ_eq_one hz_norm
      change (Polynomial.dickson 1 (1 : K) k).eval (z + z⁻¹) ∈ subfieldTraceOneInvSet K m
      rw [Polynomial.dickson_one_eval_add (mul_inv_cancel₀ hz0) k, inv_pow]
      have hzk_norm : (z ^ k) ^ (2 ^ m + 1) = 1 := by rw [pow_right_comm, hz_norm, one_pow]
      have hzk_ne1 : z ^ k ≠ 1 := fun h1 ↦ hz1 (eq_one_of_pow_eq_one_of_coprime hcop h1 hz_norm)
      exact add_inv_mem_subfieldTraceOneInvSet_of_norm_one hcard hzk_norm hzk_ne1
    have hinj : Set.InjOn (fun x : K ↦ (Polynomial.dickson 1 (1 : K) k).eval x)
        (subfieldTraceOneInvSet K m) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨z₁, hz₁_norm, -, rfl⟩ := exists_norm_one_rep_of_mem_subfieldTraceOneInvSet hcard hx₁
      obtain ⟨z₂, hz₂_norm, -, rfl⟩ := exists_norm_one_rep_of_mem_subfieldTraceOneInvSet hcard hx₂
      have hz₁0 : z₁ ≠ 0 := ne_zero_of_pow_succ_eq_one hz₁_norm
      have hz₂0 : z₂ ≠ 0 := ne_zero_of_pow_succ_eq_one hz₂_norm
      change (Polynomial.dickson 1 (1 : K) k).eval (z₁ + z₁⁻¹) =
        (Polynomial.dickson 1 (1 : K) k).eval (z₂ + z₂⁻¹) at heq
      rw [Polynomial.dickson_one_eval_add (mul_inv_cancel₀ hz₁0) k,
        Polynomial.dickson_one_eval_add (mul_inv_cancel₀ hz₂0) k, inv_pow, inv_pow] at heq
      rcases (add_inv_eq_iff (pow_ne_zero k hz₁0) (pow_ne_zero k hz₂0)).mp heq with hpow | hprod
      · have hu1 : z₁ * z₂⁻¹ = 1 :=
          eq_one_of_pow_eq_one_of_coprime hcop
            (by rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero k hz₂0)])
            (by rw [mul_pow, inv_pow, hz₁_norm, hz₂_norm, inv_one, mul_one])
        have hz_eq : z₁ = z₂ := by
          simpa [inv_mul_cancel_right₀ hz₂0] using congrArg (· * z₂) hu1
        rw [hz_eq]
      · have hu1 : z₁ * z₂ = 1 :=
          eq_one_of_pow_eq_one_of_coprime hcop
            (by rw [mul_pow, hprod])
            (by rw [mul_pow, hz₁_norm, hz₂_norm, mul_one])
        exact (add_inv_eq_iff hz₁0 hz₂0).mpr (Or.inr hu1)
    exact bijOn_of_mapsTo_of_injOn hmaps hinj

/-- **Lemma 2.1(4)**: over a finite field $F$ of characteristic $2$ and
cardinality $2^m$, the map $x \mapsto D_k(x, 1)$ induces a permutation of
`traceOneInvSet F m` $= \{x \in F^* \mid \mathrm{Tr}_m(x^{-1}) = 1\}$ if and only if
$\gcd(k, 2^m + 1) = 1$. -/
theorem bijOn_dickson_one_traceOneInvSet_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (k : ℕ) :
    Set.BijOn (fun x : F ↦ (Polynomial.dickson 1 (1 : F) k).eval x)
      (traceOneInvSet F m) (traceOneInvSet F m) ↔
      Nat.Coprime k (2 ^ m + 1) := by
  let L := Extension F 2 2
  let _ : Fintype L := Fintype.ofFinite L
  have : CharP L 2 := (RingHom.charP_iff (algebraMap F L) (algebraMap F L).injective 2).mp
    (inferInstance : CharP F 2)
  have hcardL : Fintype.card L = 2 ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, natCard_extension F 2 2, Nat.card_eq_fintype_card, hcard,
      ← pow_mul, mul_comm m 2]
  rw [← bijOn_dickson_one_subfieldTraceOneInvSet_iff hcardL k]
  have hmap_tr (x : F) :
      algebraMap F L (ExpChar.frobeniusTrace F 2 m x) =
        ExpChar.frobeniusTrace L 2 m (algebraMap F L x) := by
    simp [ExpChar.frobeniusTrace_apply]
  have hset : subfieldTraceOneInvSet L m = algebraMap F L '' traceOneInvSet F m := by
    ext y
    rw [mem_subfieldTraceOneInvSet, ← hcard,
      TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, rfl⟩, hx0, htr⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_traceOneInvSet]
      refine ⟨fun h0 ↦ hx0 (by rw [h0, map_zero]), ?_⟩
      apply (algebraMap F L).injective
      rw [hmap_tr, map_inv₀, map_one, htr]
    · rintro ⟨x, hx, rfl⟩
      rcases mem_traceOneInvSet.mp hx with ⟨hx0, htr⟩
      refine ⟨⟨x, rfl⟩, (map_ne_zero (algebraMap F L)).mpr hx0, ?_⟩
      rw [← map_inv₀, ← hmap_tr, htr, map_one]
  have hdickson_map (x : F) :
      algebraMap F L ((Polynomial.dickson 1 (1 : F) k).eval x) =
        (Polynomial.dickson 1 (1 : L) k).eval (algebraMap F L x) := by
    have h1 : (algebraMap F L) (1 : F) = (1 : L) := map_one (algebraMap F L)
    rw [← h1, ← Polynomial.map_dickson (algebraMap F L), Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
  rw [hset]
  exact (bijOn_image_iff_of_injective (algebraMap F L).injective hdickson_map
    (traceOneInvSet F m)).symm

end QuadraticAndTrace

/-! ### 3. Subfield Cardinality Helpers in $\mathbb{F}_{2^{2m}}$ -/

section SubfieldCardinality

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$, the Frobenius-fixed
subring $\{x \in K \mid x^{2^m} = x\}$ has cardinality $2^m$. -/
theorem natCard_frobeniusFixedSubring_eq {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) :
    Nat.card (TauCeti.frobeniusFixedSubring K 2 m) = 2 ^ m := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard] at h1
  have hm : 1 ≤ m := by
    by_contra! hm0
    interval_cases m
    norm_num at h1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ψ := ExpChar.iterateArtinSchreierHom K 2 m
  have hker_eq : Nat.card ψ.ker = Nat.card (TauCeti.frobeniusFixedSubring K 2 m) := by
    rw [ExpChar.ker_iterateArtinSchreierHom]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subring.mem_toAddSubgroup)
  have hker_le : Nat.card ψ.ker ≤ 2 ^ m := by
    rw [hker_eq]
    exact ExpChar.natCard_frobeniusFixedSubring_le K 2 hm
  have hx_2m : ∀ x : K, (x ^ 2 ^ m) ^ 2 ^ m = x := fun x ↦ by
    rw [← pow_mul, ← pow_add, ← two_mul, ← hcard, FiniteField.pow_card]
  have hrange_le_ker : ψ.range ≤ ψ.ker := by
    rintro y ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, ExpChar.iterateArtinSchreierHom_apply,
      ExpChar.iterateArtinSchreierHom_apply, sub_eq_add_neg, sub_eq_add_neg,
      CharTwo.neg_eq, CharTwo.neg_eq, add_pow_expChar_pow, hx_2m]
    calc (x + x ^ 2 ^ m) + (x ^ 2 ^ m + x) =
        (x ^ 2 ^ m + x ^ 2 ^ m) + (x + x) := by abel
      _ = 0 := by
        rw [TauCeti.add_self_eq_zero_of_charTwo K, TauCeti.add_self_eq_zero_of_charTwo K, add_zero]
  have hrange_le : Nat.card ψ.range ≤ 2 ^ m :=
    (Nat.card_le_card_of_injective (Set.inclusion hrange_le_ker)
      (Set.inclusion_injective hrange_le_ker)).trans hker_le
  have hmul : Nat.card ψ.ker * Nat.card ψ.range = 2 ^ m * 2 ^ m := by
    rw [AddSubgroup.card_ker_mul_card_range ψ, Nat.card_eq_fintype_card, hcard, two_mul, pow_add]
  rw [← hker_eq]
  refine le_antisymm hker_le ?_
  by_contra! hlt
  have hlt_mul : Nat.card ψ.ker * Nat.card ψ.range < 2 ^ m * 2 ^ m :=
    Nat.mul_lt_mul_of_lt_of_le hlt hrange_le (Nat.two_pow_pos m)
  exact hlt_mul.ne hmul

/-- Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$, the finset
$\{x \in K \mid x^{2^m} = x\}$ has cardinality $2^m$. -/
theorem card_filter_pow_two_pow_eq_self [DecidableEq K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) :
    #(univ.filter fun x : K ↦ x ^ 2 ^ m = x) = 2 ^ m := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    TauCeti.mem_frobeniusFixedSubring.symm)).trans (natCard_frobeniusFixedSubring_eq hcard)

/-- Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$, the finset
$\{x \in K \mid x^{2^m} = x \land x \neq 0 \land x \neq 1\}$ has cardinality $2^m - 2$. -/
theorem card_filter_pow_two_pow_eq_self_and_ne [DecidableEq K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) :
    #(univ.filter fun x : K ↦ x ^ 2 ^ m = x ∧ x ≠ 0 ∧ x ≠ 1) = 2 ^ m - 2 := by
  let S : Finset K := univ.filter fun x : K ↦ x ^ 2 ^ m = x
  have hS : #S = 2 ^ m := card_filter_pow_two_pow_eq_self hcard
  have h0S : (0 : K) ∈ S := by
    simp [S, zero_pow (Nat.two_pow_pos m).ne']
  have h1S : (1 : K) ∈ S.erase 0 :=
    mem_erase.mpr ⟨one_ne_zero, by simp [S]⟩
  have hfilter : (univ.filter fun x : K ↦ x ^ 2 ^ m = x ∧ x ≠ 0 ∧ x ≠ 1) = (S.erase 0).erase 1 := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [hfilter, card_erase_of_mem h1S, card_erase_of_mem h0S, hS]
  rfl

end SubfieldCardinality

end Papers.arxiv_2209_13456

end
