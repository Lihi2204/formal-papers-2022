module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Pal, "Some new classes of (almost)
   perfect $c$-nonlinear permutations", arXiv:2208.01004 (v1), https://arxiv.org/abs/2208.01004.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01004.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Trace

/-!
# The Second Permutation Class $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$

This module formalizes Section 3 (`\label{S3}`, `main.tex:208-275`) of Mohit Pal,
*"Some new classes of (almost) perfect $c$-nonlinear permutations"* (`arXiv:2208.01004v1`):

1. **Polynomial and evaluation definitions**: for $q = 2^t$, $n, t > 0$, and
   $\gamma \in \mathbb{F}_q^\times$, the second class polynomial
   $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ (`secondClassPoly`) and its evaluation map
   (`secondClassFun`).
2. **$c$-derivative fiber equivalence**: for every
   $c \in \mathbb{F}_{q^{2n}}$ with $1 + c \ne 0$ and every $a, b \in \mathbb{F}_{q^{2n}}$,
   solutions $x \in \mathbb{F}_{q^{2n}}$ to ${}_c D_g(a, x) = b$ are in explicit bijection
   (`secondClass_cDerivative_fiberEquiv`) with roots $v \in \mathbb{F}_q$ of the affine equation
   $v C_1 + v + B_1 = 0$, where $C = (1 + c)^{-1}$, $B = C (b + g(a))$,
   $C_1 = \gamma^{-1} \mathrm{Tr}_{q^{2n}/q}((C^{q^4} + C) a^{q^2})$, and
   $B_1 = \gamma^{-1} \mathrm{Tr}_{q^{2n}/q}((B^{q^4} + B) a^{q^2})$.
3. **Permutation property (`main.tex:209`, [Li–Qu–Chen–Li 2018, Theorem 3.2])**: $g$ permutes
   $\mathbb{F}_{q^{2n}}$ (`bijective_secondClassFun`, `isPermutation_secondClassPoly`).
4. **Complete characterization of ${}_c \Delta_g$ and repaired `\label{T2}`**:
   Let $E_4 := \{c \in \mathbb{F}_{q^{2n}} \mid c^{q^4} = c\} = \mathbb{F}_{q^{\gcd(4, 2n)}}$
   (i.e., $\mathbb{F}_{q^4}$ when $n$ is even and $\mathbb{F}_{q^2}$ when $n$ is odd,
   `frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd`).
   * For $c \in E_4 \setminus \mathbb{F}_2$ (and in particular for all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ whenever $n \le 2$), $C^{q^4} + C = 0$ so
     $C_1 = 0$, and $g$ is P$c$N over $\mathbb{F}_{q^{2n}}$ (`isPerfectCNonlinear_secondClassFun`,
     `isPerfectCNonlinear_secondClassFun_of_n_le_two`).
   * For $c \in \mathbb{F}_{q^{2n}} \setminus E_4$ (which is nonempty for every $n \ge 3$),
     $C^{q^4} + C \ne 0$, so there exists $a \in \mathbb{F}_{q^{2n}}$ with $C_1 = 1$, for which
     $v C_1 + v + B_1 = 0$ at $b = g(a)$ becomes $0 = 0$ on all $q = 2^t$ elements
     $v \in \mathbb{F}_q$. Consequently ${}_c \Delta_g = 2^t > 1$
     (`cDiffUniformity_secondClassFun_eq_of_notMem_fq4`,
     `not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`,
     `isPerfectCNonlinear_secondClassFun_iff`,
     `exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`), witnessed concretely on
     `GaloisField 2 6` ($t = 1, n = 3$), `GaloisField 2 8` ($t = 1, n = 4$ even), and
     `GaloisField 2 12` ($t = 2, q = 4 > 2, n = 3$).

## Main declarations

* `Papers.arxiv_2208_01004.secondClassPoly`, `Papers.arxiv_2208_01004.secondClassFun`,
  `Papers.arxiv_2208_01004.eval_secondClassPoly`: polynomial and evaluation definitions for
  $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$.
* `Papers.arxiv_2208_01004.secondClass_cDerivative_fiberEquiv`: explicit bijection between the
  $c$-derivative fiber $\{x \in F \mid {}_c D_g(a, x) = b\}$ and
  $\{v \in \mathbb{F}_q \mid v C_1 + v + B_1 = 0\}$.
* `Papers.arxiv_2208_01004.bijective_secondClassFun`,
  `Papers.arxiv_2208_01004.isPermutation_secondClassPoly`: permutation property of $g$.
* `Papers.arxiv_2208_01004.frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun_of_n_le_two`,
  `Papers.arxiv_2208_01004.cDiffUniformity_secondClassFun_eq_of_notMem_fq4`,
  `Papers.arxiv_2208_01004.not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_secondClassFun_iff`,
  `Papers.arxiv_2208_01004.exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`,
  `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample`,
  `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample_even_galoisField_two_eight`,
  `Papers.arxiv_2208_01004.secondClassFun_erratum_counterexample_galoisField_two_twelve`:
  repaired P$c$N characterization, exact $c$-differential uniformity ${}_c \Delta_g = 2^t$ outside
  $\mathbb{F}_{q^{\gcd(4, 2n)}}$, universal disproof for all $n \ge 3$, and concrete
  counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2208.01004v1`):
  * Section 3 (`\label{S3}`, `main.tex:208-210`): `secondClassPoly`, `secondClassFun`,
    `bijective_secondClassFun`, `isPermutation_secondClassPoly`.
  * Equations `\label{T2E1}`, `\label{T2E3}` (`main.tex:215-274`):
    `secondClass_cDerivative_fiber_iff`, `secondClass_cDerivative_fiberEquiv`.
  * Theorem 3.1 (`\label{T2}`, `main.tex:211-275`): `isPerfectCNonlinear_secondClassFun`,
    `isPerfectCNonlinear_secondClassFun_of_n_le_two`,
    `cDiffUniformity_secondClassFun_eq_of_notMem_fq4`,
    `not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4`,
    `isPerfectCNonlinear_secondClassFun_iff`,
    `exists_not_isPerfectCNonlinear_secondClassFun_of_three_le`,
    `secondClassFun_erratum_counterexample`,
    `secondClassFun_erratum_counterexample_even_galoisField_two_eight`,
    `secondClassFun_erratum_counterexample_galoisField_two_twelve`.

## Formalization Notes

* In Case 3 of the proof of Theorem 3.1 (`\label{T2}`, `main.tex:271-274`, `arXiv:2208.01004v1`),
  the equation $v = v C_1 + B_1$ over $\mathbb{F}_q$ has a unique solution $v \in \mathbb{F}_q$
  if and only if $C_1 \ne 1$. Inside $\mathbb{F}_{q^{2n}}$, the fixed subfield
  $\{c \in \mathbb{F}_{q^{2n}} \mid c^{q^4} = c\}$ equals $\mathbb{F}_{q^{\gcd(4, 2n)}}$
  (that is, $\mathbb{F}_{q^4}$ when $n$ is even and $\mathbb{F}_{q^2}$ when $n$ is odd).
  When $c \in \mathbb{F}_{q^{\gcd(4, 2n)}} \setminus \mathbb{F}_2$ (which covers all
  $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ for $n \le 2$), $C^{q^4} + C = 0$ forces
  $C_1 = 0 \ne 1$ and $g$ is P$c$N; when $c \in \mathbb{F}_{q^{2n}} \setminus
  \mathbb{F}_{q^{\gcd(4, 2n)}}$ (nonempty for every $n \ge 3$), $C^{q^4} + C \ne 0$ and
  surjectivity of $\mathrm{Tr}_{q^{2n}/q}$ yields directions $a \in \mathbb{F}_{q^{2n}}$ with
  $C_1 = 1$, giving ${}_c \Delta_g = q = 2^t > 1$.
-/

public section

namespace Papers.arxiv_2208_01004

open Finset Polynomial TauCeti FiniteField PaperLib.FiniteField

/-! ### 1. Polynomial and Function Definitions for the Second Class $g$ -/

section Definitions

/-- The second class polynomial $g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1}) \in F[X]$
(`main.tex:209,212`). -/
noncomputable def secondClassPoly {F : Type*} [CommSemiring F] (q n : ℕ) (γ : F) : F[X] :=
  C γ * X + (tracePoly F q (2 * n)).comp (X ^ (q ^ 2 + 1))

/-- Definitional unfolding of `secondClassPoly`. -/
theorem secondClassPoly_def {F : Type*} [CommSemiring F] (q n : ℕ) (γ : F) :
    secondClassPoly q n γ =
      C γ * X + (tracePoly F q (2 * n)).comp (X ^ (q ^ 2 + 1)) := by
  rfl

/-- The evaluation map $g(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{q^2+1})$ on $F$
(`main.tex:209,212`). -/
def secondClassFun {F : Type*} [CommSemiring F] (q n : ℕ) (γ x : F) : F :=
  γ * x + traceSum q (2 * n) (x ^ (q ^ 2 + 1))

/-- Definitional unfolding of `secondClassFun`. -/
theorem secondClassFun_def {F : Type*} [CommSemiring F] (q n : ℕ) (γ x : F) :
    secondClassFun q n γ x = γ * x + traceSum q (2 * n) (x ^ (q ^ 2 + 1)) := by
  rfl

/-- Evaluating `secondClassPoly q n γ` at `x` yields `secondClassFun q n γ x`. -/
@[simp, grind =]
theorem eval_secondClassPoly {F : Type*} [CommSemiring F] (q n : ℕ) (γ x : F) :
    (secondClassPoly q n γ).eval x = secondClassFun q n γ x := by
  simp [secondClassPoly, secondClassFun, eval_comp]

end Definitions

/-! ### 2. $c$-Derivative Fiber Equivalence and Permutation Property -/

section FiberEquiv

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

private lemma secondClass_u_eval {t n : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t)
    (C B : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n) (((u + C * v + B) / γ) ^ ((2 ^ t) ^ 2 + 1)) =
      (v ^ 2 * traceSum (2 ^ t) (2 * n) (C ^ ((2 ^ t) ^ 2 + 1)) +
        v * traceSum (2 ^ t) (2 * n) (B * C ^ (2 ^ t) ^ 2 + B ^ (2 ^ t) ^ 2 * C) +
        traceSum (2 ^ t) (2 * n) (B ^ ((2 ^ t) ^ 2 + 1))) / γ ^ 2 := by
  set q := 2 ^ t
  have hγq : γ ^ q = γ := mem_frobeniusFixedSubfield.mp hγ_mem
  have hγq2 : γ ^ q ^ 2 = γ := pow_pow_eq_self_of_pow_eq_self hγq 2
  have hγ_pow : γ ^ (q ^ 2 + 1) = γ ^ 2 := by
    rw [pow_add, pow_one, hγq2, sq]
  have hγ2_inv : ((γ ^ 2)⁻¹) ^ q = (γ ^ 2)⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm 2 q, pow_mul, hγq]
  have huq2 : u ^ q ^ 2 = u := pow_pow_eq_self_of_pow_eq_self hu 2
  have hvq2 : v ^ q ^ 2 = v := pow_pow_eq_self_of_pow_eq_self hv 2
  have h2t : q ^ 2 = 2 ^ (t * 2) := by rw [← pow_mul]
  have hexp : (u + C * v + B) ^ (q ^ 2 + 1) =
      u ^ 2 + ((B + C * v) ^ q ^ 2 + (B + C * v)) * u + v ^ 2 * C ^ (q ^ 2 + 1) +
        v * (B * C ^ q ^ 2 + B ^ q ^ 2 * C) + B ^ (q ^ 2 + 1) := by
    calc (u + C * v + B) ^ (q ^ 2 + 1)
        = (u + (B + C * v)) ^ q ^ 2 * (u + (B + C * v)) := by
            rw [pow_add, pow_one]
            ring
      _ = (u ^ q ^ 2 + (B + C * v) ^ q ^ 2) * (u + (B + C * v)) := by
            rw [h2t, add_pow_expChar_pow (p := 2)]
      _ = u ^ 2 + ((B + C * v) ^ q ^ 2 + (B + C * v)) * u +
            (B + C * v) ^ q ^ 2 * (B + C * v) := by
            rw [huq2]
            ring
      _ = u ^ 2 + ((B + C * v) ^ q ^ 2 + (B + C * v)) * u +
            (B ^ q ^ 2 + C ^ q ^ 2 * v ^ q ^ 2) * (B + C * v) := by
            rw [h2t, add_pow_expChar_pow (p := 2), mul_pow]
      _ = u ^ 2 + ((B + C * v) ^ q ^ 2 + (B + C * v)) * u + v ^ 2 * C ^ (q ^ 2 + 1) +
            v * (B * C ^ q ^ 2 + B ^ q ^ 2 * C) + B ^ (q ^ 2 + 1) := by
            rw [hvq2, pow_add C (q ^ 2) 1, pow_add B (q ^ 2) 1, pow_one, pow_one]
            ring
  rw [div_eq_mul_inv, mul_pow, inv_pow, hγ_pow,
    traceSum_mul_right_of_pow_eq_self (2 * n) _ hγ2_inv, hexp,
    traceSum_add, traceSum_add, traceSum_add, traceSum_add]
  have hu2 : (u ^ 2) ^ q = u ^ 2 := by
    rw [← pow_mul, mul_comm 2 q, pow_mul, hu]
  have hv2 : (v ^ 2) ^ q = v ^ 2 := by
    rw [← pow_mul, mul_comm 2 q, pow_mul, hv]
  have htr1 : traceSum q (2 * n) (u ^ 2) = 0 :=
    traceSum_even_of_pow_eq_self n hu2
  have htr2 : traceSum q (2 * n) (((B + C * v) ^ q ^ 2 + (B + C * v)) * u) = 0 := by
    rw [traceSum_mul_right_of_pow_eq_self (2 * n) _ hu]
    have hBC := pow_card_eq_self_of_natCard hcard (B + C * v)
    rw [traceSum_pow_base_pow_add_self_eq_zero hBC 2, zero_mul]
  rw [htr1, htr2, zero_add, zero_add,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv2,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv, ← div_eq_mul_inv]

omit [Finite F] in
private lemma secondClass_v_eval {t n : ℕ}
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t)
    (C B a : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n)
      ((((u + C * v + B) / γ) ^ (2 ^ t) ^ 4 + (u + C * v + B) / γ) * a ^ (2 ^ t) ^ 2) =
      v * (γ⁻¹ * traceSum (2 ^ t) (2 * n) ((C ^ (2 ^ t) ^ 4 + C) * a ^ (2 ^ t) ^ 2)) +
        γ⁻¹ * traceSum (2 ^ t) (2 * n) ((B ^ (2 ^ t) ^ 4 + B) * a ^ (2 ^ t) ^ 2) := by
  set q := 2 ^ t
  have hγq : γ ^ q = γ := mem_frobeniusFixedSubfield.mp hγ_mem
  have hγq4 : γ ^ q ^ 4 = γ := pow_pow_eq_self_of_pow_eq_self hγq 4
  have hγinv : (γ⁻¹) ^ q = γ⁻¹ := by rw [inv_pow, hγq]
  have huq4 : u ^ q ^ 4 = u := pow_pow_eq_self_of_pow_eq_self hu 4
  have hvq4 : v ^ q ^ 4 = v := pow_pow_eq_self_of_pow_eq_self hv 4
  have hdiff : (((u + C * v + B) / γ) ^ q ^ 4 + (u + C * v + B) / γ) * a ^ q ^ 2 =
      v * (γ⁻¹ * ((C ^ q ^ 4 + C) * a ^ q ^ 2)) + γ⁻¹ * ((B ^ q ^ 4 + B) * a ^ q ^ 2) := by
    have hpow : (u + C * v + B) ^ q ^ 4 = u + C ^ q ^ 4 * v + B ^ q ^ 4 := by
      have h4t : q ^ 4 = 2 ^ (t * 4) := by rw [← pow_mul]
      rw [h4t, add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, ← h4t,
        huq4, hvq4]
    rw [div_pow, hpow, hγq4, ← add_div]
    have hnum : u + C ^ q ^ 4 * v + B ^ q ^ 4 + (u + C * v + B) =
        v * (C ^ q ^ 4 + C) + (B ^ q ^ 4 + B) := by
      linear_combination CharTwo.add_self_eq_zero u
    rw [hnum, div_eq_mul_inv]
    ring
  rw [hdiff, traceSum_add,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv,
    traceSum_mul_left_of_pow_eq_self (2 * n) hγinv,
    traceSum_mul_left_of_pow_eq_self (2 * n) hγinv]

private lemma secondClass_cDerivative_eq_iff {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (γ : F) {c : F} (hc : 1 + c ≠ 0) (a b x : F) :
    cDiffDeriv (secondClassFun (2 ^ t) n γ) c a x = b ↔
      γ * x + traceSum (2 ^ t) (2 * n) (x ^ ((2 ^ t) ^ 2 + 1)) +
        (1 + c)⁻¹ * traceSum (2 ^ t) (2 * n) ((x ^ (2 ^ t) ^ 4 + x) * a ^ (2 ^ t) ^ 2) =
        (1 + c)⁻¹ * (b + secondClassFun (2 ^ t) n γ a) := by
  set q := 2 ^ t
  have h2t : q ^ 2 = 2 ^ (t * 2) := by rw [← pow_mul]
  have hexp : (x + a) ^ (q ^ 2 + 1) =
      x ^ (q ^ 2 + 1) + (x ^ q ^ 2 * a + a ^ q ^ 2 * x) + a ^ (q ^ 2 + 1) := by
    calc (x + a) ^ (q ^ 2 + 1)
        = (x + a) ^ q ^ 2 * (x + a) := by rw [pow_add, pow_one]
      _ = (x ^ q ^ 2 + a ^ q ^ 2) * (x + a) := by rw [h2t, add_pow_expChar_pow (p := 2)]
      _ = x ^ (q ^ 2 + 1) + (x ^ q ^ 2 * a + a ^ q ^ 2 * x) + a ^ (q ^ 2 + 1) := by
          rw [pow_add x (q ^ 2) 1, pow_add a (q ^ 2) 1, pow_one, pow_one]
          ring
  have htr_shift : traceSum q (2 * n) (x ^ q ^ 2 * a + a ^ q ^ 2 * x) =
      traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2) := by
    rw [traceSum_add]
    have h1 := traceSum_pow_base_pow_eq_self (pow_card_eq_self_of_natCard hcard (x ^ q ^ 2 * a)) 2
    have h2 : (x ^ q ^ 2 * a) ^ q ^ 2 = x ^ q ^ 4 * a ^ q ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_add]
    rw [← h1, h2, ← traceSum_add, add_mul, mul_comm (a ^ q ^ 2) x]
  have hgxa : secondClassFun q n γ (x + a) =
      secondClassFun q n γ x + secondClassFun q n γ a +
        traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2) := by
    rw [secondClassFun, hexp, traceSum_add, traceSum_add, htr_shift, secondClassFun,
      secondClassFun]
    ring
  rw [cDiffDeriv_eq_add_of_char_two, hgxa]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hlin : secondClassFun q n γ x + secondClassFun q n γ a +
      traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2) + c * secondClassFun q n γ x = b ↔
      (1 + c) * secondClassFun q n γ x +
        traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2) =
        b + secondClassFun q n γ a := by
    constructor <;> intro h
    · linear_combination h - secondClassFun q n γ a * h2
    · linear_combination h + secondClassFun q n γ a * h2
  rw [hlin, ← mul_right_inj' (inv_ne_zero hc)]
  simp only [secondClassFun, mul_add, inv_mul_cancel_left₀ hc, add_assoc]

/-- **Fiber reduction for the $c$-derivative of the second class $g$**: for $q = 2^t$,
$\gamma \in \mathbb{F}_q^\times$, $1 + c \ne 0$, $C = (1 + c)^{-1}$, and $B = C (b + g(a))$,
the maps $x \mapsto v = \mathrm{Tr}_{q^{2n}/q}((x^{q^4} + x) a^{q^2})$ and
$v \mapsto x = (u(v) + C v + B) / \gamma$ are mutually inverse between solutions $x \in F$ to
${}_c D_g(a, x) = b$ and solutions $v \in \mathbb{F}_q$ to $v C_1 + v + B_1 = 0$. -/
theorem secondClass_cDerivative_fiber_iff {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc : 1 + c ≠ 0) (a b : F) :
    let q := 2 ^ t
    let C := (1 + c)⁻¹
    let B := C * (b + secondClassFun q n γ a)
    let C₁ := γ⁻¹ * traceSum q (2 * n) ((C ^ q ^ 4 + C) * a ^ q ^ 2)
    let B₁ := γ⁻¹ * traceSum q (2 * n) ((B ^ q ^ 4 + B) * a ^ q ^ 2)
    let uOf (v : F) : F :=
      (v ^ 2 * traceSum q (2 * n) (C ^ (q ^ 2 + 1)) +
        v * traceSum q (2 * n) (B * C ^ q ^ 2 + B ^ q ^ 2 * C) +
        traceSum q (2 * n) (B ^ (q ^ 2 + 1))) / γ ^ 2
    (∀ x : F, cDiffDeriv (secondClassFun q n γ) c a x = b →
      let v := traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2)
      (v ∈ frobeniusFixedSubfield F 2 t ∧ v * C₁ + v + B₁ = 0) ∧
        (uOf v + C * v + B) / γ = x) ∧
    (∀ v : F, v ∈ frobeniusFixedSubfield F 2 t → v * C₁ + v + B₁ = 0 →
      let x := (uOf v + C * v + B) / γ
      cDiffDeriv (secondClassFun q n γ) c a x = b ∧
        traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2) = v) := by
  dsimp only
  set q := 2 ^ t
  set C := (1 + c)⁻¹
  set B := C * (b + secondClassFun q n γ a)
  set C₁ := γ⁻¹ * traceSum q (2 * n) ((C ^ q ^ 4 + C) * a ^ q ^ 2)
  set B₁ := γ⁻¹ * traceSum q (2 * n) ((B ^ q ^ 4 + B) * a ^ q ^ 2)
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hγq : γ ^ q = γ := mem_frobeniusFixedSubfield.mp hγ_mem
  let uOf (v : F) : F :=
    (v ^ 2 * traceSum q (2 * n) (C ^ (q ^ 2 + 1)) +
      v * traceSum q (2 * n) (B * C ^ q ^ 2 + B ^ q ^ 2 * C) +
      traceSum q (2 * n) (B ^ (q ^ 2 + 1))) / γ ^ 2
  have huOf_mem : ∀ {v : F}, v ^ q = v → (uOf v) ^ q = uOf v := fun {v} hv ↦ by
    have hγ2q : (γ ^ 2) ^ q = γ ^ 2 := by
      rw [← pow_mul, mul_comm 2 q, pow_mul, hγq]
    have hv2 : (v ^ 2) ^ q = v ^ 2 := by
      rw [← pow_mul, mul_comm 2 q, pow_mul, hv]
    dsimp [uOf]
    rw [div_pow, add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, mul_pow,
      hv2, hv, hγ2q,
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)]
  refine ⟨fun x hx ↦ ?_, fun v hv_mem hv_eq ↦ ?_⟩
  · set v := traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2)
    set u := traceSum q (2 * n) (x ^ (q ^ 2 + 1))
    have hv : v ^ q = v := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hu : u ^ q = u := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hx_eq := (secondClass_cDerivative_eq_iff hcard γ hc a b x).mp hx
    have hx_val : x = (u + C * v + B) / γ := by
      apply mul_left_cancel₀ hγ
      rw [mul_div_cancel₀ _ hγ]
      linear_combination hx_eq - (u + C * v) * h2
    have hv_calc := secondClass_v_eval (n := n) hγ_mem C B a hu hv
    rw [← hx_val] at hv_calc
    have hu_calc : u = uOf v := by
      have h := secondClass_u_eval hcard hγ_mem C B hu hv
      rwa [← hx_val] at h
    refine ⟨⟨mem_frobeniusFixedSubfield.mpr hv, ?_⟩, ?_⟩
    · linear_combination -hv_calc + v * h2
    · change (uOf v + C * v + B) / γ = x
      rw [← hu_calc, ← hx_val]
  · rw [mem_frobeniusFixedSubfield] at hv_mem
    have hu_mem : (uOf v) ^ q = uOf v := huOf_mem hv_mem
    have hu_calc := secondClass_u_eval hcard hγ_mem C B hu_mem hv_mem
    have hv_calc := secondClass_v_eval (n := n) hγ_mem C B a hu_mem hv_mem
    have hv_val : v * C₁ + B₁ = v := by
      linear_combination hv_eq - v * h2
    refine ⟨?_, ?_⟩
    · rw [secondClass_cDerivative_eq_iff hcard γ hc a b, hu_calc, hv_calc, hv_val,
        mul_div_cancel₀ _ hγ]
      change (uOf v + C * v + B) + uOf v + C * v = B
      linear_combination (uOf v + C * v) * h2
    · rw [hv_calc, hv_val]

/-- Solutions $x \in F$ to ${}_c D_g(a, x) = b$ for $g = \mathrm{secondClassFun}\ (2^t)\ n\ \gamma$
are in explicit bijection with roots $v \in \mathbb{F}_q$ of the affine equation
$v C_1 + v + B_1 = 0$. -/
noncomputable def secondClass_cDerivative_fiberEquiv {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc : 1 + c ≠ 0) (a b : F) :
    {x : F // cDiffDeriv (secondClassFun (2 ^ t) n γ) c a x = b} ≃
      {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
        v * (γ⁻¹ * traceSum (2 ^ t) (2 * n)
          (((1 + c)⁻¹ ^ (2 ^ t) ^ 4 + (1 + c)⁻¹) * a ^ (2 ^ t) ^ 2)) + v +
        γ⁻¹ * traceSum (2 ^ t) (2 * n)
          ((((1 + c)⁻¹ * (b + secondClassFun (2 ^ t) n γ a)) ^ (2 ^ t) ^ 4 +
            (1 + c)⁻¹ * (b + secondClassFun (2 ^ t) n γ a)) * a ^ (2 ^ t) ^ 2) = 0} :=
  let q := 2 ^ t
  let C := (1 + c)⁻¹
  let B := C * (b + secondClassFun q n γ a)
  let uOf (v : F) : F :=
    (v ^ 2 * traceSum q (2 * n) (C ^ (q ^ 2 + 1)) +
      v * traceSum q (2 * n) (B * C ^ q ^ 2 + B ^ q ^ 2 * C) +
      traceSum q (2 * n) (B ^ (q ^ 2 + 1))) / γ ^ 2
  let h := secondClass_cDerivative_fiber_iff hcard hγ_mem hγ hc a b
  { toFun := fun ⟨x, hx⟩ ↦
      ⟨traceSum q (2 * n) ((x ^ q ^ 4 + x) * a ^ q ^ 2), (h.1 x hx).1⟩
    invFun := fun ⟨v, hv⟩ ↦
      ⟨(uOf v + C * v + B) / γ, (h.2 v hv.1 hv.2).1⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (h.1 x hx).2
    right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (h.2 v hv.1 hv.2).2 }

/-- The second class $g(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{q^2+1})$ permutes
$\mathbb{F}_{q^{2n}}$ (`main.tex:209`, [Li–Qu–Chen–Li 2018, Theorem 3.2]). -/
theorem bijective_secondClassFun {t n : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0) :
    Function.Bijective (secondClassFun (2 ^ t) n γ) := by
  rw [Function.bijective_iff_existsUnique]
  intro b
  have hc0 : (1 : F) + 0 ≠ 0 := by simp
  have hequiv := secondClass_cDerivative_fiberEquiv hcard hγ_mem hγ hc0 0 b
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  have hq2 : 0 < (2 ^ t) ^ 2 := pow_pos hq 2
  have hv_sub : ∀ v₁ v₂ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v * (γ⁻¹ * traceSum (2 ^ t) (2 * n)
        (((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 4 + (1 + (0 : F))⁻¹) * (0 : F) ^ (2 ^ t) ^ 2)) + v +
      γ⁻¹ * traceSum (2 ^ t) (2 * n)
        ((((1 + (0 : F))⁻¹ * (b + secondClassFun (2 ^ t) n γ 0)) ^ (2 ^ t) ^ 4 +
          (1 + (0 : F))⁻¹ * (b + secondClassFun (2 ^ t) n γ 0)) *
          (0 : F) ^ (2 ^ t) ^ 2) = 0}, v₁ = v₂ := fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ by
    ext
    simp only [zero_pow hq2.ne', mul_zero, traceSum_zero hq,
      zero_add, add_zero] at hv₁ hv₂
    exact hv₁.trans hv₂.symm
  let v₀ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v * (γ⁻¹ * traceSum (2 ^ t) (2 * n)
        (((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 4 + (1 + (0 : F))⁻¹) * (0 : F) ^ (2 ^ t) ^ 2)) + v +
      γ⁻¹ * traceSum (2 ^ t) (2 * n)
        ((((1 + (0 : F))⁻¹ * (b + secondClassFun (2 ^ t) n γ 0)) ^ (2 ^ t) ^ 4 +
          (1 + (0 : F))⁻¹ * (b + secondClassFun (2 ^ t) n γ 0)) *
          (0 : F) ^ (2 ^ t) ^ 2) = 0} :=
    ⟨0, (frobeniusFixedSubfield F 2 t).zero_mem, by
      simp [zero_pow hq2.ne', traceSum_zero hq]⟩
  obtain ⟨x, hx⟩ := hequiv.symm v₀
  refine ⟨x, by simpa [cDiffDeriv_def] using hx, fun y hy ↦ ?_⟩
  have hy' : cDiffDeriv (secondClassFun (2 ^ t) n γ) 0 0 y = b := by
    simpa [cDiffDeriv_def] using hy
  exact congrArg Subtype.val (hequiv.injective (hv_sub (hequiv ⟨y, hy'⟩) (hequiv ⟨x, hx⟩)))

/-- `secondClassPoly (2 ^ t) n γ` is a permutation polynomial over $F$ (`main.tex:209`). -/
theorem isPermutation_secondClassPoly {t n : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0) :
    (secondClassPoly (2 ^ t) n γ).IsPermutation := by
  rw [Polynomial.isPermutation_iff]
  simpa only [eval_secondClassPoly] using bijective_secondClassFun hcard hγ_mem hγ

end FiberEquiv

/-! ### 3. Repaired P$c$N Theorem, Exact $c$-Differential Uniformity, and Disproofs -/

section CDiffUniformity

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

/-- Inside $\mathbb{F}_{q^{2n}}$ ($q = 2^t$) with $n$ odd, the subfield
$\{c \in F \mid c^{q^4} = c\}$ (`frobeniusFixedSubfield F 2 (4 * t)`) coincides with
$\mathbb{F}_{q^2}$ (`frobeniusFixedSubfield F 2 (2 * t)`), because $\gcd(4t, 2nt) = 2t$. -/
theorem frobeniusFixedSubfield_four_mul_eq_two_mul_of_odd {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (hn : Odd n) :
    frobeniusFixedSubfield F 2 (4 * t) = frobeniusFixedSubfield F 2 (2 * t) := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfinrank : Module.finrank (ZMod 2) F = t * (2 * n) := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod, ← pow_mul] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc.symm
  have hgcd : Nat.gcd (4 * t) (Module.finrank (ZMod 2) F) = 2 * t := by
    rw [hfinrank]
    have hcop : Nat.Coprime 2 n := by
      rcases hn with ⟨k, rfl⟩
      rw [Nat.coprime_two_left]
      exact ⟨k, rfl⟩
    calc Nat.gcd (4 * t) (t * (2 * n))
        = Nat.gcd ((2 * t) * 2) ((2 * t) * n) := by ring_nf
      _ = (2 * t) * Nat.gcd 2 n := Nat.gcd_mul_left (2 * t) 2 n
      _ = 2 * t := by rw [hcop.gcd_eq_one, mul_one]
  ext x
  have hiff : ∀ d : ℕ, x ∈ frobeniusFixedSubfield F 2 d ↔
      x ∈ IntermediateField.frobeniusPow (ZMod 2) F d := fun d ↦ by
    rw [mem_frobeniusFixedSubfield, IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  rw [hiff, hiff, IntermediateField.frobeniusPow_eq_gcd (K := ZMod 2) (L := F) (4 * t), hgcd]

/-- **Repaired P$c$N theorem for the second class $g$**: let $q = 2^t$ and
$g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ with $\gamma \in \mathbb{F}_q^\times$. Then
$g$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^{\gcd(4, 2n)}} \setminus
\mathbb{F}_2$ (that is, $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$ with $c^{q^4} = c$). -/
theorem isPerfectCNonlinear_secondClassFun {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc_mem : c ∈ frobeniusFixedSubfield F 2 (4 * t))
    (hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1) :
    IsPerfectCNonlinear F (secondClassFun (2 ^ t) n γ) c := by
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  rw [isPerfectCNonlinear_iff_cDiffUniformity_le_one, cDiffUniformity_le_iff_of_ne_one hc1]
  intro a b
  rw [cDiffCount_eq_card_cDiffDeriv,
    Nat.card_congr (secondClass_cDerivative_fiberEquiv hcard hγ_mem hγ h1c a b)]
  have hC_mem : (1 + c)⁻¹ ∈ frobeniusFixedSubfield F 2 (4 * t) :=
    (frobeniusFixedSubfield F 2 (4 * t)).inv_mem
      ((frobeniusFixedSubfield F 2 (4 * t)).add_mem
        (frobeniusFixedSubfield F 2 (4 * t)).one_mem hc_mem)
  have hCq4 : (1 + c)⁻¹ ^ (2 ^ t) ^ 4 + (1 + c)⁻¹ = 0 := by
    rw [pow_q_fourth_eq_self_of_mem_four_mul hC_mem, CharTwo.add_self_eq_zero]
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  simp only [hCq4, zero_mul, traceSum_zero hq, mul_zero, zero_add]
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ Subtype.ext ?_⟩
  linear_combination hv₁ - hv₂

/-- When $n \le 2$, every $c \in \mathbb{F}_{q^{2n}}$ satisfies $c^{q^4} = c$, so the second class
$g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ with $\gamma \in \mathbb{F}_q^\times$ is P$c$N
over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$. -/
theorem isPerfectCNonlinear_secondClassFun_of_n_le_two {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (hn : n ≤ 2)
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1) :
    IsPerfectCNonlinear F (secondClassFun (2 ^ t) n γ) c := by
  have hc_mem : c ∈ frobeniusFixedSubfield F 2 (4 * t) := by
    have hcard_lt : 1 < Nat.card F := Finite.one_lt_card
    have hn_cases : n = 1 ∨ n = 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hcard] at hcard_lt
      · omega
    rcases hn_cases with rfl | rfl
    · apply frobeniusFixedSubfield_le_of_dvd (m := 2 * t) (k := 4 * t) ⟨2, by ring⟩
      rw [mem_frobeniusFixedSubfield, mul_comm 2 t, pow_mul]
      exact pow_card_eq_self_of_natCard hcard c
    · rw [mem_frobeniusFixedSubfield, mul_comm 4 t, pow_mul]
      exact pow_card_eq_self_of_natCard hcard c
  exact isPerfectCNonlinear_secondClassFun hcard hγ_mem hγ hc_mem hc_not_f2

private lemma exists_traceSum_eq_one {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) :
    ∃ z₀ : F, traceSum (2 ^ t) (2 * n) z₀ = 1 := by
  let E := frobeniusFixedSubfield F 2 t
  have _ : Finite E := Subtype.finite
  have hcard_lt : 1 < Nat.card F := Finite.one_lt_card
  have ht : 0 < t := by
    by_contra ht0
    have ht0' : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ht0)
    simp [ht0', hcard] at hcard_lt
  have hcard' : Nat.card F = 2 ^ (t * (2 * n)) := by rw [hcard, ← pow_mul]
  have hcardE : Nat.card E = 2 ^ t :=
    natCard_frobeniusFixedSubfield_of_dvd hcard' (dvd_mul_right t (2 * n))
  have hfinrank : Module.finrank E F = 2 * n := by
    have hc := Module.natCard_eq_pow_finrank (K := E) (V := F)
    rw [hcard, hcardE] at hc
    exact Nat.pow_right_injective (Nat.one_lt_two_pow ht.ne') hc.symm
  obtain ⟨z₀, hz₀⟩ := Algebra.trace_surjective E F 1
  refine ⟨z₀, ?_⟩
  have htr := traceSum_eq_algebraMap_trace E F z₀
  rw [hcardE, hfinrank, hz₀, map_one] at htr
  exact htr

/-- **Exact $c$-differential uniformity of the second class $g$ outside
$\mathbb{F}_{q^{\gcd(4, 2n)}}$**: let $q = 2^t$ and
$g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ with $\gamma \in \mathbb{F}_q^\times$.
For every $c \in \mathbb{F}_{q^{2n}}$ with $c^{q^4} \ne c$ (equivalently
$c \notin \mathbb{F}_{q^{\gcd(4, 2n)}}$), the $c$-differential uniformity of $g$ is
${}_c \Delta_g = 2^t$. -/
theorem cDiffUniformity_secondClassFun_eq_of_notMem_fq4 {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc_not_fq4 : c ∉ frobeniusFixedSubfield F 2 (4 * t)) :
    cDiffUniformity F (secondClassFun (2 ^ t) n γ) c = 2 ^ t := by
  have hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1 := fun hc1 ↦
    hc_not_fq4 (frobeniusFixedSubfield_le_of_dvd (one_dvd (4 * t)) hc1)
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  have hcard' : Nat.card F = 2 ^ (t * (2 * n)) := by rw [hcard, ← pow_mul]
  have hcardE : Nat.card (frobeniusFixedSubfield F 2 t) = 2 ^ t :=
    natCard_frobeniusFixedSubfield_of_dvd hcard' (dvd_mul_right t (2 * n))
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  apply le_antisymm
  · rw [cDiffUniformity_le_iff_of_ne_one hc1]
    intro a b
    rw [cDiffCount_eq_card_cDiffDeriv,
      Nat.card_congr (secondClass_cDerivative_fiberEquiv hcard hγ_mem hγ h1c a b), ← hcardE]
    exact Nat.card_le_card_of_injective
      (fun x ↦ (⟨x.1, x.2.1⟩ : frobeniusFixedSubfield F 2 t))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : frobeniusFixedSubfield F 2 t ↦ (y : F)) h))
  · set q := 2 ^ t
    set C := (1 + c)⁻¹
    have hCq4_ne : C ^ q ^ 4 + C ≠ 0 := by
      intro h0
      have hC_eq : C ^ 2 ^ (4 * t) = C := by
        have hq4 : C ^ q ^ 4 = C := by linear_combination h0 - C * h2
        rw [mul_comm 4 t, pow_mul]
        exact hq4
      have hC_mem : C ∈ frobeniusFixedSubfield F 2 (4 * t) :=
        mem_frobeniusFixedSubfield.mpr hC_eq
      have hc_eq : C⁻¹ + 1 = c := by
        dsimp [C]
        rw [inv_inv, add_comm (1 : F) c, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      apply hc_not_fq4
      rw [← hc_eq]
      exact (frobeniusFixedSubfield F 2 (4 * t)).add_mem
        ((frobeniusFixedSubfield F 2 (4 * t)).inv_mem hC_mem)
        (frobeniusFixedSubfield F 2 (4 * t)).one_mem
    obtain ⟨z₀, hz₀⟩ := exists_traceSum_eq_one hcard
    have hsurj : Function.Surjective (iterateFrobenius F 2 (2 * t)) :=
      Finite.injective_iff_surjective.mp (iterateFrobenius F 2 (2 * t)).injective
    obtain ⟨a, ha⟩ := hsurj (γ * (C ^ q ^ 4 + C)⁻¹ * z₀)
    have ha_pow : a ^ q ^ 2 = γ * (C ^ q ^ 4 + C)⁻¹ * z₀ := by
      change a ^ (2 ^ t) ^ 2 = _
      rw [← pow_mul, mul_comm t 2]
      exact ha
    let b := secondClassFun q n γ a
    have hC₁ : γ⁻¹ * traceSum q (2 * n) ((C ^ q ^ 4 + C) * a ^ q ^ 2) = 1 := by
      have hmul : (C ^ q ^ 4 + C) * a ^ q ^ 2 = γ * z₀ := by
        rw [ha_pow]
        calc (C ^ q ^ 4 + C) * (γ * (C ^ q ^ 4 + C)⁻¹ * z₀)
            = γ * ((C ^ q ^ 4 + C) * (C ^ q ^ 4 + C)⁻¹) * z₀ := by ring
          _ = γ * z₀ := by rw [mul_inv_cancel₀ hCq4_ne, mul_one]
      have hγq : γ ^ q = γ := mem_frobeniusFixedSubfield.mp hγ_mem
      rw [hmul, traceSum_mul_left_of_pow_eq_self (2 * n) hγq, hz₀, mul_one, inv_mul_cancel₀ hγ]
    have hB : C * (b + secondClassFun q n γ a) = 0 := by
      dsimp [b]
      rw [CharTwo.add_self_eq_zero, mul_zero]
    have hq : 0 < q := pow_pos (by decide) t
    have hq4 : 0 < q ^ 4 := pow_pos hq 4
    have hB₁ : γ⁻¹ * traceSum q (2 * n)
        (((C * (b + secondClassFun q n γ a)) ^ q ^ 4 +
          C * (b + secondClassFun q n γ a)) * a ^ q ^ 2) = 0 := by
      rw [hB, zero_pow hq4.ne', add_zero, zero_mul, traceSum_zero hq, mul_zero]
    have hcard_ab : cDiffCount F (secondClassFun q n γ) c a b = q := by
      rw [cDiffCount_eq_card_cDiffDeriv,
        Nat.card_congr (secondClass_cDerivative_fiberEquiv hcard hγ_mem hγ h1c a b)]
      have heq : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
          v * (γ⁻¹ * traceSum q (2 * n) ((C ^ q ^ 4 + C) * a ^ q ^ 2)) + v +
          γ⁻¹ * traceSum q (2 * n)
            (((C * (b + secondClassFun q n γ a)) ^ q ^ 4 +
              C * (b + secondClassFun q n γ a)) * a ^ q ^ 2) = 0} ≃
          frobeniusFixedSubfield F 2 t :=
        { toFun := fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨v, hv, by
            rw [hC₁, hB₁, mul_one, add_zero, CharTwo.add_self_eq_zero]⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq, hcardE]
    calc q = cDiffCount F (secondClassFun q n γ) c a b := hcard_ab.symm
      _ ≤ cDiffUniformity F (secondClassFun q n γ) c :=
          cDiffCount_le_cDiffUniformity fun h1 ↦ (hc1 h1).elim

/-- For every $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^{\gcd(4, 2n)}}$, the second class
$g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ with $\gamma \in \mathbb{F}_q^\times$ is not
P$c$N over $\mathbb{F}_{q^{2n}}$. -/
theorem not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4 {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc_not_fq4 : c ∉ frobeniusFixedSubfield F 2 (4 * t)) :
    ¬ IsPerfectCNonlinear F (secondClassFun (2 ^ t) n γ) c := by
  rw [isPerfectCNonlinear_def,
    cDiffUniformity_secondClassFun_eq_of_notMem_fq4 hcard hγ_mem hγ hc_not_fq4]
  have ht : 0 < t := by
    by_contra ht0
    have ht0' : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ht0)
    apply hc_not_fq4
    simp [ht0']
  exact (Nat.one_lt_two_pow ht.ne').ne'

/-- **Complete P$c$N characterization for the second class $g$**: for $q = 2^t$,
$\gamma \in \mathbb{F}_q^\times$, and $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_2$,
$g(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{q^2+1})$ is P$c$N over $\mathbb{F}_{q^{2n}}$ iff
$c^{q^4} = c$ (i.e., $c \in \mathbb{F}_{q^{\gcd(4, 2n)}}$). -/
theorem isPerfectCNonlinear_secondClassFun_iff {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0)
    {c : F} (hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1) :
    IsPerfectCNonlinear F (secondClassFun (2 ^ t) n γ) c ↔
      c ∈ frobeniusFixedSubfield F 2 (4 * t) :=
  ⟨fun h ↦ by_contra fun hc ↦
      not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4 hcard hγ_mem hγ hc h,
   fun hc ↦ isPerfectCNonlinear_secondClassFun hcard hγ_mem hγ hc hc_not_f2⟩

/-- **Universal disproof of the unrestricted statement of Theorem 3.1 for all
$n \ge 3$**: for every $t \ge 1$, every $n \ge 3$, every characteristic-$2$ field $F$ of cardinality
$(2^t)^{2n}$, and every $\gamma \in \mathbb{F}_q^\times$, there exists
$c \in F \setminus \mathbb{F}_2$ such that ${}_c \Delta_g = 2^t > 1$ and $g$ is not P$c$N. -/
theorem exists_not_isPerfectCNonlinear_secondClassFun_of_three_le {t n : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (hn : 3 ≤ n)
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 t) (hγ : γ ≠ 0) :
    ∃ c : F, c ∉ frobeniusFixedSubfield F 2 1 ∧
      cDiffUniformity F (secondClassFun (2 ^ t) n γ) c = 2 ^ t ∧
      ¬ IsPerfectCNonlinear F (secondClassFun (2 ^ t) n γ) c := by
  have hcard_lt : 1 < Nat.card F := Finite.one_lt_card
  have ht : 0 < t := by
    by_contra ht0
    have ht0' : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ht0)
    simp [ht0', hcard] at hcard_lt
  have hcard' : Nat.card F = 2 ^ (t * (2 * n)) := by rw [hcard, ← pow_mul]
  have hex : ∃ c : F, c ∉ frobeniusFixedSubfield F 2 (4 * t) := by
    by_contra hall
    push Not at hall
    have hfull : frobeniusFixedSubfield F 2 (4 * t) ≃ F :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hall x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard_eq : Nat.card (frobeniusFixedSubfield F 2 (4 * t)) = 2 ^ (t * (2 * n)) := by
      rw [Nat.card_congr hfull, hcard']
    rw [natCard_frobeniusFixedSubfield_eq_gcd hcard' (4 * t)] at hcard_eq
    have hgcd_eq : Nat.gcd (4 * t) (t * (2 * n)) = t * (2 * n) :=
      Nat.pow_right_injective (by decide : 1 < 2) hcard_eq
    have hle : Nat.gcd (4 * t) (t * (2 * n)) ≤ 4 * t :=
      Nat.gcd_le_left (t * (2 * n)) (by omega)
    have hgt : 4 * t < t * (2 * n) := by nlinarith
    omega
  obtain ⟨c, hc_not_fq4⟩ := hex
  have hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1 := fun hc1 ↦
    hc_not_fq4 (frobeniusFixedSubfield_le_of_dvd (one_dvd (4 * t)) hc1)
  exact ⟨c, hc_not_f2,
    cDiffUniformity_secondClassFun_eq_of_notMem_fq4 hcard hγ_mem hγ hc_not_fq4,
    not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4 hcard hγ_mem hγ hc_not_fq4⟩

/-- **Concrete counterexample on $\mathbb{F}_{2^6}$ (`GaloisField 2 6`)**: with $t = 1$ ($q = 2$),
$n = 3$ (odd, so $\{c \in \mathbb{F}_{2^6} \mid c^{16} = c\} = \mathbb{F}_{2^2}$), and
$\gamma = 1 \in \mathbb{F}_2^\times$, there exists $c \in \mathbb{F}_{2^6} \setminus \mathbb{F}_2$
for which $g(X) = X + \mathrm{Tr}_{2^6/2}(X^5)$ has ${}_c \Delta_g = 2$ and is not P$c$N. -/
theorem secondClassFun_erratum_counterexample :
    Nat.card (GaloisField 2 6) = (2 ^ 1) ^ (2 * 3) ∧
      (1 : GaloisField 2 6) ∈ frobeniusFixedSubfield (GaloisField 2 6) 2 1 ∧
      (1 : GaloisField 2 6) ≠ 0 ∧
      ∃ c : GaloisField 2 6,
        c ∉ frobeniusFixedSubfield (GaloisField 2 6) 2 1 ∧
        cDiffUniformity (GaloisField 2 6)
          (secondClassFun (2 ^ 1) 3 (1 : GaloisField 2 6)) c = 2 ∧
        ¬ IsPerfectCNonlinear (GaloisField 2 6)
          (secondClassFun (2 ^ 1) 3 (1 : GaloisField 2 6)) c := by
  have hcard : Nat.card (GaloisField 2 6) = (2 ^ 1) ^ (2 * 3) :=
    GaloisField.card 2 6 (by decide)
  have hγ_mem : (1 : GaloisField 2 6) ∈ frobeniusFixedSubfield (GaloisField 2 6) 2 1 :=
    (frobeniusFixedSubfield (GaloisField 2 6) 2 1).one_mem
  have hγ : (1 : GaloisField 2 6) ≠ 0 := one_ne_zero
  exact ⟨hcard, hγ_mem, hγ,
    exists_not_isPerfectCNonlinear_secondClassFun_of_three_le hcard (by decide) hγ_mem hγ⟩

/-- **Concrete even-$n$ counterexample on $\mathbb{F}_{2^8}$ (`GaloisField 2 8`)**: with
$t = 1$ ($q = 2$), $n = 4$ (even, so $\mathbb{F}_{q^4} = \mathbb{F}_{16} \subsetneq
\mathbb{F}_{2^8}$), and $\gamma = 1 \in \mathbb{F}_2^\times$, there exists
$c \in \mathbb{F}_{2^8} \setminus \mathbb{F}_{16}$ for which ${}_c \Delta_g = 2$ and $g$ is not
P$c$N. -/
theorem secondClassFun_erratum_counterexample_even_galoisField_two_eight :
    Nat.card (GaloisField 2 8) = (2 ^ 1) ^ (2 * 4) ∧
      (1 : GaloisField 2 8) ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 1 ∧
      (1 : GaloisField 2 8) ≠ 0 ∧
      ∃ c : GaloisField 2 8,
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 4 ∧
        cDiffUniformity (GaloisField 2 8)
          (secondClassFun (2 ^ 1) 4 (1 : GaloisField 2 8)) c = 2 ∧
        ¬ IsPerfectCNonlinear (GaloisField 2 8)
          (secondClassFun (2 ^ 1) 4 (1 : GaloisField 2 8)) c := by
  have hcard8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by decide)
  have hcard : Nat.card (GaloisField 2 8) = (2 ^ 1) ^ (2 * 4) := by rw [hcard8]; decide
  have hγ_mem : (1 : GaloisField 2 8) ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 1 :=
    (frobeniusFixedSubfield (GaloisField 2 8) 2 1).one_mem
  have hγ : (1 : GaloisField 2 8) ≠ 0 := one_ne_zero
  obtain ⟨c, -, hc_not_f16⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 4 < 8)
      (by decide : 4 ∣ 8) (dvd_refl 8)
  exact ⟨hcard, hγ_mem, hγ, c, hc_not_f16,
    cDiffUniformity_secondClassFun_eq_of_notMem_fq4 hcard hγ_mem hγ hc_not_f16,
    not_isPerfectCNonlinear_secondClassFun_of_notMem_fq4 hcard hγ_mem hγ hc_not_f16⟩

/-- **Concrete $q > 2$ counterexample on $\mathbb{F}_{4^6} = \mathbb{F}_{2^{12}}$
(`GaloisField 2 12`)**: with $t = 2$ ($q = 4 > 2$), $n = 3$, and
$\gamma \in \mathbb{F}_4 \setminus \mathbb{F}_2$, there exists
$c \in \mathbb{F}_{4^6} \setminus \mathbb{F}_2$ for which ${}_c \Delta_g = 4$ (so $g$ is neither
P$c$N nor AP$c$N). -/
theorem secondClassFun_erratum_counterexample_galoisField_two_twelve :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 2,
      γ ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 1 ∧
      γ ≠ 0 ∧
      ∃ c : GaloisField 2 12,
        c ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 1 ∧
        cDiffUniformity (GaloisField 2 12) (secondClassFun (2 ^ 2) 3 γ) c = 4 ∧
        ¬ IsPerfectCNonlinear (GaloisField 2 12) (secondClassFun (2 ^ 2) 3 γ) c ∧
        ¬ IsAlmostPerfectCNonlinear (GaloisField 2 12) (secondClassFun (2 ^ 2) 3 γ) c := by
  have hcard12 : Nat.card (GaloisField 2 12) = 2 ^ 12 := GaloisField.card 2 12 (by decide)
  have hcard : Nat.card (GaloisField 2 12) = (2 ^ 2) ^ (2 * 3) := by rw [hcard12]; decide
  obtain ⟨γ, hγ_mem, hγ_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard12 (by decide : 1 < 2)
      (by decide : 1 ∣ 12) (by decide : 2 ∣ 12)
  have hγ_ne : γ ≠ 0 := (ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hγ_not_f2).1
  obtain ⟨c, hc_not_f2, hc_unif, hc_not_pcn⟩ :=
    exists_not_isPerfectCNonlinear_secondClassFun_of_three_le hcard (by decide) hγ_mem hγ_ne
  refine ⟨γ, hγ_mem, hγ_not_f2, hγ_ne, c, hc_not_f2, hc_unif, hc_not_pcn, ?_⟩
  rw [isAlmostPerfectCNonlinear_def, hc_unif]
  decide

end CDiffUniformity

end Papers.arxiv_2208_01004
