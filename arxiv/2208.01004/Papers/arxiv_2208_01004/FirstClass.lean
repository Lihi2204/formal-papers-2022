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

/-!
# The First Permutation Class $f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$

This module formalizes Theorem 2.2 and the permutation property of Section 2
(`main.tex:112-203`) of Mohit Pal, *"Some new classes of (almost) perfect $c$-nonlinear
permutations"* (`arXiv:2208.01004v1`):

1. **Polynomial and evaluation definitions**: for $q = 2^t$, $i, n, t > 0$, and
   $\gamma \in \mathbb{F}_{q^2}^\times$, the first class polynomial
   $f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$ (`firstClassPoly`) and its evaluation
   map (`firstClassFun`).
2. **Permutation property (`main.tex:113`, [Li–Qu–Chen–Li 2018, Theorem 3.1])**: $f$ permutes
   $\mathbb{F}_{q^{2n}}$ (`bijective_firstClassFun`, `isPermutation_firstClassPoly`).
3. **Theorem 2.2 (`\label{T1}`, `main.tex:120-203`)**:
   * (i) $f$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus
     \mathbb{F}_2$ (`isPerfectCNonlinear_firstClassFun`);
   * (ii) when $\gcd(i, t) = 1$, ${}_c \Delta_f \le 2$ for all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$ (`cDiffUniformity_firstClassFun_le_two`,
     combined in `firstClassFun_pcn_and_cDiffUniformity_le_two`).

## Main declarations

* `Papers.arxiv_2208_01004.firstClassPoly`, `Papers.arxiv_2208_01004.firstClassFun`,
  `Papers.arxiv_2208_01004.eval_firstClassPoly`: polynomial and evaluation definitions for
  $f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$.
* `Papers.arxiv_2208_01004.bijective_firstClassFun`,
  `Papers.arxiv_2208_01004.isPermutation_firstClassPoly`: permutation property of $f$.
* `Papers.arxiv_2208_01004.isPerfectCNonlinear_firstClassFun`,
  `Papers.arxiv_2208_01004.cDiffUniformity_firstClassFun_le_two`,
  `Papers.arxiv_2208_01004.firstClassFun_pcn_and_cDiffUniformity_le_two`: Theorem 2.2.

## Source correspondence

* `main.tex` (`arXiv:2208.01004v1`):
  * Section 2, `\label{T1}` (`main.tex:112-203`): `firstClassPoly`, `firstClassFun`,
    `bijective_firstClassFun`, `isPermutation_firstClassPoly`,
    `isPerfectCNonlinear_firstClassFun`, `cDiffUniformity_firstClassFun_le_two`,
    `firstClassFun_pcn_and_cDiffUniformity_le_two`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2208_01004

open Finset Polynomial TauCeti FiniteField PaperLib.FiniteField

section FirstClass

/-- The polynomial $f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)}) \in F[X]$ from
Section 2 (`main.tex:113,121`). -/
noncomputable def firstClassPoly {F : Type*} [CommSemiring F] (q n i : ℕ) (γ : F) : F[X] :=
  C γ * X + (tracePoly F q (2 * n)).comp (X ^ (2 ^ i * (q + 1)))

/-- Definitional unfolding of `firstClassPoly`. -/
theorem firstClassPoly_def {F : Type*} [CommSemiring F] (q n i : ℕ) (γ : F) :
    firstClassPoly q n i γ =
      C γ * X + (tracePoly F q (2 * n)).comp (X ^ (2 ^ i * (q + 1))) := by
  rfl

/-- The evaluation function $f(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{2^i(q+1)})$ on $F$ from
Section 2 (`main.tex:113,121`). -/
def firstClassFun {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) : F :=
  γ * x + traceSum q (2 * n) (x ^ (2 ^ i * (q + 1)))

/-- Definitional unfolding of `firstClassFun`. -/
theorem firstClassFun_def {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) :
    firstClassFun q n i γ x = γ * x + traceSum q (2 * n) (x ^ (2 ^ i * (q + 1))) := by
  rfl

/-- Evaluating `firstClassPoly q n i γ` at `x` yields `firstClassFun q n i γ x`. -/
@[simp, grind =]
theorem eval_firstClassPoly {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) :
    (firstClassPoly q n i γ).eval x = firstClassFun q n i γ x := by
  simp [firstClassPoly, firstClassFun, eval_comp]

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
private lemma gamma_pow_q_add_one_mem_fq {t : ℕ} (i : ℕ) {γ : F}
    (hγ : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    (γ ^ (2 ^ i * (2 ^ t + 1))) ^ 2 ^ t = γ ^ (2 ^ i * (2 ^ t + 1)) := by
  have hγq2 : γ ^ (2 ^ t) ^ 2 = γ := pow_q_sq_eq_self_of_mem_two_mul hγ
  have hγq1 : (γ ^ (2 ^ t + 1)) ^ 2 ^ t = γ ^ (2 ^ t + 1) := by
    rw [pow_add, pow_one, mul_pow, ← pow_mul, ← sq, hγq2, mul_comm]
  rw [mul_comm (2 ^ i), pow_mul, ← pow_mul, mul_comm _ (2 ^ t), pow_mul, hγq1]

private lemma firstClass_u_eval {t n : ℕ} (i : ℕ) (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t))
    (C B : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n) (((u + C * v + B) / γ) ^ (2 ^ i * (2 ^ t + 1))) =
      (v ^ 2 ^ (i + 1) * traceSum (2 ^ t) (2 * n) (C ^ (2 ^ i * (2 ^ t + 1))) +
        v ^ 2 ^ i * traceSum (2 ^ t) (2 * n) ((B * C ^ 2 ^ t + B ^ 2 ^ t * C) ^ 2 ^ i) +
        traceSum (2 ^ t) (2 * n) (B ^ (2 ^ i * (2 ^ t + 1)))) /
        γ ^ (2 ^ i * (2 ^ t + 1)) := by
  set q := 2 ^ t
  have hγq : (γ ^ (2 ^ i * (q + 1))) ^ q = γ ^ (2 ^ i * (q + 1)) :=
    gamma_pow_q_add_one_mem_fq i hγ_mem
  have hγinv : ((γ ^ (2 ^ i * (q + 1)))⁻¹) ^ q = (γ ^ (2 ^ i * (q + 1)))⁻¹ := by
    rw [inv_pow, hγq]
  have hexp1 : (u + C * v + B) ^ (q + 1) =
      u ^ 2 + ((B + C * v) ^ q + (B + C * v)) * u + C ^ (q + 1) * v ^ 2 +
        (B * C ^ q + B ^ q * C) * v + B ^ (q + 1) := by
    calc (u + C * v + B) ^ (q + 1)
        = (u + (B + C * v)) ^ q * (u + (B + C * v)) := by
            rw [pow_add, pow_one]
            ring
      _ = (u ^ q + ((B + C * v) ^ q)) * (u + (B + C * v)) := by
            rw [add_pow_expChar_pow (p := 2)]
      _ = u ^ 2 + ((B + C * v) ^ q + (B + C * v)) * u + (B + C * v) ^ q * (B + C * v) := by
            rw [hu]
            ring
      _ = u ^ 2 + ((B + C * v) ^ q + (B + C * v)) * u +
            (B ^ q + C ^ q * v ^ q) * (B + C * v) := by
            rw [add_pow_expChar_pow (p := 2), mul_pow]
      _ = u ^ 2 + ((B + C * v) ^ q + (B + C * v)) * u + C ^ (q + 1) * v ^ 2 +
            (B * C ^ q + B ^ q * C) * v + B ^ (q + 1) := by
            rw [hv, pow_add C q 1, pow_add B q 1, pow_one, pow_one]
            ring
  have hexp2 : (u + C * v + B) ^ (2 ^ i * (q + 1)) =
      u ^ 2 ^ (i + 1) + (((B + C * v) ^ 2 ^ i) ^ q + (B + C * v) ^ 2 ^ i) * u ^ 2 ^ i +
        v ^ 2 ^ (i + 1) * C ^ (2 ^ i * (q + 1)) +
        v ^ 2 ^ i * (B * C ^ q + B ^ q * C) ^ 2 ^ i + B ^ (2 ^ i * (q + 1)) := by
    rw [mul_comm (2 ^ i), pow_mul, hexp1,
      add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2),
      add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2),
      mul_pow, mul_pow, mul_pow, add_pow_expChar_pow (p := 2) ((B + C * v) ^ q),
      ← pow_mul u 2, ← pow_mul (B + C * v) q, mul_comm q (2 ^ i), pow_mul (B + C * v) (2 ^ i) q,
      ← pow_mul C (q + 1), mul_comm (q + 1) (2 ^ i),
      ← pow_mul v 2, ← pow_mul B (q + 1), mul_comm (q + 1) (2 ^ i), ← pow_succ' 2 i]
    ring
  rw [div_eq_mul_inv, mul_pow, inv_pow,
    traceSum_mul_right_of_pow_eq_self (2 * n) _ hγinv, hexp2,
    traceSum_add, traceSum_add, traceSum_add, traceSum_add]
  have hu2 : (u ^ 2 ^ (i + 1)) ^ q = u ^ 2 ^ (i + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, hu]
  have hu_pow : (u ^ 2 ^ i) ^ q = u ^ 2 ^ i := by
    rw [← pow_mul, mul_comm, pow_mul, hu]
  have hv2 : (v ^ 2 ^ (i + 1)) ^ q = v ^ 2 ^ (i + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, hv]
  have hv_pow : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by
    rw [← pow_mul, mul_comm, pow_mul, hv]
  have htr1 : traceSum q (2 * n) (u ^ 2 ^ (i + 1)) = 0 :=
    traceSum_even_of_pow_eq_self n hu2
  have htr2 : traceSum q (2 * n)
      ((((B + C * v) ^ 2 ^ i) ^ q + (B + C * v) ^ 2 ^ i) * u ^ 2 ^ i) = 0 := by
    rw [traceSum_mul_right_of_pow_eq_self (2 * n) _ hu_pow]
    have hBC := pow_card_eq_self_of_natCard hcard ((B + C * v) ^ 2 ^ i)
    have hzero := traceSum_pow_base_pow_add_self_eq_zero hBC 1
    rw [pow_one] at hzero
    rw [hzero, zero_mul]
  rw [htr1, htr2, zero_add, zero_add,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv2,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv_pow, ← div_eq_mul_inv]

omit [Finite F] in
private lemma firstClass_v_eval {t n i : ℕ}
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t))
    (C B a : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n)
      (((((u + C * v + B) / γ) ^ (2 ^ t) ^ 2 + (u + C * v + B) / γ) * a ^ 2 ^ t) ^ 2 ^ i) =
      v ^ 2 ^ i *
        traceSum (2 ^ t) (2 * n) ((((C ^ (2 ^ t) ^ 2 + C) * a ^ 2 ^ t) / γ) ^ 2 ^ i) +
      traceSum (2 ^ t) (2 * n) ((((B ^ (2 ^ t) ^ 2 + B) * a ^ 2 ^ t) / γ) ^ 2 ^ i) := by
  set q := 2 ^ t
  have hγq2 : γ ^ q ^ 2 = γ := pow_q_sq_eq_self_of_mem_two_mul hγ_mem
  have huq2 : u ^ q ^ 2 = u := pow_pow_eq_self_of_pow_eq_self hu 2
  have hvq2 : v ^ q ^ 2 = v := pow_pow_eq_self_of_pow_eq_self hv 2
  have hdiff : ((u + C * v + B) / γ) ^ q ^ 2 + (u + C * v + B) / γ =
      v * ((C ^ q ^ 2 + C) / γ) + (B ^ q ^ 2 + B) / γ := by
    have hpow : (u + C * v + B) ^ q ^ 2 = u + C ^ q ^ 2 * v + B ^ q ^ 2 := by
      have h2t : q ^ 2 = 2 ^ (t * 2) := by rw [← pow_mul]
      rw [h2t, add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, ← h2t,
        huq2, hvq2]
    rw [div_pow, hpow, hγq2, ← add_div]
    have hnum : u + C ^ q ^ 2 * v + B ^ q ^ 2 + (u + C * v + B) =
        v * (C ^ q ^ 2 + C) + (B ^ q ^ 2 + B) := by
      linear_combination CharTwo.add_self_eq_zero u
    rw [hnum, add_div, mul_div_assoc]
  have h1 : (((u + C * v + B) / γ) ^ q ^ 2 + (u + C * v + B) / γ) * a ^ q =
      v * (((C ^ q ^ 2 + C) * a ^ q) / γ) + ((B ^ q ^ 2 + B) * a ^ q) / γ := by
    rw [hdiff]
    ring
  have hdiff_a : ((((u + C * v + B) / γ) ^ q ^ 2 + (u + C * v + B) / γ) * a ^ q) ^ 2 ^ i =
      v ^ 2 ^ i * (((C ^ q ^ 2 + C) * a ^ q) / γ) ^ 2 ^ i +
        (((B ^ q ^ 2 + B) * a ^ q) / γ) ^ 2 ^ i := by
    rw [h1, add_pow_expChar_pow (p := 2), mul_pow]
  have hv_pow : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by
    rw [← pow_mul, mul_comm, pow_mul, hv]
  rw [hdiff_a, traceSum_add, traceSum_mul_left_of_pow_eq_self (2 * n) hv_pow]

private lemma firstClass_cDerivative_eq_iff {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (γ : F) {c : F} (hc : 1 + c ≠ 0) (a b x : F) :
    cDiffDeriv (firstClassFun (2 ^ t) n i γ) c a x = b ↔
      γ * x + traceSum (2 ^ t) (2 * n) (x ^ (2 ^ i * (2 ^ t + 1))) +
        (1 + c)⁻¹ * traceSum (2 ^ t) (2 * n)
          (((x ^ (2 ^ t) ^ 2 + x) * a ^ 2 ^ t) ^ 2 ^ i) =
        (1 + c)⁻¹ * (b + firstClassFun (2 ^ t) n i γ a) := by
  set q := 2 ^ t
  have hexp : (x + a) ^ (2 ^ i * (q + 1)) =
      x ^ (2 ^ i * (q + 1)) + (x ^ q * a + a ^ q * x) ^ 2 ^ i + a ^ (2 ^ i * (q + 1)) := by
    have hq1 : (x + a) ^ (q + 1) = x ^ (q + 1) + (x ^ q * a + a ^ q * x) + a ^ (q + 1) := by
      calc (x + a) ^ (q + 1)
          = (x + a) ^ q * (x + a) := by rw [pow_add, pow_one]
        _ = (x ^ q + a ^ q) * (x + a) := by rw [add_pow_expChar_pow (p := 2)]
        _ = x ^ (q + 1) + (x ^ q * a + a ^ q * x) + a ^ (q + 1) := by
            rw [pow_add x q 1, pow_add a q 1, pow_one, pow_one]
            ring
    rw [mul_comm (2 ^ i), pow_mul, hq1, add_pow_expChar_pow (p := 2),
      add_pow_expChar_pow (p := 2), ← pow_mul, ← pow_mul, mul_comm _ (2 ^ i)]
  have htr_shift : traceSum q (2 * n) ((x ^ q * a + a ^ q * x) ^ 2 ^ i) =
      traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) := by
    rw [add_pow_expChar_pow (p := 2), traceSum_add]
    have h1 := traceSum_pow_eq_self (pow_card_eq_self_of_natCard hcard ((x ^ q * a) ^ 2 ^ i))
    have h2 : ((x ^ q * a) ^ 2 ^ i) ^ q = (x ^ q ^ 2 * a ^ q) ^ 2 ^ i := by
      rw [← pow_mul, mul_comm (2 ^ i) q, pow_mul, mul_pow, ← pow_mul, ← sq]
    rw [← h1, h2, ← traceSum_add, ← add_pow_expChar_pow (p := 2), add_mul, mul_comm (a ^ q) x]
  have hfxa : firstClassFun q n i γ (x + a) =
      firstClassFun q n i γ x + firstClassFun q n i γ a +
        traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) := by
    rw [firstClassFun, hexp, traceSum_add, traceSum_add, htr_shift, firstClassFun, firstClassFun]
    ring
  rw [cDiffDeriv_eq_add_of_char_two, hfxa]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hlin : firstClassFun q n i γ x + firstClassFun q n i γ a +
      traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) + c * firstClassFun q n i γ x = b ↔
      (1 + c) * firstClassFun q n i γ x +
        traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) =
        b + firstClassFun q n i γ a := by
    constructor <;> intro h
    · linear_combination h - firstClassFun q n i γ a * h2
    · linear_combination h + firstClassFun q n i γ a * h2
  rw [hlin, ← mul_right_inj' (inv_ne_zero hc)]
  simp only [firstClassFun, mul_add, inv_mul_cancel_left₀ hc, add_assoc]

/-- Solutions $x \in F$ to ${}_c D_f(a, x) = b$ for
$f = \mathrm{firstClassFun}\ (2^t)\ n\ i\ \gamma$ are in bijection with roots $v \in \mathbb{F}_q$
of the trinomial $v^{2^i} C_1 + v + B_1 = 0$. -/
private noncomputable def firstClass_cDerivative_fiberEquiv {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    {c : F} (hc : 1 + c ≠ 0) (a b : F) :
    {x : F // cDiffDeriv (firstClassFun (2 ^ t) n i γ) c a x = b} ≃
      {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
        v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
          (((((1 + c)⁻¹ ^ (2 ^ t) ^ 2 + (1 + c)⁻¹) * a ^ 2 ^ t) / γ) ^ 2 ^ i) + v +
        traceSum (2 ^ t) (2 * n)
          ((((((1 + c)⁻¹ * (b + firstClassFun (2 ^ t) n i γ a)) ^ (2 ^ t) ^ 2 +
            (1 + c)⁻¹ * (b + firstClassFun (2 ^ t) n i γ a)) * a ^ 2 ^ t) / γ) ^ 2 ^ i) = 0} := by
  set q := 2 ^ t
  set C := (1 + c)⁻¹
  set B := C * (b + firstClassFun q n i γ a)
  set C₁ := traceSum q (2 * n) ((((C ^ q ^ 2 + C) * a ^ q) / γ) ^ 2 ^ i)
  set B₁ := traceSum q (2 * n) ((((B ^ q ^ 2 + B) * a ^ q) / γ) ^ 2 ^ i)
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let uOf (v : F) : F :=
    (v ^ 2 ^ (i + 1) * traceSum q (2 * n) (C ^ (2 ^ i * (q + 1))) +
      v ^ 2 ^ i * traceSum q (2 * n) ((B * C ^ q + B ^ q * C) ^ 2 ^ i) +
      traceSum q (2 * n) (B ^ (2 ^ i * (q + 1)))) / γ ^ (2 ^ i * (q + 1))
  have huOf_mem : ∀ {v : F}, v ^ q = v → (uOf v) ^ q = uOf v := fun {v} hv ↦ by
    have hγq := gamma_pow_q_add_one_mem_fq i hγ_mem
    have hv2 : (v ^ 2 ^ (i + 1)) ^ q = v ^ 2 ^ (i + 1) := by
      rw [← pow_mul, mul_comm, pow_mul, hv]
    have hv1 : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by
      rw [← pow_mul, mul_comm, pow_mul, hv]
    dsimp [uOf]
    rw [div_pow, add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, mul_pow,
      hv2, hv1, hγq,
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)]
  refine
    { toFun := fun ⟨x, hx⟩ ↦
        let v := traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i)
        ⟨v, ?_⟩
      invFun := fun ⟨v, hv_mem, hv_eq⟩ ↦
        ⟨(uOf v + C * v + B) / γ, ?_⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨v, hv_mem, hv_eq⟩ ↦ Subtype.ext ?_ }
  · have hv : (traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i)) ^ q =
        traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) :=
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hu : (traceSum q (2 * n) (x ^ (2 ^ i * (q + 1)))) ^ q =
        traceSum q (2 * n) (x ^ (2 ^ i * (q + 1))) :=
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hx_eq := (firstClass_cDerivative_eq_iff hcard γ hc a b x).mp hx
    have hx_val : x = (traceSum q (2 * n) (x ^ (2 ^ i * (q + 1))) +
        C * traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) + B) / γ := by
      apply mul_left_cancel₀ hγ
      rw [mul_div_cancel₀ _ hγ]
      linear_combination hx_eq -
        (traceSum q (2 * n) (x ^ (2 ^ i * (q + 1))) +
          C * traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i)) * h2
    refine ⟨mem_frobeniusFixedSubfield.mpr hv, ?_⟩
    have hv_calc := firstClass_v_eval (n := n) (i := i) hγ_mem C B a hu hv
    rw [← hx_val] at hv_calc
    linear_combination -hv_calc +
      traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i) * h2
  · rw [mem_frobeniusFixedSubfield] at hv_mem
    have hu_mem : (uOf v) ^ q = uOf v := huOf_mem hv_mem
    rw [firstClass_cDerivative_eq_iff hcard γ hc a b]
    have hu_calc := firstClass_u_eval i hcard hγ_mem C B hu_mem hv_mem
    have hv_calc := firstClass_v_eval (n := n) (i := i) hγ_mem C B a hu_mem hv_mem
    have hv_val : v ^ 2 ^ i * C₁ + B₁ = v := by
      linear_combination hv_eq - v * h2
    rw [hu_calc, hv_calc, hv_val, mul_div_cancel₀ _ hγ]
    change (uOf v + C * v + B) + uOf v + C * v = B
    linear_combination (uOf v + C * v) * h2
  · dsimp only
    set v := traceSum q (2 * n) (((x ^ q ^ 2 + x) * a ^ q) ^ 2 ^ i)
    set u := traceSum q (2 * n) (x ^ (2 ^ i * (q + 1)))
    have hv : v ^ q = v := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hu : u ^ q = u := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hx_eq := (firstClass_cDerivative_eq_iff hcard γ hc a b x).mp hx
    have hx_val : x = (u + C * v + B) / γ := by
      apply mul_left_cancel₀ hγ
      rw [mul_div_cancel₀ _ hγ]
      linear_combination hx_eq - (u + C * v) * h2
    have hu_calc : u = uOf v := by
      have h := firstClass_u_eval i hcard hγ_mem C B hu hv
      rwa [← hx_val] at h
    change (uOf v + C * v + B) / γ = x
    rw [← hu_calc, ← hx_val]
  · dsimp only
    rw [mem_frobeniusFixedSubfield] at hv_mem
    have hu_mem : (uOf v) ^ q = uOf v := huOf_mem hv_mem
    have hv_calc := firstClass_v_eval (n := n) (i := i) hγ_mem C B a hu_mem hv_mem
    rw [hv_calc]
    linear_combination hv_eq - v * h2

/-- The first class $f(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{2^i(q+1)})$ permutes
$\mathbb{F}_{q^{2n}}$ (`main.tex:113`, [Li–Qu–Chen–Li 2018, Theorem 3.1]). -/
theorem bijective_firstClassFun {t n i : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0) :
    Function.Bijective (firstClassFun (2 ^ t) n i γ) := by
  rw [Function.bijective_iff_existsUnique]
  intro b
  have hc0 : (1 : F) + 0 ≠ 0 := by simp
  have hequiv := firstClass_cDerivative_fiberEquiv (i := i) hcard hγ_mem hγ hc0 0 b
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  have hi : 0 < 2 ^ i := pow_pos (by decide) i
  have hv_sub : ∀ v₁ v₂ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
        (((((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 2 + (1 + (0 : F))⁻¹) * (0 : F) ^ 2 ^ t) / γ) ^ 2 ^ i) +
      v + traceSum (2 ^ t) (2 * n)
        ((((((1 + (0 : F))⁻¹ * (b + firstClassFun (2 ^ t) n i γ 0)) ^ (2 ^ t) ^ 2 +
          (1 + (0 : F))⁻¹ * (b + firstClassFun (2 ^ t) n i γ 0)) *
          (0 : F) ^ 2 ^ t) / γ) ^ 2 ^ i) = 0}, v₁ = v₂ := fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ by
    ext
    simp only [zero_pow hq.ne', mul_zero, zero_div, zero_pow hi.ne', traceSum_zero hq, mul_zero,
      zero_add, add_zero] at hv₁ hv₂
    exact hv₁.trans hv₂.symm
  let v₀ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
        (((((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 2 + (1 + (0 : F))⁻¹) * (0 : F) ^ 2 ^ t) / γ) ^ 2 ^ i) +
      v + traceSum (2 ^ t) (2 * n)
        ((((((1 + (0 : F))⁻¹ * (b + firstClassFun (2 ^ t) n i γ 0)) ^ (2 ^ t) ^ 2 +
          (1 + (0 : F))⁻¹ * (b + firstClassFun (2 ^ t) n i γ 0)) *
          (0 : F) ^ 2 ^ t) / γ) ^ 2 ^ i) = 0} :=
    ⟨0, (frobeniusFixedSubfield F 2 t).zero_mem, by
      simp [zero_pow hq.ne', zero_pow hi.ne', traceSum_zero hq]⟩
  obtain ⟨x, hx⟩ := hequiv.symm v₀
  refine ⟨x, by simpa [cDiffDeriv_def] using hx, fun y hy ↦ ?_⟩
  have hy' : cDiffDeriv (firstClassFun (2 ^ t) n i γ) 0 0 y = b := by
    simpa [cDiffDeriv_def] using hy
  exact congrArg Subtype.val (hequiv.injective (hv_sub (hequiv ⟨y, hy'⟩) (hequiv ⟨x, hx⟩)))

/-- `firstClassPoly (2 ^ t) n i γ` is a permutation polynomial over $F$ (`main.tex:113`). -/
theorem isPermutation_firstClassPoly {t n i : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0) :
    (firstClassPoly (2 ^ t) n i γ).IsPermutation := by
  rw [Polynomial.isPermutation_iff]
  simpa only [eval_firstClassPoly] using bijective_firstClassFun hcard hγ_mem hγ

/-- **First class P$c$N theorem (`\label{T1}`(i))**: let $q = 2^t$ and
$f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$ where
$\gamma \in \mathbb{F}_{q^2}^\times$. Then $f$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all
$c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$. -/
theorem isPerfectCNonlinear_firstClassFun {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    {c : F} (hc_mem : c ∈ frobeniusFixedSubfield F 2 (2 * t))
    (hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1) :
    IsPerfectCNonlinear F (firstClassFun (2 ^ t) n i γ) c := by
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  rw [isPerfectCNonlinear_iff_cDiffUniformity_le_one, cDiffUniformity_le_iff_of_ne_one hc1]
  intro a b
  rw [cDiffCount_eq_card_cDiffDeriv,
    Nat.card_congr (firstClass_cDerivative_fiberEquiv hcard hγ_mem hγ h1c a b)]
  have hC_mem : (1 + c)⁻¹ ∈ frobeniusFixedSubfield F 2 (2 * t) :=
    (frobeniusFixedSubfield F 2 (2 * t)).inv_mem
      ((frobeniusFixedSubfield F 2 (2 * t)).add_mem
        (frobeniusFixedSubfield F 2 (2 * t)).one_mem hc_mem)
  have hCq2 : (1 + c)⁻¹ ^ (2 ^ t) ^ 2 + (1 + c)⁻¹ = 0 := by
    rw [pow_q_sq_eq_self_of_mem_two_mul hC_mem, CharTwo.add_self_eq_zero]
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  have h2i : 0 < 2 ^ i := pow_pos (by decide) i
  simp only [hCq2, zero_mul, zero_div, zero_pow h2i.ne', traceSum_zero hq, mul_zero, zero_add]
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ Subtype.ext ?_⟩
  linear_combination hv₁ - hv₂

/-- **First class $c$-differential uniformity bound (`\label{T1}`(ii))**: let $q = 2^t$ and
$f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$ where
$\gamma \in \mathbb{F}_{q^2}^\times$. If $\gcd(i, t) = 1$, then ${}_c \Delta_f \le 2$ for all
$c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$. -/
theorem cDiffUniformity_firstClassFun_le_two {t n i : ℕ}
    (hcop : Nat.Coprime i t) (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    {c : F} (hc_not_fq2 : c ∉ frobeniusFixedSubfield F 2 (2 * t)) :
    cDiffUniformity F (firstClassFun (2 ^ t) n i γ) c ≤ 2 := by
  have hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1 := fun hc1 ↦
    hc_not_fq2 (frobeniusFixedSubfield_le_of_dvd (one_dvd (2 * t)) hc1)
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  rw [cDiffUniformity_le_iff_of_ne_one hc1]
  intro a b
  rw [cDiffCount_eq_card_cDiffDeriv,
    Nat.card_congr (firstClass_cDerivative_fiberEquiv hcard hγ_mem hγ h1c a b)]
  set q := 2 ^ t
  set C := (1 + c)⁻¹
  set B := C * (b + firstClassFun q n i γ a)
  set C₁ := traceSum q (2 * n) ((((C ^ q ^ 2 + C) * a ^ q) / γ) ^ 2 ^ i)
  set B₁ := traceSum q (2 * n) ((((B ^ q ^ 2 + B) * a ^ q) / γ) ^ 2 ^ i)
  by_cases hC₁ : C₁ = 0
  · simp only [hC₁, mul_zero, zero_add]
    refine (Finite.card_le_one_iff_subsingleton.mpr ?_).trans (by decide)
    refine ⟨fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ Subtype.ext ?_⟩
    linear_combination hv₁ - hv₂
  · have hC₁_mem : C₁ ∈ frobeniusFixedSubfield F 2 t :=
      mem_frobeniusFixedSubfield.mpr (traceSum_pow_base (pow_card_eq_self_of_natCard hcard _))
    have hB₁_mem : B₁ ∈ frobeniusFixedSubfield F 2 t :=
      mem_frobeniusFixedSubfield.mpr (traceSum_pow_base (pow_card_eq_self_of_natCard hcard _))
    have hα_mem : C₁⁻¹ ∈ frobeniusFixedSubfield F 2 t :=
      (frobeniusFixedSubfield F 2 t).inv_mem hC₁_mem
    have hβ_mem : B₁ * C₁⁻¹ ∈ frobeniusFixedSubfield F 2 t :=
      (frobeniusFixedSubfield F 2 t).mul_mem hB₁_mem hα_mem
    have hiff : ∀ v : F, v ^ 2 ^ i * C₁ + v + B₁ = 0 ↔
        v ^ 2 ^ i + C₁⁻¹ * v + B₁ * C₁⁻¹ = 0 := fun v ↦ by
      have hrew : v ^ 2 ^ i + C₁⁻¹ * v + B₁ * C₁⁻¹ =
          C₁⁻¹ * (v ^ 2 ^ i * C₁ + v + B₁) := by
        rw [mul_add, mul_add, mul_comm C₁⁻¹ (v ^ 2 ^ i * C₁), mul_assoc,
          mul_inv_cancel₀ hC₁, mul_one, mul_comm C₁⁻¹ B₁]
      rw [hrew, mul_eq_zero, or_iff_right (inv_ne_zero hC₁)]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ and_congr_right fun _ ↦ hiff v)]
    exact frobeniusFixedSubfield_trinomial_root_card_le_two hcop hcard hα_mem
      (inv_ne_zero hC₁) hβ_mem

/-- Combined $c$-differential uniformity statement for the first class: for
$q = 2^t$ and $\gamma \in \mathbb{F}_{q^2}^\times$,
$f(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q+1)})$ satisfies:
(i) $f$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$,
and
(ii) when $\gcd(i, t) = 1$, ${}_c \Delta_f \le 2$ for all
$c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$. -/
theorem firstClassFun_pcn_and_cDiffUniformity_le_two {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0) :
    (∀ c ∈ frobeniusFixedSubfield F 2 (2 * t),
      c ∉ frobeniusFixedSubfield F 2 1 →
      IsPerfectCNonlinear F (firstClassFun (2 ^ t) n i γ) c) ∧
    (Nat.Coprime i t →
      ∀ c ∉ frobeniusFixedSubfield F 2 (2 * t),
      cDiffUniformity F (firstClassFun (2 ^ t) n i γ) c ≤ 2) :=
  ⟨fun _ hc_mem hc_not_f2 ↦ isPerfectCNonlinear_firstClassFun hcard hγ_mem hγ hc_mem hc_not_f2,
   fun hcop _ hc_not_fq2 ↦
     cDiffUniformity_firstClassFun_le_two hcop hcard hγ_mem hγ hc_not_fq2⟩

end FirstClass

end Papers.arxiv_2208_01004
