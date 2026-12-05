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
# The Third Permutation Class $h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$

This module formalizes Section 4 (`\label{S4}`, `main.tex:280-370`) of Mohit Pal,
*"Some new classes of (almost) perfect $c$-nonlinear permutations"* (`arXiv:2208.01004v1`):

1. **Polynomial and evaluation definitions**: for $q = 2^t$, $i, n, t > 0$, and
   $\gamma \in \mathbb{F}_{q^2}^\times$, the third class polynomial
   $h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$ (`thirdClassPoly`) and its evaluation
   map (`thirdClassFun`).
2. **Permutation property (`main.tex:106,282`, [Li–Qu–Chen–Li 2018, Theorem 3.3])**: under the
   parity and relative-trace hypothesis that either $n$ is even, or $n$ is odd and
   $$T_1^{\frac{q-1}{\gcd(2^{i+1}-1, 2^t-1)}} \ne 1, \quad
     T_1 := \mathrm{Tr}_{q^2/q}\left(\frac{1}{\gamma^{2^{i+1}}}\right)$$
   (as stated in `main.tex:106` and used throughout the proof in `main.tex:319,340`), the affine
   map $u \mapsto u^{2^{i+1}} T_1 + u$ permutes $\mathbb{F}_q$ and $h$ permutes
   $\mathbb{F}_{q^{2n}}$ (`bijective_thirdClassFun`, `isPermutation_thirdClassPoly`).
3. **Theorem 4.1 (`\label{T3}`, `main.tex:285-370`)**:
   * (i) $h$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus
     \mathbb{F}_2$ (`isPerfectCNonlinear_thirdClassFun`);
   * (ii) when $\gcd(i, t) = 1$, ${}_c \Delta_h \le 2$ for all
     $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$ (`cDiffUniformity_thirdClassFun_le_two`,
     combined in `thirdClassFun_pcn_and_cDiffUniformity_le_two`).

Counterexamples to the typographical exponent $\gamma^{2^i+1}$ printed in `main.tex:282,286` and
intended-domain non-vacuity witnesses for all three classes are given in
`Papers.arxiv_2208_01004.ErrataAndWitnesses`.

## Main declarations

* `Papers.arxiv_2208_01004.thirdClassPoly`, `Papers.arxiv_2208_01004.thirdClassFun`,
  `Papers.arxiv_2208_01004.eval_thirdClassPoly`: polynomial and evaluation forms of
  $h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$.
* `Papers.arxiv_2208_01004.thirdClass_trace_pow_ne_one_iff`: Frobenius equivalence
  $\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^m \ne 1 \leftrightarrow
  \mathrm{Tr}_{q^2/q}(\gamma^{-1})^m \ne 1$ in characteristic $2$.
* `Papers.arxiv_2208_01004.bijective_thirdClassFun`,
  `Papers.arxiv_2208_01004.isPermutation_thirdClassPoly`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_thirdClassFun`,
  `Papers.arxiv_2208_01004.cDiffUniformity_thirdClassFun_le_two`,
  `Papers.arxiv_2208_01004.thirdClassFun_pcn_and_cDiffUniformity_le_two`: permutation property,
  P$c$N theorem (`\label{T3}`(i)), and $c$-differential uniformity bound (`\label{T3}`(ii)).

## Source correspondence

* `main.tex` (`arXiv:2208.01004v1`):
  * Section 4, `\label{T3}` (`main.tex:106,280-370`): `thirdClassPoly`, `thirdClassFun`,
    `thirdClass_trace_pow_ne_one_iff`, `bijective_thirdClassFun`, `isPermutation_thirdClassPoly`,
    `isPerfectCNonlinear_thirdClassFun`, `cDiffUniformity_thirdClassFun_le_two`,
    `thirdClassFun_pcn_and_cDiffUniformity_le_two`.

## Formalization Notes

* In `main.tex:282` and Theorem 4.1 (`\label{T3}`, `main.tex:286`) of `arXiv:2208.01004v1`, the
  odd-$n$ trace condition is printed with exponent $\gamma^{2^i+1}$ instead of $\gamma^{2^{i+1}}$
  (used in `main.tex:106` and `main.tex:319,340,352-360`). Counterexamples to the printed exponent
  $\gamma^{2^i+1}$ are proved in `Papers.arxiv_2208_01004.ErrataAndWitnesses`; this module
  proves Theorem 4.1 under the intended exponent $\gamma^{2^{i+1}}$.
-/

public section

namespace Papers.arxiv_2208_01004

open Finset Polynomial TauCeti FiniteField PaperLib.FiniteField

/-! ### 1. Definitions and Evaluation API for the Third Permutation Class -/

/-- The polynomial $h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)}) \in F[X]$ from
Section 4 (`main.tex:282,286`). -/
noncomputable def thirdClassPoly {F : Type*} [CommSemiring F] (q n i : ℕ) (γ : F) : F[X] :=
  C γ * X + (tracePoly F q (2 * n)).comp (X ^ (2 ^ i * (q ^ 2 + 1)))

/-- Definitional unfolding of `thirdClassPoly`. -/
theorem thirdClassPoly_def {F : Type*} [CommSemiring F] (q n i : ℕ) (γ : F) :
    thirdClassPoly q n i γ =
      C γ * X + (tracePoly F q (2 * n)).comp (X ^ (2 ^ i * (q ^ 2 + 1))) := by
  rfl

/-- The evaluation function $h(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{2^i(q^2+1)})$ on $F$ from
Section 4 (`main.tex:282,286`). -/
def thirdClassFun {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) : F :=
  γ * x + traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1)))

/-- Definitional unfolding of `thirdClassFun`. -/
theorem thirdClassFun_def {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) :
    thirdClassFun q n i γ x = γ * x + traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1))) := by
  rfl

/-- Evaluating `thirdClassPoly q n i γ` at `x` yields `thirdClassFun q n i γ x`. -/
@[simp, grind =]
theorem eval_thirdClassPoly {F : Type*} [CommSemiring F] (q n i : ℕ) (γ x : F) :
    (thirdClassPoly q n i γ).eval x = thirdClassFun q n i γ x := by
  simp [thirdClassPoly, thirdClassFun, eval_comp]

/-! ### 2. Trace Simplifications and Linearized Bijection on $\mathbb{F}_q$ -/

section ThirdClassProof

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
/-- In characteristic $2$, raising to a power of $2$ preserves and reflects equality with $1$:
$x^{2^k} = 1 \leftrightarrow x = 1$. -/
private lemma pow_two_pow_eq_one_iff (k : ℕ) {x : F} :
    x ^ 2 ^ k = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  have hsub : (x + 1) ^ 2 ^ k = 0 := by
    rw [add_pow_expChar_pow (p := 2), h, one_pow, CharTwo.add_self_eq_zero]
  have hx1 : x + 1 = 0 := pow_eq_zero_iff'.mp hsub |>.1
  linear_combination hx1 - CharP.cast_eq_zero F 2

omit [Finite F] in
/-- Because $\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}}) = \mathrm{Tr}_{q^2/q}(\gamma^{-1})^{2^{i+1}}$ in
characteristic $2$ and the Frobenius map is injective, the odd-$n$ trace hypothesis
$\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^m \ne 1$ is equivalent to
$\mathrm{Tr}_{q^2/q}(\gamma^{-1})^m \ne 1$. -/
theorem thirdClass_trace_pow_ne_one_iff (t i m : ℕ) (γ : F) :
    (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^ m ≠ 1 ↔
      (traceSum (2 ^ t) 2 γ⁻¹) ^ m ≠ 1 := by
  rw [traceSum_pow_two_pow, ← pow_mul, mul_comm (2 ^ (i + 1)) m, pow_mul,
    not_iff_not, pow_two_pow_eq_one_iff]

omit [Finite F] in
private lemma traceSum_gamma_inv_pow_even {t : ℕ} {n : ℕ} (hn : Even n) (i : ℕ)
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    traceSum (2 ^ t) (2 * n) (γ⁻¹ ^ 2 ^ (i + 1)) = 0 := by
  rw [traceSum_two_mul]
  have hγq2 : (γ⁻¹ ^ 2 ^ (i + 1)) ^ (2 ^ t) ^ 2 = γ⁻¹ ^ 2 ^ (i + 1) := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, pow_q_sq_eq_self_of_mem_two_mul hγ_mem]
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul k, traceSum_even_of_pow_eq_self k hγq2,
    traceSum_zero (pow_pos (by decide) t)]

omit [Finite F] in
/-- When $n$ is odd and $\gamma \in \mathbb{F}_{q^2}$, tower transitivity reduces
$\mathrm{Tr}_{q^{2n}/q}(\gamma^{-2^{i+1}})$ to $\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})$. -/
theorem traceSum_gamma_inv_pow_odd {t : ℕ} {n : ℕ} (hn : Odd n) (i : ℕ)
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    traceSum (2 ^ t) (2 * n) (γ⁻¹ ^ 2 ^ (i + 1)) =
      traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1)) := by
  rw [traceSum_two_mul]
  have hγq2 : (γ⁻¹ ^ 2 ^ (i + 1)) ^ (2 ^ t) ^ 2 = γ⁻¹ ^ 2 ^ (i + 1) := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, pow_q_sq_eq_self_of_mem_two_mul hγ_mem]
  rw [traceSum_odd_of_pow_eq_self hn hγq2]

omit [Finite F] in
private lemma traceSum_gamma_inv_pow_mem_fq {t : ℕ} (n i : ℕ)
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    (traceSum (2 ^ t) (2 * n) (γ⁻¹ ^ 2 ^ (i + 1))) ^ 2 ^ t =
      traceSum (2 ^ t) (2 * n) (γ⁻¹ ^ 2 ^ (i + 1)) := by
  have hγq2 : (γ⁻¹ ^ 2 ^ (i + 1)) ^ (2 ^ t) ^ 2 = γ⁻¹ ^ 2 ^ (i + 1) := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm, pow_mul, pow_q_sq_eq_self_of_mem_two_mul hγ_mem]
  have hγq2n : (γ⁻¹ ^ 2 ^ (i + 1)) ^ (2 ^ t) ^ (2 * n) = γ⁻¹ ^ 2 ^ (i + 1) := by
    rw [pow_mul, pow_pow_eq_self_of_pow_eq_self hγq2 n]
  exact traceSum_pow_base hγq2n

/-- Under the parity and trace hypothesis of Theorem 4.1, the linearized map
$u \mapsto u^{2^{i+1}} \mathrm{Tr}_{q^{2n}/q}(\gamma^{-2^{i+1}}) + u$ restricts to a bijection on
$\mathbb{F}_q$. -/
private noncomputable def thirdClass_u_equiv {t n i : ℕ}
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t))
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1)) :
    frobeniusFixedSubfield F 2 t ≃ frobeniusFixedSubfield F 2 t := by
  let E := frobeniusFixedSubfield F 2 t
  have _ : Finite E := Subtype.finite
  set q := 2 ^ t
  set T := traceSum q (2 * n) (γ⁻¹ ^ 2 ^ (i + 1))
  have hTq : T ^ q = T := traceSum_gamma_inv_pow_mem_fq n i hγ_mem
  let φ : E → E := fun ⟨u, hu⟩ ↦ ⟨u ^ 2 ^ (i + 1) * T + u, by
    rw [mem_frobeniusFixedSubfield] at hu ⊢
    have hu2 : (u ^ 2 ^ (i + 1)) ^ q = u ^ 2 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul, hu]
    rw [add_pow_expChar_pow (p := 2), mul_pow, hu2, hTq, hu]⟩
  have hinj : Function.Injective φ := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hφ
    have heq : u₁ ^ 2 ^ (i + 1) * T + u₁ = u₂ ^ 2 ^ (i + 1) * T + u₂ := congrArg Subtype.val hφ
    rw [mem_frobeniusFixedSubfield] at hu₁ hu₂
    set z := u₁ + u₂
    have hzq : z ^ q = z := by dsimp [z]; rw [add_pow_expChar_pow (p := 2), hu₁, hu₂]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hzT : z ^ 2 ^ (i + 1) * T = z := by
      have hz_pow : z ^ 2 ^ (i + 1) = u₁ ^ 2 ^ (i + 1) + u₂ ^ 2 ^ (i + 1) :=
        add_pow_expChar_pow (p := 2) u₁ u₂ (i + 1)
      rw [hz_pow]; dsimp [z]
      linear_combination heq + (u₂ ^ 2 ^ (i + 1) * T - u₁) * h2
    have hz0 : z = 0 := by
      rcases hn with heven | ⟨hodd, hT₁_ne⟩
      · have hT0 : T = 0 := traceSum_gamma_inv_pow_even heven i hγ_mem
        rw [← hzT, hT0, mul_zero]
      · by_contra hz_ne
        have hT_eq : T = traceSum q 2 (γ⁻¹ ^ 2 ^ (i + 1)) :=
          traceSum_gamma_inv_pow_odd hodd i hγ_mem
        set a := 2 ^ (i + 1) - 1; set b := q - 1; set d := Nat.gcd a b; set m := b / d
        have ha1 : a + 1 = 2 ^ (i + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
        have hb1 : b + 1 = q := Nat.sub_add_cancel Nat.one_le_two_pow
        have hza : z ^ a * T = 1 := mul_right_cancel₀ hz_ne
          (by rw [one_mul, mul_right_comm, ← pow_succ, ha1, hzT])
        have hzb : z ^ b = 1 := mul_right_cancel₀ hz_ne (by rw [one_mul, ← pow_succ, hb1, hzq])
        have ham : a * m = b * (a / d) := by
          dsimp [m, d]
          rw [← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b), mul_comm a b,
            Nat.mul_div_assoc b (Nat.gcd_dvd_left a b)]
        have hpow := congrArg (· ^ m) hza
        rw [mul_pow, one_pow, ← pow_mul, ham, pow_mul, hzb, one_pow, one_mul, hT_eq] at hpow
        exact hT₁_ne hpow
    ext; change u₁ = u₂; linear_combination hz0 - u₂ * h2
  exact Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)

/-- Expansion of $\mathrm{Tr}_{q^{2n}/q}(((u + C v + B) / \gamma)^{2^i (q^2 + 1)})$ for
$u, v \in \mathbb{F}_q$ and $\gamma \in \mathbb{F}_{q^2}$ (`\label{Fu}`, `main.tex:350-362`). -/
theorem thirdClass_u_eval {t n : ℕ} (i : ℕ) (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t))
    (C B : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n) (((u + C * v + B) / γ) ^ (2 ^ i * ((2 ^ t) ^ 2 + 1))) =
      u ^ 2 ^ (i + 1) * traceSum (2 ^ t) (2 * n) (γ⁻¹ ^ 2 ^ (i + 1)) +
        v ^ 2 ^ (i + 1) * traceSum (2 ^ t) (2 * n) ((C / γ) ^ (2 ^ i * ((2 ^ t) ^ 2 + 1))) +
        v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
          (((B * C ^ (2 ^ t) ^ 2 + B ^ (2 ^ t) ^ 2 * C) / γ ^ 2) ^ 2 ^ i) +
        traceSum (2 ^ t) (2 * n) ((B / γ) ^ (2 ^ i * ((2 ^ t) ^ 2 + 1))) := by
  set q := 2 ^ t
  have hγq2 : γ ^ q ^ 2 = γ := pow_q_sq_eq_self_of_mem_two_mul hγ_mem
  have huq2 : u ^ q ^ 2 = u := pow_pow_eq_self_of_pow_eq_self hu 2
  have hvq2 : v ^ q ^ 2 = v := pow_pow_eq_self_of_pow_eq_self hv 2
  set u' := u / γ; set C' := C / γ; set B' := B / γ
  have hu'q2 : u' ^ q ^ 2 = u' := by dsimp [u']; rw [div_pow, huq2, hγq2]
  have hsplit : (u + C * v + B) / γ = u' + C' * v + B' := by dsimp [u', C', B']; ring
  have h2t : q ^ 2 = 2 ^ (t * 2) := by rw [← pow_mul]
  have hexp1 : (u' + C' * v + B') ^ (q ^ 2 + 1) =
      u' ^ 2 + ((B' + C' * v) ^ q ^ 2 + (B' + C' * v)) * u' + C' ^ (q ^ 2 + 1) * v ^ 2 +
        (B' * C' ^ q ^ 2 + B' ^ q ^ 2 * C') * v + B' ^ (q ^ 2 + 1) := by
    calc (u' + C' * v + B') ^ (q ^ 2 + 1)
        = (u' + (B' + C' * v)) ^ q ^ 2 * (u' + (B' + C' * v)) := by rw [pow_add, pow_one]; ring
      _ = (u' ^ q ^ 2 + (B' + C' * v) ^ q ^ 2) * (u' + (B' + C' * v)) := by
            rw [h2t, add_pow_expChar_pow (p := 2)]
      _ = u' ^ 2 + ((B' + C' * v) ^ q ^ 2 + (B' + C' * v)) * u' +
            (B' + C' * v) ^ q ^ 2 * (B' + C' * v) := by rw [hu'q2]; ring
      _ = u' ^ 2 + ((B' + C' * v) ^ q ^ 2 + (B' + C' * v)) * u' +
            (B' ^ q ^ 2 + C' ^ q ^ 2 * v ^ q ^ 2) * (B' + C' * v) := by
            rw [h2t, add_pow_expChar_pow (p := 2), mul_pow, ← h2t]
      _ = u' ^ 2 + ((B' + C' * v) ^ q ^ 2 + (B' + C' * v)) * u' + C' ^ (q ^ 2 + 1) * v ^ 2 +
            (B' * C' ^ q ^ 2 + B' ^ q ^ 2 * C') * v + B' ^ (q ^ 2 + 1) := by
            rw [hvq2, pow_add C' (q ^ 2) 1, pow_add B' (q ^ 2) 1, pow_one, pow_one]; ring
  have hexp2 : (u' + C' * v + B') ^ (2 ^ i * (q ^ 2 + 1)) =
      u ^ 2 ^ (i + 1) * (γ⁻¹ ^ 2 ^ (i + 1)) +
        ((((B' + C' * v) ^ 2 ^ i * u' ^ 2 ^ i) ^ q ^ 2) + (B' + C' * v) ^ 2 ^ i * u' ^ 2 ^ i) +
        v ^ 2 ^ (i + 1) * C' ^ (2 ^ i * (q ^ 2 + 1)) +
        v ^ 2 ^ i * (B' * C' ^ q ^ 2 + B' ^ q ^ 2 * C') ^ 2 ^ i +
        B' ^ (2 ^ i * (q ^ 2 + 1)) := by
    have hu'_pow_q2 : (u' ^ 2 ^ i) ^ q ^ 2 = u' ^ 2 ^ i := by
      rw [← pow_mul, mul_comm, pow_mul, hu'q2]
    have hu'_2i1 : (u' ^ 2) ^ 2 ^ i = u ^ 2 ^ (i + 1) * (γ⁻¹ ^ 2 ^ (i + 1)) := by
      dsimp [u']; rw [div_eq_mul_inv, ← pow_mul, ← pow_succ' 2 i, mul_pow]
    rw [mul_comm (2 ^ i), pow_mul, hexp1,
      add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2),
      add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2),
      hu'_2i1, mul_pow, mul_pow, mul_pow,
      add_pow_expChar_pow (p := 2) ((B' + C' * v) ^ q ^ 2),
      ← pow_mul (B' + C' * v) (q ^ 2), mul_comm (q ^ 2) (2 ^ i),
      pow_mul (B' + C' * v) (2 ^ i) (q ^ 2),
      mul_pow ((B' + C' * v) ^ 2 ^ i) (u' ^ 2 ^ i) (q ^ 2), hu'_pow_q2,
      ← pow_mul C' (q ^ 2 + 1), mul_comm (q ^ 2 + 1) (2 ^ i),
      ← pow_mul v 2, ← pow_mul B' (q ^ 2 + 1), mul_comm (q ^ 2 + 1) (2 ^ i),
      ← pow_succ' 2 i]
    ring
  have hBC' : B' * C' ^ q ^ 2 + B' ^ q ^ 2 * C' = (B * C ^ q ^ 2 + B ^ q ^ 2 * C) / γ ^ 2 := by
    dsimp [B', C']; rw [div_pow, div_pow, hγq2]; ring
  have hu2 : (u ^ 2 ^ (i + 1)) ^ q = u ^ 2 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul, hu]
  have hv2 : (v ^ 2 ^ (i + 1)) ^ q = v ^ 2 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul, hv]
  have hv1 : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by rw [← pow_mul, mul_comm, pow_mul, hv]
  have hcross : traceSum q (2 * n)
      ((((B' + C' * v) ^ 2 ^ i * u' ^ 2 ^ i) ^ q ^ 2) +
        (B' + C' * v) ^ 2 ^ i * u' ^ 2 ^ i) = 0 :=
    traceSum_pow_base_pow_add_self_eq_zero
      (pow_card_eq_self_of_natCard hcard ((B' + C' * v) ^ 2 ^ i * u' ^ 2 ^ i)) 2
  rw [hsplit, hexp2, hBC', traceSum_add, traceSum_add, traceSum_add, traceSum_add,
    hcross, add_zero,
    traceSum_mul_left_of_pow_eq_self (2 * n) hu2,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv2,
    traceSum_mul_left_of_pow_eq_self (2 * n) hv1]

omit [Finite F] in
private lemma thirdClass_v_eval {t n i : ℕ}
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t))
    (C B a : F) {u v : F} (hu : u ^ 2 ^ t = u) (hv : v ^ 2 ^ t = v) :
    traceSum (2 ^ t) (2 * n)
      (((((u + C * v + B) / γ) ^ (2 ^ t) ^ 4 + (u + C * v + B) / γ) *
        a ^ (2 ^ t) ^ 2) ^ 2 ^ i) =
      v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
        ((((C ^ (2 ^ t) ^ 4 + C) * a ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) +
      traceSum (2 ^ t) (2 * n)
        ((((B ^ (2 ^ t) ^ 4 + B) * a ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) := by
  set q := 2 ^ t
  have hγq4 : γ ^ q ^ 4 = γ := pow_q_fourth_eq_self_of_mem_two_mul hγ_mem
  have huq4 : u ^ q ^ 4 = u := pow_pow_eq_self_of_pow_eq_self hu 4
  have hvq4 : v ^ q ^ 4 = v := pow_pow_eq_self_of_pow_eq_self hv 4
  have hdiff : ((u + C * v + B) / γ) ^ q ^ 4 + (u + C * v + B) / γ =
      v * ((C ^ q ^ 4 + C) / γ) + (B ^ q ^ 4 + B) / γ := by
    have hpow : (u + C * v + B) ^ q ^ 4 = u + C ^ q ^ 4 * v + B ^ q ^ 4 := by
      have h4t : q ^ 4 = 2 ^ (t * 4) := by rw [← pow_mul]
      rw [h4t, add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, ← h4t,
        huq4, hvq4]
    rw [div_pow, hpow, hγq4, ← add_div]
    have hnum : u + C ^ q ^ 4 * v + B ^ q ^ 4 + (u + C * v + B) =
        v * (C ^ q ^ 4 + C) + (B ^ q ^ 4 + B) := by
      linear_combination CharTwo.add_self_eq_zero u
    rw [hnum, add_div, mul_div_assoc]
  have h1 : (((u + C * v + B) / γ) ^ q ^ 4 + (u + C * v + B) / γ) * a ^ q ^ 2 =
      v * (((C ^ q ^ 4 + C) * a ^ q ^ 2) / γ) + ((B ^ q ^ 4 + B) * a ^ q ^ 2) / γ := by
    rw [hdiff]; ring
  have hdiff_a :
      (((((u + C * v + B) / γ) ^ q ^ 4 + (u + C * v + B) / γ) * a ^ q ^ 2) ^ 2 ^ i) =
      v ^ 2 ^ i * (((C ^ q ^ 4 + C) * a ^ q ^ 2) / γ) ^ 2 ^ i +
        (((B ^ q ^ 4 + B) * a ^ q ^ 2) / γ) ^ 2 ^ i := by
    rw [h1, add_pow_expChar_pow (p := 2), mul_pow]
  have hv_pow : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by rw [← pow_mul, mul_comm, pow_mul, hv]
  rw [hdiff_a, traceSum_add, traceSum_mul_left_of_pow_eq_self (2 * n) hv_pow]

private lemma thirdClass_cDerivative_eq_iff {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n)) (γ : F) {c : F} (hc : 1 + c ≠ 0) (a b x : F) :
    cDiffDeriv (thirdClassFun (2 ^ t) n i γ) c a x = b ↔
      γ * x + traceSum (2 ^ t) (2 * n) (x ^ (2 ^ i * ((2 ^ t) ^ 2 + 1))) +
        (1 + c)⁻¹ * traceSum (2 ^ t) (2 * n)
          (((x ^ (2 ^ t) ^ 4 + x) * a ^ (2 ^ t) ^ 2) ^ 2 ^ i) =
        (1 + c)⁻¹ * (b + thirdClassFun (2 ^ t) n i γ a) := by
  set q := 2 ^ t
  have h2t : q ^ 2 = 2 ^ (t * 2) := by rw [← pow_mul]
  have hexp : (x + a) ^ (2 ^ i * (q ^ 2 + 1)) =
      x ^ (2 ^ i * (q ^ 2 + 1)) + (x ^ q ^ 2 * a + a ^ q ^ 2 * x) ^ 2 ^ i +
        a ^ (2 ^ i * (q ^ 2 + 1)) := by
    have hq21 : (x + a) ^ (q ^ 2 + 1) =
        x ^ (q ^ 2 + 1) + (x ^ q ^ 2 * a + a ^ q ^ 2 * x) + a ^ (q ^ 2 + 1) := by
      calc (x + a) ^ (q ^ 2 + 1)
          = (x + a) ^ q ^ 2 * (x + a) := by rw [pow_add, pow_one]
        _ = (x ^ q ^ 2 + a ^ q ^ 2) * (x + a) := by rw [h2t, add_pow_expChar_pow (p := 2), ← h2t]
        _ = x ^ (q ^ 2 + 1) + (x ^ q ^ 2 * a + a ^ q ^ 2 * x) + a ^ (q ^ 2 + 1) := by
            rw [pow_add x (q ^ 2) 1, pow_add a (q ^ 2) 1, pow_one, pow_one]; ring
    rw [mul_comm (2 ^ i), pow_mul, hq21, add_pow_expChar_pow (p := 2),
      add_pow_expChar_pow (p := 2), ← pow_mul x, ← pow_mul a, mul_comm (q ^ 2 + 1) (2 ^ i)]
  have htr_shift : traceSum q (2 * n) ((x ^ q ^ 2 * a + a ^ q ^ 2 * x) ^ 2 ^ i) =
      traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) := by
    rw [add_pow_expChar_pow (p := 2), traceSum_add]
    have h1 := traceSum_pow_base_pow_eq_self
      (pow_card_eq_self_of_natCard hcard ((x ^ q ^ 2 * a) ^ 2 ^ i)) 2
    have h2 : ((x ^ q ^ 2 * a) ^ 2 ^ i) ^ q ^ 2 = (x ^ q ^ 4 * a ^ q ^ 2) ^ 2 ^ i := by
      have hq4 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
      rw [← pow_mul, mul_comm (2 ^ i) (q ^ 2), pow_mul, mul_pow, ← pow_mul, hq4]
    rw [← h1, h2, ← traceSum_add, ← add_pow_expChar_pow (p := 2), add_mul,
      mul_comm (a ^ q ^ 2) x]
  have hfxa : thirdClassFun q n i γ (x + a) =
      thirdClassFun q n i γ x + thirdClassFun q n i γ a +
        traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) := by
    rw [thirdClassFun, hexp, traceSum_add, traceSum_add, htr_shift, thirdClassFun, thirdClassFun]
    ring
  rw [cDiffDeriv_eq_add_of_char_two, hfxa]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hlin : thirdClassFun q n i γ x + thirdClassFun q n i γ a +
      traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) +
      c * thirdClassFun q n i γ x = b ↔
      (1 + c) * thirdClassFun q n i γ x +
        traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) =
        b + thirdClassFun q n i γ a := by
    constructor <;> intro h
    · linear_combination h - thirdClassFun q n i γ a * h2
    · linear_combination h + thirdClassFun q n i γ a * h2
  rw [hlin, ← mul_right_inj' (inv_ne_zero hc)]
  simp only [thirdClassFun, mul_add, inv_mul_cancel_left₀ hc, add_assoc]

/-- Solutions $x \in F$ to ${}_c D_h(a, x) = b$ for
$h = \mathrm{thirdClassFun}\ (2^t)\ n\ i\ \gamma$ are in bijection with roots $v \in \mathbb{F}_q$
of the trinomial $v^{2^i} C_3 + v + B_2 = 0$ (`\label{T3E1}`–`\label{Fv}`). -/
private noncomputable def thirdClass_cDerivative_fiberEquiv {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1))
    {c : F} (hc : 1 + c ≠ 0) (a b : F) :
    {x : F // cDiffDeriv (thirdClassFun (2 ^ t) n i γ) c a x = b} ≃
      {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
        v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
          (((((1 + c)⁻¹ ^ (2 ^ t) ^ 4 + (1 + c)⁻¹) * a ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) + v +
        traceSum (2 ^ t) (2 * n)
          ((((((1 + c)⁻¹ * (b + thirdClassFun (2 ^ t) n i γ a)) ^ (2 ^ t) ^ 4 +
            (1 + c)⁻¹ * (b + thirdClassFun (2 ^ t) n i γ a)) *
            a ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) = 0} := by
  set q := 2 ^ t; set C := (1 + c)⁻¹; set B := C * (b + thirdClassFun q n i γ a)
  set T := traceSum q (2 * n) (γ⁻¹ ^ 2 ^ (i + 1))
  set C₃ := traceSum q (2 * n) ((((C ^ q ^ 4 + C) * a ^ q ^ 2) / γ) ^ 2 ^ i)
  set B₂ := traceSum q (2 * n) ((((B ^ q ^ 4 + B) * a ^ q ^ 2) / γ) ^ 2 ^ i)
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let uEquiv := thirdClass_u_equiv (n := n) (i := i) hγ_mem hn
  let rhsOf (v : F) : F :=
    v ^ 2 ^ (i + 1) * traceSum q (2 * n) ((C / γ) ^ (2 ^ i * (q ^ 2 + 1))) +
      v ^ 2 ^ i * traceSum q (2 * n) (((B * C ^ q ^ 2 + B ^ q ^ 2 * C) / γ ^ 2) ^ 2 ^ i) +
      traceSum q (2 * n) ((B / γ) ^ (2 ^ i * (q ^ 2 + 1)))
  have hrhsOf_mem : ∀ {v : F}, v ^ q = v → (rhsOf v) ^ q = rhsOf v := fun {v} hv ↦ by
    have hv2 : (v ^ 2 ^ (i + 1)) ^ q = v ^ 2 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul, hv]
    have hv1 : (v ^ 2 ^ i) ^ q = v ^ 2 ^ i := by rw [← pow_mul, mul_comm, pow_mul, hv]
    dsimp [rhsOf]
    rw [add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2), mul_pow, mul_pow, hv2, hv1,
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _),
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)]
  let uOf (v : F) (hv : v ∈ frobeniusFixedSubfield F 2 t) : frobeniusFixedSubfield F 2 t :=
    uEquiv.symm
      ⟨rhsOf v, mem_frobeniusFixedSubfield.mpr (hrhsOf_mem (mem_frobeniusFixedSubfield.mp hv))⟩
  have huOf_spec : ∀ (v : F) (hv : v ∈ frobeniusFixedSubfield F 2 t),
      (uOf v hv : F) ^ 2 ^ (i + 1) * T + (uOf v hv : F) = rhsOf v := fun v hv ↦
    congrArg Subtype.val (uEquiv.apply_symm_apply
      ⟨rhsOf v, mem_frobeniusFixedSubfield.mpr (hrhsOf_mem (mem_frobeniusFixedSubfield.mp hv))⟩)
  have hu_eval_rhsOf : ∀ {u v : F}, u ^ q = u → v ^ q = v →
      traceSum q (2 * n) (((u + C * v + B) / γ) ^ (2 ^ i * (q ^ 2 + 1))) =
        u ^ 2 ^ (i + 1) * T + rhsOf v := fun {u v} hu hv ↦ by
    rw [thirdClass_u_eval i hcard hγ_mem C B hu hv]; dsimp [T, rhsOf]; abel
  refine
    { toFun := fun ⟨x, hx⟩ ↦ ⟨traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i), ?_⟩
      invFun := fun ⟨v, hv_mem, hv_eq⟩ ↦ ⟨((uOf v hv_mem : F) + C * v + B) / γ, ?_⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨v, hv_mem, hv_eq⟩ ↦ Subtype.ext ?_ }
  · have hv : (traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i)) ^ q =
        traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) :=
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hu : (traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1)))) ^ q =
        traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1))) :=
      traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hx_eq := (thirdClass_cDerivative_eq_iff hcard γ hc a b x).mp hx
    have hx_val : x = (traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1))) +
        C * traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) + B) / γ := by
      apply mul_left_cancel₀ hγ; rw [mul_div_cancel₀ _ hγ]
      linear_combination hx_eq -
        (traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1))) +
          C * traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i)) * h2
    refine ⟨mem_frobeniusFixedSubfield.mpr hv, ?_⟩
    have hv_calc := thirdClass_v_eval (n := n) (i := i) hγ_mem C B a hu hv
    rw [← hx_val] at hv_calc
    linear_combination -hv_calc + traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i) * h2
  · have hv_q : v ^ q = v := mem_frobeniusFixedSubfield.mp hv_mem
    have hu_q : (uOf v hv_mem : F) ^ q = (uOf v hv_mem : F) :=
      mem_frobeniusFixedSubfield.mp (uOf v hv_mem).2
    rw [thirdClass_cDerivative_eq_iff hcard γ hc a b]
    have hu_val : traceSum q (2 * n)
        ((((uOf v hv_mem : F) + C * v + B) / γ) ^ (2 ^ i * (q ^ 2 + 1))) =
        (uOf v hv_mem : F) := by
      rw [hu_eval_rhsOf hu_q hv_q, ← huOf_spec v hv_mem, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    have hv_val : v ^ 2 ^ i * C₃ + B₂ = v := by linear_combination hv_eq - v * h2
    rw [hu_val, thirdClass_v_eval (n := n) (i := i) hγ_mem C B a hu_q hv_q, hv_val,
      mul_div_cancel₀ _ hγ]
    change ((uOf v hv_mem : F) + C * v + B) + (uOf v hv_mem : F) + C * v = B
    linear_combination ((uOf v hv_mem : F) + C * v) * h2
  · dsimp only
    set v := traceSum q (2 * n) (((x ^ q ^ 4 + x) * a ^ q ^ 2) ^ 2 ^ i)
    set u := traceSum q (2 * n) (x ^ (2 ^ i * (q ^ 2 + 1)))
    have hv : v ^ q = v := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hu : u ^ q = u := traceSum_pow_base (pow_card_eq_self_of_natCard hcard _)
    have hv_mem : v ∈ frobeniusFixedSubfield F 2 t := mem_frobeniusFixedSubfield.mpr hv
    have hu_mem : u ∈ frobeniusFixedSubfield F 2 t := mem_frobeniusFixedSubfield.mpr hu
    have hx_eq := (thirdClass_cDerivative_eq_iff hcard γ hc a b x).mp hx
    have hx_val : x = (u + C * v + B) / γ := by
      apply mul_left_cancel₀ hγ; rw [mul_div_cancel₀ _ hγ]
      linear_combination hx_eq - (u + C * v) * h2
    have hu_eq : uEquiv ⟨u, hu_mem⟩ =
        ⟨rhsOf v, mem_frobeniusFixedSubfield.mpr (hrhsOf_mem hv)⟩ := by
      ext; change u ^ 2 ^ (i + 1) * T + u = rhsOf v
      have h : u = u ^ 2 ^ (i + 1) * T + rhsOf v := by
        calc u = traceSum q (2 * n) (((u + C * v + B) / γ) ^ (2 ^ i * (q ^ 2 + 1))) := by
              rw [← hx_val]
          _ = u ^ 2 ^ (i + 1) * T + rhsOf v := hu_eval_rhsOf hu hv
      calc u ^ 2 ^ (i + 1) * T + u = u ^ 2 ^ (i + 1) * T + (u ^ 2 ^ (i + 1) * T + rhsOf v) := by
            nth_rw 2 [h]
        _ = rhsOf v := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hu_symm : (⟨u, hu_mem⟩ : frobeniusFixedSubfield F 2 t) = uOf v hv_mem := by
      dsimp [uOf]; rw [← hu_eq, uEquiv.symm_apply_apply]
    change ((uOf v hv_mem : F) + C * v + B) / γ = x
    rw [congrArg Subtype.val hu_symm.symm, ← hx_val]
  · dsimp only
    have hv_q : v ^ q = v := mem_frobeniusFixedSubfield.mp hv_mem
    have hu_q : (uOf v hv_mem : F) ^ q = (uOf v hv_mem : F) :=
      mem_frobeniusFixedSubfield.mp (uOf v hv_mem).2
    rw [thirdClass_v_eval (n := n) (i := i) hγ_mem C B a hu_q hv_q]
    linear_combination hv_eq - v * h2

/-! ### 3. Main Permutation, P$c$N, and $c$-Differential Uniformity Theorems -/

/-- Under the parity and trace hypothesis of Theorem 4.1, the third class
$h(x) = \gamma x + \mathrm{Tr}_{q^{2n}/q}(x^{2^i(q^2+1)})$ permutes $\mathbb{F}_{q^{2n}}$
(`main.tex:106,282`, [Li–Qu–Chen–Li 2018, Theorem 3.3]). -/
theorem bijective_thirdClassFun {t n i : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1)) :
    Function.Bijective (thirdClassFun (2 ^ t) n i γ) := by
  rw [Function.bijective_iff_existsUnique]
  intro b
  have hc0 : (1 : F) + 0 ≠ 0 := by simp
  have hequiv := thirdClass_cDerivative_fiberEquiv (i := i) hcard hγ_mem hγ hn hc0 0 b
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  have hq2 : 0 < (2 ^ t) ^ 2 := pow_pos hq 2
  have hi : 0 < 2 ^ i := pow_pos (by decide) i
  have hv_sub : ∀ v₁ v₂ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
        (((((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 4 + (1 + (0 : F))⁻¹) *
          (0 : F) ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) +
      v + traceSum (2 ^ t) (2 * n)
        ((((((1 + (0 : F))⁻¹ * (b + thirdClassFun (2 ^ t) n i γ 0)) ^ (2 ^ t) ^ 4 +
          (1 + (0 : F))⁻¹ * (b + thirdClassFun (2 ^ t) n i γ 0)) *
          (0 : F) ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) = 0}, v₁ = v₂ :=
    fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ by
      ext
      simp only [zero_pow hq2.ne', mul_zero, zero_div, zero_pow hi.ne', traceSum_zero hq,
        mul_zero, zero_add, add_zero] at hv₁ hv₂
      exact hv₁.trans hv₂.symm
  let v₀ : {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v ^ 2 ^ i * traceSum (2 ^ t) (2 * n)
        (((((1 + (0 : F))⁻¹ ^ (2 ^ t) ^ 4 + (1 + (0 : F))⁻¹) *
          (0 : F) ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) +
      v + traceSum (2 ^ t) (2 * n)
        ((((((1 + (0 : F))⁻¹ * (b + thirdClassFun (2 ^ t) n i γ 0)) ^ (2 ^ t) ^ 4 +
          (1 + (0 : F))⁻¹ * (b + thirdClassFun (2 ^ t) n i γ 0)) *
          (0 : F) ^ (2 ^ t) ^ 2) / γ) ^ 2 ^ i) = 0} :=
    ⟨0, (frobeniusFixedSubfield F 2 t).zero_mem, by
      simp [zero_pow hq2.ne', zero_pow hi.ne', traceSum_zero hq]⟩
  obtain ⟨x, hx⟩ := hequiv.symm v₀
  refine ⟨x, by simpa [cDiffDeriv_def] using hx, fun y hy ↦ ?_⟩
  have hy' : cDiffDeriv (thirdClassFun (2 ^ t) n i γ) 0 0 y = b := by
    simpa [cDiffDeriv_def] using hy
  exact congrArg Subtype.val (hequiv.injective (hv_sub (hequiv ⟨y, hy'⟩) (hequiv ⟨x, hx⟩)))

/-- Under the parity and trace hypothesis of Theorem 4.1,
`thirdClassPoly (2 ^ t) n i γ` is a permutation polynomial over $F$ (`main.tex:106,282`). -/
theorem isPermutation_thirdClassPoly {t n i : ℕ} (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1)) :
    (thirdClassPoly (2 ^ t) n i γ).IsPermutation := by
  rw [Polynomial.isPermutation_iff]
  simpa only [eval_thirdClassPoly] using bijective_thirdClassFun hcard hγ_mem hγ hn

/-- **Third class P$c$N theorem (`\label{T3}`(i))**: let $q = 2^t$ and
$h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$ where
$\gamma \in \mathbb{F}_{q^2}^\times$ and either $n$ is even, or $n$ is odd and
$\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$. Then $h$ is P$c$N
over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$. -/
theorem isPerfectCNonlinear_thirdClassFun {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1))
    {c : F} (hc_mem : c ∈ frobeniusFixedSubfield F 2 (2 * t))
    (hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1) :
    IsPerfectCNonlinear F (thirdClassFun (2 ^ t) n i γ) c := by
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  rw [isPerfectCNonlinear_iff_cDiffUniformity_le_one, cDiffUniformity_le_iff_of_ne_one hc1]
  intro a b
  rw [cDiffCount_eq_card_cDiffDeriv,
    Nat.card_congr (thirdClass_cDerivative_fiberEquiv hcard hγ_mem hγ hn h1c a b)]
  have hC_mem : (1 + c)⁻¹ ∈ frobeniusFixedSubfield F 2 (2 * t) :=
    (frobeniusFixedSubfield F 2 (2 * t)).inv_mem
      ((frobeniusFixedSubfield F 2 (2 * t)).add_mem
        (frobeniusFixedSubfield F 2 (2 * t)).one_mem hc_mem)
  have hCq4 : (1 + c)⁻¹ ^ (2 ^ t) ^ 4 + (1 + c)⁻¹ = 0 := by
    rw [pow_q_fourth_eq_self_of_mem_two_mul hC_mem, CharTwo.add_self_eq_zero]
  have hq : 0 < 2 ^ t := pow_pos (by decide) t
  have h2i : 0 < 2 ^ i := pow_pos (by decide) i
  simp only [hCq4, zero_mul, zero_div, zero_pow h2i.ne', traceSum_zero hq, mul_zero, zero_add]
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ Subtype.ext ?_⟩
  linear_combination hv₁ - hv₂

/-- **Third class $c$-differential uniformity bound (`\label{T3}`(ii))**: let $q = 2^t$ and
$h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$ where
$\gamma \in \mathbb{F}_{q^2}^\times$ and either $n$ is even, or $n$ is odd and
$\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$. If $\gcd(i, t) = 1$,
then ${}_c \Delta_h \le 2$ for all $c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$. -/
theorem cDiffUniformity_thirdClassFun_le_two {t n i : ℕ}
    (hcop : Nat.Coprime i t) (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1))
    {c : F} (hc_not_fq2 : c ∉ frobeniusFixedSubfield F 2 (2 * t)) :
    cDiffUniformity F (thirdClassFun (2 ^ t) n i γ) c ≤ 2 := by
  have hc_not_f2 : c ∉ frobeniusFixedSubfield F 2 1 := fun hc1 ↦
    hc_not_fq2 (frobeniusFixedSubfield_le_of_dvd (one_dvd (2 * t)) hc1)
  obtain ⟨_, hc1, h1c⟩ := ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc_not_f2
  rw [cDiffUniformity_le_iff_of_ne_one hc1]
  intro a b
  rw [cDiffCount_eq_card_cDiffDeriv,
    Nat.card_congr (thirdClass_cDerivative_fiberEquiv hcard hγ_mem hγ hn h1c a b)]
  set q := 2 ^ t; set C := (1 + c)⁻¹; set B := C * (b + thirdClassFun q n i γ a)
  set C₃ := traceSum q (2 * n) ((((C ^ q ^ 4 + C) * a ^ q ^ 2) / γ) ^ 2 ^ i)
  set B₂ := traceSum q (2 * n) ((((B ^ q ^ 4 + B) * a ^ q ^ 2) / γ) ^ 2 ^ i)
  by_cases hC₃ : C₃ = 0
  · simp only [hC₃, mul_zero, zero_add]
    refine (Finite.card_le_one_iff_subsingleton.mpr ?_).trans (by decide)
    refine ⟨fun ⟨v₁, _, hv₁⟩ ⟨v₂, _, hv₂⟩ ↦ Subtype.ext ?_⟩
    linear_combination hv₁ - hv₂
  · have hC₃_mem : C₃ ∈ frobeniusFixedSubfield F 2 t :=
      mem_frobeniusFixedSubfield.mpr (traceSum_pow_base (pow_card_eq_self_of_natCard hcard _))
    have hB₂_mem : B₂ ∈ frobeniusFixedSubfield F 2 t :=
      mem_frobeniusFixedSubfield.mpr (traceSum_pow_base (pow_card_eq_self_of_natCard hcard _))
    have hα_mem : C₃⁻¹ ∈ frobeniusFixedSubfield F 2 t :=
      (frobeniusFixedSubfield F 2 t).inv_mem hC₃_mem
    have hβ_mem : B₂ * C₃⁻¹ ∈ frobeniusFixedSubfield F 2 t :=
      (frobeniusFixedSubfield F 2 t).mul_mem hB₂_mem hα_mem
    have hiff : ∀ v : F, v ^ 2 ^ i * C₃ + v + B₂ = 0 ↔
        v ^ 2 ^ i + C₃⁻¹ * v + B₂ * C₃⁻¹ = 0 := fun v ↦ by
      have hrew : v ^ 2 ^ i + C₃⁻¹ * v + B₂ * C₃⁻¹ = C₃⁻¹ * (v ^ 2 ^ i * C₃ + v + B₂) := by
        rw [mul_add, mul_add, mul_comm C₃⁻¹ (v ^ 2 ^ i * C₃), mul_assoc,
          mul_inv_cancel₀ hC₃, mul_one, mul_comm C₃⁻¹ B₂]
      rw [hrew, mul_eq_zero, or_iff_right (inv_ne_zero hC₃)]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ and_congr_right fun _ ↦ hiff v)]
    exact frobeniusFixedSubfield_trinomial_root_card_le_two hcop hcard hα_mem
      (inv_ne_zero hC₃) hβ_mem

/-- Combined $c$-differential uniformity statement for the third class: for
$q = 2^t$, $\gamma \in \mathbb{F}_{q^2}^\times$, and either $n$ even or $n$ odd with
$\mathrm{Tr}_{q^2/q}(\gamma^{-2^{i+1}})^{(q-1)/\gcd(2^{i+1}-1, 2^t-1)} \ne 1$,
$h(X) = \gamma X + \mathrm{Tr}_{q^{2n}/q}(X^{2^i(q^2+1)})$ satisfies:
(i) $h$ is P$c$N over $\mathbb{F}_{q^{2n}}$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$,
and
(ii) when $\gcd(i, t) = 1$, ${}_c \Delta_h \le 2$ for all
$c \in \mathbb{F}_{q^{2n}} \setminus \mathbb{F}_{q^2}$. -/
theorem thirdClassFun_pcn_and_cDiffUniformity_le_two {t n i : ℕ}
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {γ : F} (hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * t)) (hγ : γ ≠ 0)
    (hn : Even n ∨ (Odd n ∧ (traceSum (2 ^ t) 2 (γ⁻¹ ^ 2 ^ (i + 1))) ^
      ((2 ^ t - 1) / Nat.gcd (2 ^ (i + 1) - 1) (2 ^ t - 1)) ≠ 1)) :
    (∀ c ∈ frobeniusFixedSubfield F 2 (2 * t),
      c ∉ frobeniusFixedSubfield F 2 1 →
      IsPerfectCNonlinear F (thirdClassFun (2 ^ t) n i γ) c) ∧
    (Nat.Coprime i t →
      ∀ c ∉ frobeniusFixedSubfield F 2 (2 * t),
      cDiffUniformity F (thirdClassFun (2 ^ t) n i γ) c ≤ 2) :=
  ⟨fun _ hc_mem hc_not_f2 ↦ isPerfectCNonlinear_thirdClassFun hcard hγ_mem hγ hn hc_mem hc_not_f2,
   fun hcop _ hc_not_fq2 ↦
     cDiffUniformity_thirdClassFun_le_two hcop hcard hγ_mem hγ hn hc_not_fq2⟩

end ThirdClassProof

end Papers.arxiv_2208_01004
