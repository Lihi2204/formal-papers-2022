module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérsica Freitas, Jean Lelis, Elaine Silva,
   "A Jacobi Symbol Criterion Involving k-Fibonacci and k-Lucas numbers and Integer Points on
   Elliptic Curves", arXiv:2203.11755 (v2), https://arxiv.org/abs/2203.11755v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import PaperLib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.Ring.NegOnePow

import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A Jacobi Symbol Criterion for `k`-Fibonacci and `k`-Lucas Sequences

This module formalizes Sections 1 and 2 of Gérsica Freitas, Jean Lelis, and Elaine Silva,
*A Jacobi Symbol Criterion Involving $k$-Fibonacci and $k$-Lucas numbers and Integer Points on
Elliptic Curves* (`arXiv:2203.11755v2`), under standard Lean axioms.

Starting from non-degenerate integer binary recurrences $U_{n + 2} = A U_{n + 1} + B U_n$, their
Binet formulas, associate norm identities, and the reduction of integer points on the quartic
genus-$1$ curves $y^2 = a^2 (k^2 + 4) (z + b)^2 (z + c)^2 + 4 (-1)^n$ to quadratic representations
$\pm F_{k, m} = a (z + b) (z + c)$ and squareness obstructions via the Jacobi symbol, we establish
the period-$6$ modulo-$4$ and modulo-$8$ congruences for $k$-Fibonacci and $k$-Lucas numbers with
odd $k$ and prove the master Jacobi symbol criterion
\[
  \left(\frac{\pm 4 a F_{k, 2n} + d^2}{L_{k, 2n}}\right)
    = -\left(\frac{\pm 8 a F_{k, n} + d^2 L_{k, n}}{64 a^2 + (k^2 + 4) d^4}\right)
\]
for arbitrary integers $a, d, k \in \mathbb{Z}$ with $d, k$ odd, $n \equiv \pm 2 \pmod 6$, and
$\gcd(\pm 8 a F_{k, n} + d^2 L_{k, n},\, 64 a^2 + (k^2 + 4) d^4) = 1$ (dropping the positivity,
$d^2 > 8 a$, and $\gcd(a, L_{k, n}) = 1$ hypotheses of the source proof).

## Main declarations

* **Binary recurrences, non-degeneracy, Binet formulas, and associate norms**:
  * `LinearRecurrence.IsBinaryRecurrenceNondegenerate`,
    `LinearRecurrence.isBinaryRecurrenceNondegenerate_def`,
    `LinearRecurrence.isBinaryRecurrenceNondegenerate_iff`,
    `LinearRecurrence.IsBinaryRecurrenceNondegenerate.root_ne`: non-degeneracy of an integer binary
    recurrence $U_{n + 2} = A U_{n + 1} + B U_n$ ($A \neq 0$, $B \neq 0$,
    $U_1^2 - A U_0 U_1 - B U_0^2 \neq 0$, and characteristic ratio $\alpha / \beta$ not a root of
    unity in $\mathbb{C}$), and distinctness of characteristic roots.
  * `LinearRecurrence.isBinaryRecurrenceNondegenerate_zero_one_one`,
    `LinearRecurrence.not_isBinaryRecurrenceNondegenerate_zero_one_zero_one`,
    `LinearRecurrence.not_isBinaryRecurrenceNondegenerate_zero_one_one_neg_one`: non-degeneracy of
    the $k$-Fibonacci recurrence `(0, 1, k, 1)` for $k \ge 1$, and degeneracy at $k = 0$ and at the
    elliptic period-$6$ recurrence `(0, 1, 1, -1)`.
  * `LinearRecurrence.horadam_int_eq_div_of_ne`,
    `LinearRecurrence.horadam_int_eq_div_of_isBinaryRecurrenceNondegenerate`,
    `LinearRecurrence.horadam_int_real_eq_div_of_discriminant_pos`: field-valued, non-degenerate
    complex, and positive-discriminant real Binet formulas for `horadam U₀ U₁ A B`.
  * `LinearRecurrence.horadamAssoc_sq_sub_add_four_mul_horadam_sq`: associate norm identity
    $V_n^2 - (A^2 + 4) U_n^2 = 4 (U_1^2 - A U_0 U_1 - U_0^2) (-1)^n$ at $B = 1$.
* **Quartic genus-$1$ curves and quadratic discriminant Jacobi obstructions**:
  * `LinearRecurrence.sq_eq_mul_sq_add_four_mul_neg_one_pow_iff`,
    `LinearRecurrence.exists_sq_eq_mul_sq_add_four_mul_neg_one_pow_iff`: equivalence between integer
    points $(z, y)$ on $y^2 = a^2 (k^2 + 4) (z + b)^2 (z + c)^2 + 4 (-1)^n$ ($k \ge 1$) and
    $a (z + b) (z + c) = \pm F_{k, m}$, $y = \pm L_{k, m}$ with $m \equiv n \pmod 2$.
  * `LinearRecurrence.four_mul_add_sq_eq_sq_of_mul_eq`,
    `LinearRecurrence.isSquare_four_mul_add_sq_of_mul_eq`,
    `LinearRecurrence.exists_int_mul_eq_iff_isSquare`,
    `LinearRecurrence.exists_rat_mul_eq_iff_isSquare`,
    `LinearRecurrence.isSquare_four_mul_kFib_add_sq_of_eq`,
    `LinearRecurrence.isSquare_neg_four_mul_kFib_add_sq_of_eq`: quadratic discriminant squareness
    identities and exact integer ($a = 1$) and rational ($a \neq 0$) characterizations.
  * `jacobiSym.ne_neg_one_of_isSquare`, `jacobiSym.eq_one_of_isSquare_of_isCoprime`,
    `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_ne_neg_one`,
    `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_ne_neg_one`,
    `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_eq_one`,
    `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_eq_one`: Jacobi symbol obstructions for
    $a (x + b) (x + c) = \pm F_{k, n}$.
  * `LinearRecurrence.isSquare_and_not_exists_int_mul_eq_kFib`,
    `LinearRecurrence.exists_int_mul_eq_kFib_and_jacobiSym_eq_zero`: concrete counterexamples
    documenting rational-versus-integer solvability for $a \neq \pm 1$ and non-coprime Jacobi
    vanishing.
* **Modulo-$4$ / modulo-$8$ congruences and the master Jacobi symbol criterion**:
  * `LinearRecurrence.kLucas_add_six_modEq_four`, `LinearRecurrence.kFib_add_six_modEq_four`,
    `LinearRecurrence.kLucas_emod_four_eq_three`,
    `LinearRecurrence.kLucas_two_mul_emod_eight_eq_seven`,
    `LinearRecurrence.kFib_modEq_four_of_emod_six_eq_two`,
    `LinearRecurrence.kFib_modEq_four_of_emod_six_eq_four`,
    `LinearRecurrence.kFib_emod_four_of_odd`: period-$6$ congruences for `kLucas` and `kFib` at odd
    $k$.
  * `LinearRecurrence.jacobiSym_four_mul_kFib_two_mul_add_sq`,
    `LinearRecurrence.jacobiSym_neg_four_mul_kFib_two_mul_add_sq`: generalized Jacobi symbol
    criterion for $\pm 4 a F_{k, 2n} + d^2$ modulo $L_{k, 2n}$.
  * `LinearRecurrence.jacobiSym_four_mul_fib_two_mul_add_nine`,
    `LinearRecurrence.jacobiSym_neg_four_mul_fib_two_mul_add_nine`: Fibonacci--Lucas specialization
    at $(k, a, d) = (1, 1, 3)$ with denominator $469$.
  * `LinearRecurrence.odd_and_odd_of_isCoprime_kFib_kLucas`,
    `LinearRecurrence.intended_domain_jacobi_criterion_witness`,
    `LinearRecurrence.jacobi_criterion_counterexample_even_d`,
    `LinearRecurrence.jacobi_criterion_counterexample_even_k`,
    `LinearRecurrence.jacobi_criterion_counterexample_mod_six`,
    `LinearRecurrence.jacobi_criterion_counterexample_not_isCoprime`: joint intended-domain
    non-vacuity witness and sharpness counterexamples for each hypothesis.

## Source correspondence

* `main.tex` (`arXiv:2203.11755v2`, Sections 1–2):
  * Section 1 (`\label{sec1}`):
    * Lines 113–125, `\label{eq001}`: `LinearRecurrence.IsBinaryRecurrenceNondegenerate`,
      `LinearRecurrence.IsBinaryRecurrenceNondegenerate.root_ne`,
      `LinearRecurrence.horadam_int_eq_div_of_ne`,
      `LinearRecurrence.horadam_int_eq_div_of_isBinaryRecurrenceNondegenerate`,
      `LinearRecurrence.horadam_int_real_eq_div_of_discriminant_pos`,
      `LinearRecurrence.isBinaryRecurrenceNondegenerate_zero_one_one`.
    * Lines 127–131: `LinearRecurrence.horadamAssoc_sq_sub_add_four_mul_horadam_sq` (specializing
      `LinearRecurrence.horadamAssoc_sq_sub_discriminant_mul_horadam_sq` to $B = 1$).
    * Lines 143–153, `\label{eq2}`: `LinearRecurrence.sq_eq_mul_sq_add_four_mul_neg_one_pow_iff`,
      `LinearRecurrence.exists_sq_eq_mul_sq_add_four_mul_neg_one_pow_iff` (building on
      `LinearRecurrence.sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff`).
    * Lines 155–164, `\label{eq1}`: `LinearRecurrence.four_mul_add_sq_eq_sq_of_mul_eq`,
      `LinearRecurrence.isSquare_four_mul_add_sq_of_mul_eq`,
      `LinearRecurrence.exists_int_mul_eq_iff_isSquare`,
      `LinearRecurrence.exists_rat_mul_eq_iff_isSquare`,
      `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_ne_neg_one`,
      `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_ne_neg_one`,
      `LinearRecurrence.jacobiSym_four_mul_kFib_add_sq_eq_one`,
      `LinearRecurrence.jacobiSym_neg_four_mul_kFib_add_sq_eq_one`.
    * Lines 166–172, Theorem 1 (`\label{theo1}`):
      `LinearRecurrence.jacobiSym_four_mul_kFib_two_mul_add_sq`,
      `LinearRecurrence.jacobiSym_neg_four_mul_kFib_two_mul_add_sq`,
      `LinearRecurrence.jacobiSym_four_mul_fib_two_mul_add_nine`,
      `LinearRecurrence.jacobiSym_neg_four_mul_fib_two_mul_add_nine`.
  * Section 2 (`\label{seccriterio}`):
    * Lines 190–194, `\label{1}`, `\label{2}`, `\label{3}`: provided upstream by
      `LinearRecurrence.kLucas_two_mul`, `LinearRecurrence.kFib_two_mul`, and
      `LinearRecurrence.two_mul_kLucas_two_mul` in
      `PaperLib.Algebra.LinearRecurrence.MetallicPell`.
    * Lines 196–199, 235–236: `LinearRecurrence.kLucas_emod_four_eq_three`,
      `LinearRecurrence.kLucas_two_mul_emod_eight_eq_seven`,
      `LinearRecurrence.kFib_emod_four_of_odd`.
    * Lines 201–259: `LinearRecurrence.jacobiSym_four_mul_kFib_two_mul_add_sq`,
      `LinearRecurrence.jacobiSym_neg_four_mul_kFib_two_mul_add_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_11755

namespace jacobiSym

/-- For any square integer `x` and any natural modulus `s`, the Jacobi symbol `jacobiSym x s` is
never `-1`. -/
theorem ne_neg_one_of_isSquare {x : ℤ} (hx : IsSquare x) (s : ℕ) : jacobiSym x s ≠ -1 := by
  rcases hx with ⟨r, rfl⟩
  rw [← sq, jacobiSym.pow_left]
  have hnn : 0 ≤ jacobiSym r s ^ 2 := sq_nonneg (jacobiSym r s)
  omega

/-- For any square integer `x` coprime to `s : ℤ`, the Jacobi symbol `jacobiSym x s` equals `1`. -/
theorem eq_one_of_isSquare_of_isCoprime {x : ℤ} {s : ℕ} (hx : IsSquare x)
    (hcop : IsCoprime x (s : ℤ)) : jacobiSym x s = 1 := by
  rcases hx with ⟨r, rfl⟩
  have hrcop : IsCoprime r (s : ℤ) := hcop.of_mul_left_left
  rw [← sq]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hrcop)

end jacobiSym

namespace LinearRecurrence

open _root_.LinearRecurrence

/-! ### Section 1: Non-degenerate binary recurrences, Binet formulas, and associate norms -/

/-- An integer binary recurrence $U_{n + 2} = A U_{n + 1} + B U_n$ with initial values
$U_0, U_1 \in \mathbb{Z}$ is non-degenerate when $A \neq 0$, $B \neq 0$,
$U_1^2 - A U_0 U_1 - B U_0^2 \neq 0$, and for every pair of complex characteristic roots
$\alpha, \beta \in \mathbb{C}$ satisfying $\alpha + \beta = A$ and $\alpha \beta = -B$, the ratio
$\alpha / \beta$ is not a root of unity (`(α / β) ^ m ≠ 1` for all `m > 0`). -/
def IsBinaryRecurrenceNondegenerate (U₀ U₁ A B : ℤ) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ U₁ ^ 2 - A * U₀ * U₁ - B * U₀ ^ 2 ≠ 0 ∧
    ∀ α β : ℂ, α + β = A → α * β = -B → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1

/-- Definitional unfolding of `LinearRecurrence.IsBinaryRecurrenceNondegenerate`. -/
theorem isBinaryRecurrenceNondegenerate_def (U₀ U₁ A B : ℤ) :
    IsBinaryRecurrenceNondegenerate U₀ U₁ A B =
      (A ≠ 0 ∧ B ≠ 0 ∧ U₁ ^ 2 - A * U₀ * U₁ - B * U₀ ^ 2 ≠ 0 ∧
        ∀ α β : ℂ, α + β = A → α * β = -B → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1) :=
  rfl

@[simp, grind =]
theorem isBinaryRecurrenceNondegenerate_iff {U₀ U₁ A B : ℤ} :
    IsBinaryRecurrenceNondegenerate U₀ U₁ A B ↔
      A ≠ 0 ∧ B ≠ 0 ∧ U₁ ^ 2 - A * U₀ * U₁ - B * U₀ ^ 2 ≠ 0 ∧
        ∀ α β : ℂ, α + β = A → α * β = -B → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1 :=
  Iff.rfl

/-- Every pair of complex characteristic roots `α, β` of a non-degenerate integer binary recurrence
is distinct (`α ≠ β`). -/
theorem IsBinaryRecurrenceNondegenerate.root_ne {U₀ U₁ A B : ℤ}
    (h : IsBinaryRecurrenceNondegenerate U₀ U₁ A B) {α β : ℂ}
    (hsum : α + β = A) (hprod : α * β = -B) : α ≠ β := by
  intro heq
  have hB : (B : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.2.1
  have hβ : β ≠ 0 := by
    intro hβ0
    rw [hβ0, mul_zero, eq_comm, neg_eq_zero] at hprod
    exact hB hprod
  have hne1 := h.2.2.2 α β hsum hprod 1 zero_lt_one
  rw [heq, pow_one, div_self hβ] at hne1
  exact hne1 rfl

/-- **Distinct-root Binet formula for integer Horadam sequences over any field `K`.** Whenever
`α, β : K` satisfy `α + β = A`, `α * β = -B`, and `α ≠ β`,
`(horadam U₀ U₁ A B n : K) = ((U₁ - β * U₀) * α ^ n - (U₁ - α * U₀) * β ^ n) / (α - β)`. -/
theorem horadam_int_eq_div_of_ne {K : Type*} [Field K] (U₀ U₁ A B : ℤ) {α β : K}
    (hsum : α + β = A) (hprod : α * β = -B) (hne : α ≠ β) (n : ℕ) :
    ((horadam U₀ U₁ A B n : ℤ) : K) =
      (((U₁ : K) - β * (U₀ : K)) * α ^ n - ((U₁ : K) - α * (U₀ : K)) * β ^ n) / (α - β) := by
  have hmap := horadam_map (Int.castRingHom K) U₀ U₁ A B n
  simp only [eq_intCast] at hmap
  have hB : -(α * β) = (B : K) := by linear_combination -hprod
  have hbinet := horadam_eq_div_of_ne (U₀ : K) (U₁ : K) hne n
  rw [hsum, hB] at hbinet
  rw [hmap, hbinet]
  ring

/-- **Complex Binet formula for non-degenerate integer binary recurrences.** If
`IsBinaryRecurrenceNondegenerate U₀ U₁ A B` holds and `α, β : ℂ` satisfy `α + β = A` and
`α * β = -B`, then `((horadam U₀ U₁ A B n : ℤ) : ℂ)` is given by the Binet quotient. -/
theorem horadam_int_eq_div_of_isBinaryRecurrenceNondegenerate {U₀ U₁ A B : ℤ}
    (h : IsBinaryRecurrenceNondegenerate U₀ U₁ A B) {α β : ℂ}
    (hsum : α + β = A) (hprod : α * β = -B) (n : ℕ) :
    ((horadam U₀ U₁ A B n : ℤ) : ℂ) =
      (((U₁ : ℂ) - β * (U₀ : ℂ)) * α ^ n - ((U₁ : ℂ) - α * (U₀ : ℂ)) * β ^ n) / (α - β) :=
  horadam_int_eq_div_of_ne U₀ U₁ A B hsum hprod (h.root_ne hsum hprod) n

/-- **Real Binet formula for positive-discriminant integer binary recurrences.** When
`0 < A ^ 2 + 4 * B`, `((horadam U₀ U₁ A B n : ℤ) : ℝ)` is given explicitly in terms of the real
characteristic roots `((A : ℝ) ± Real.sqrt ((A : ℝ) ^ 2 + 4 * (B : ℝ))) / 2`. -/
theorem horadam_int_real_eq_div_of_discriminant_pos (U₀ U₁ A B : ℤ)
    (hD : 0 < A ^ 2 + 4 * B) (n : ℕ) :
    ((horadam U₀ U₁ A B n : ℤ) : ℝ) =
      (((U₁ : ℝ) - ((A - Real.sqrt (A ^ 2 + 4 * B)) / 2) * (U₀ : ℝ)) *
          ((A + Real.sqrt (A ^ 2 + 4 * B)) / 2) ^ n -
        ((U₁ : ℝ) - ((A + Real.sqrt (A ^ 2 + 4 * B)) / 2) * (U₀ : ℝ)) *
          ((A - Real.sqrt (A ^ 2 + 4 * B)) / 2) ^ n) /
      (((A + Real.sqrt (A ^ 2 + 4 * B)) / 2) - ((A - Real.sqrt (A ^ 2 + 4 * B)) / 2)) := by
  have hD' : (0 : ℝ) < (A : ℝ) ^ 2 + 4 * (B : ℝ) := by exact_mod_cast hD
  have hmap := horadam_map (Int.castRingHom ℝ) U₀ U₁ A B n
  simp only [eq_intCast] at hmap
  rw [hmap, horadam_real_hyperbolic (U₀ : ℝ) (U₁ : ℝ) hD' n, horadamRootPlus_def,
    horadamRootMinus_def]
  ring

/-- For every integer `k ≥ 1`, the `k`-Fibonacci recurrence parameters `(0, 1, k, 1)` form a
non-degenerate binary recurrence. -/
theorem isBinaryRecurrenceNondegenerate_zero_one_one {k : ℤ} (hk : 1 ≤ k) :
    IsBinaryRecurrenceNondegenerate 0 1 k 1 := by
  refine ⟨by omega, one_ne_zero, by norm_num, ?_⟩
  intro α β hsum hprod m hm hpow
  set φ : ℝ := horadamRootPlus (k : ℝ) 1
  set ψ : ℝ := horadamRootMinus (k : ℝ) 1
  have hΔ : (0 : ℝ) < (k : ℝ) ^ 2 + 4 * 1 := by positivity
  have hφψ_sum : φ + ψ = (k : ℝ) := horadamRootPlus_add_horadamRootMinus (k : ℝ) 1
  have hφψ_prod : φ * ψ = -1 := by simpa using horadamRootPlus_mul_horadamRootMinus hΔ.le
  have hφψ_sub : φ - ψ = Real.sqrt ((k : ℝ) ^ 2 + 4 * 1) :=
    horadamRootPlus_sub_horadamRootMinus (k : ℝ) 1
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_gt : (k : ℝ) < Real.sqrt ((k : ℝ) ^ 2 + 4 * 1) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
    refine (Real.lt_sqrt hk0).mpr ?_
    linarith
  have hφ_gt_one : 1 < φ := by linarith
  have hψ_neg : ψ < 0 := by linarith
  have hnegψ_lt_one : -ψ < 1 := by nlinarith
  have hfac : (α - (φ : ℂ)) * (α - (ψ : ℂ)) = 0 := by
    have hsumC : (φ : ℂ) + (ψ : ℂ) = α + β := by
      rw [hsum, ← Complex.ofReal_add, hφψ_sum, Complex.ofReal_intCast]
    have hprodC : (φ : ℂ) * (ψ : ℂ) = α * β := by
      rw [hprod, ← Complex.ofReal_mul, hφψ_prod]
      norm_num
    linear_combination -α * hsumC + hprodC
  have hpow_ne : ∀ {u v : ℝ}, 1 < u → -1 < v → v < 0 → ((u : ℂ) / (v : ℂ)) ^ m ≠ 1 ∧
      ((v : ℂ) / (u : ℂ)) ^ m ≠ 1 := by
    intro u v hu hv1 hv0
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hv0' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne
    have habs_lt : |v| < |u| := by
      rw [abs_of_neg hv0, abs_of_pos (by linarith)]
      linarith
    have hpow_lt : |v| ^ m < |u| ^ m :=
       pow_lt_pow_left₀ habs_lt (abs_nonneg v) hm.ne'
    constructor
    · intro h1
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hv0')] at h1
      have hreal : u ^ m = v ^ m := Complex.ofReal_injective (by simpa using h1)
      have habs_eq : |u| ^ m = |v| ^ m := by rw [← abs_pow, ← abs_pow, hreal]
      linarith
    · intro h2
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hu0)] at h2
      have hreal : v ^ m = u ^ m := Complex.ofReal_injective (by simpa using h2)
      have habs_eq : |v| ^ m = |u| ^ m := by rw [← abs_pow, ← abs_pow, hreal]
      linarith
  rcases mul_eq_zero.mp hfac with hα | hα
  · have hα_eq : α = (φ : ℂ) := sub_eq_zero.mp hα
    have hβ_eq : β = (ψ : ℂ) := by
      have hsumC : (φ : ℂ) + (ψ : ℂ) = α + β := by
        rw [hsum, ← Complex.ofReal_add, hφψ_sum, Complex.ofReal_intCast]
      linear_combination -hsumC - hα_eq
    rw [hα_eq, hβ_eq] at hpow
    exact (hpow_ne hφ_gt_one (by linarith) hψ_neg).1 hpow
  · have hα_eq : α = (ψ : ℂ) := sub_eq_zero.mp hα
    have hβ_eq : β = (φ : ℂ) := by
      have hsumC : (φ : ℂ) + (ψ : ℂ) = α + β := by
        rw [hsum, ← Complex.ofReal_add, hφψ_sum, Complex.ofReal_intCast]
      linear_combination -hsumC - hα_eq
    rw [hα_eq, hβ_eq] at hpow
    exact (hpow_ne hφ_gt_one (by linarith) hψ_neg).2 hpow

/-- Sharpness of `1 ≤ k`: at `k = 0`, the recurrence `(0, 1, 0, 1)` is degenerate (`A = 0`). -/
theorem not_isBinaryRecurrenceNondegenerate_zero_one_zero_one :
    ¬ IsBinaryRecurrenceNondegenerate 0 1 0 1 := by
  rw [isBinaryRecurrenceNondegenerate_iff]
  push Not
  intro h0
  exact absurd rfl h0

/-- Root-of-unity degeneracy witness with `A ≠ 0`, `B ≠ 0`, and
`U₁ ^ 2 - A * U₀ * U₁ - B * U₀ ^ 2 ≠ 0`: the recurrence `(0, 1, 1, -1)` has characteristic roots
`(1 ± i √3) / 2` whose ratio has cube `1`. -/
theorem not_isBinaryRecurrenceNondegenerate_zero_one_one_neg_one :
    ¬ IsBinaryRecurrenceNondegenerate 0 1 1 (-1) := by
  rintro ⟨_, _, _, hroot⟩
  set s : ℂ := Complex.ofReal (Real.sqrt 3)
  have hs2 : s ^ 2 = 3 := by
    simp only [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  set α : ℂ := (1 + Complex.I * s) / 2
  set β : ℂ := (1 - Complex.I * s) / 2
  have hsum : α + β = (1 : ℤ) := by
    simp only [α, β, Int.cast_one]
    ring
  have hprod : α * β = -((-1 : ℤ) : ℂ) := by
    have hcalc : α * β = (1 - Complex.I ^ 2 * s ^ 2) / 4 := by
      simp only [α, β]
      ring
    rw [hcalc, Complex.I_sq, hs2]
    norm_num
  have hα3 : α ^ 3 = -1 := by
    have hcalc : α ^ 3 = (1 + 3 * Complex.I * s + 3 * Complex.I ^ 2 * s ^ 2 +
        Complex.I ^ 2 * Complex.I * s ^ 2 * s) / 8 := by
      simp only [α]
      ring
    rw [hcalc, Complex.I_sq, hs2]
    ring
  have hβ3 : β ^ 3 = -1 := by
    have hcalc : β ^ 3 = (1 - 3 * Complex.I * s + 3 * Complex.I ^ 2 * s ^ 2 -
        Complex.I ^ 2 * Complex.I * s ^ 2 * s) / 8 := by
      simp only [β]
      ring
    rw [hcalc, Complex.I_sq, hs2]
    ring
  have hdiv3 : (α / β) ^ 3 = 1 := by
    rw [div_pow, hα3, hβ3]
    norm_num
  exact hroot α β hsum hprod 3 (by norm_num) hdiv3

/-- **Associate binary recurrence norm identity at `B = 1`.** Over any commutative ring `R`,
`horadamAssoc U₀ U₁ A 1 n ^ 2 - (A ^ 2 + 4) * horadam U₀ U₁ A 1 n ^ 2 =
  4 * (U₁ ^ 2 - A * U₀ * U₁ - U₀ ^ 2) * (-1) ^ n`. -/
theorem horadamAssoc_sq_sub_add_four_mul_horadam_sq {R : Type*} [CommRing R]
    (U₀ U₁ A : R) (n : ℕ) :
    horadamAssoc U₀ U₁ A 1 n ^ 2 - (A ^ 2 + 4) * horadam U₀ U₁ A 1 n ^ 2 =
      4 * (U₁ ^ 2 - A * U₀ * U₁ - U₀ ^ 2) * (-1) ^ n := by
  simpa only [mul_one, one_mul] using
    horadamAssoc_sq_sub_discriminant_mul_horadam_sq U₀ U₁ A 1 n

/-! ### Section 1: Quartic genus-`1` curves and quadratic discriminant square obstructions -/

/-- **Quartic genus-`1` curve parameterization via `k`-Fibonacci and `k`-Lucas numbers.** For
`1 ≤ k` in `ℤ`, arbitrary integers `a, b, c, z, y : ℤ`, and `n : ℕ`, the point `(z, y)` lies on
`y ^ 2 = a ^ 2 * (k ^ 2 + 4) * (z + b) ^ 2 * (z + c) ^ 2 + 4 * (-1) ^ n` if and only if
`a * (z + b) * (z + c) = ± kFib k m` and `y = ± kLucas k m` for some `m : ℕ` with
`m % 2 = n % 2`. -/
theorem sq_eq_mul_sq_add_four_mul_neg_one_pow_iff {k : ℤ} (hk : 1 ≤ k)
    (a b c z y : ℤ) (n : ℕ) :
    y ^ 2 = a ^ 2 * (k ^ 2 + 4) * (z + b) ^ 2 * (z + c) ^ 2 + 4 * (-1) ^ n ↔
      ∃ m : ℕ, m % 2 = n % 2 ∧
        (a * (z + b) * (z + c) = kFib k m ∨ a * (z + b) * (z + c) = -kFib k m) ∧
        (y = kLucas k m ∨ y = -kLucas k m) := by
  have heq :
      (y ^ 2 = a ^ 2 * (k ^ 2 + 4) * (z + b) ^ 2 * (z + c) ^ 2 + 4 * (-1) ^ n) ↔
        (y ^ 2 - (k ^ 2 + 4) * (a * (z + b) * (z + c)) ^ 2 = 4 * (-1) ^ n) := by
    constructor <;> intro h <;> linear_combination h
  rw [heq, sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff hk n]

/-- **Abscissa characterization of integer points on the quartic genus-`1` curve.** For `1 ≤ k` in
`ℤ`, `a, b, c, z : ℤ`, and `n : ℕ`, there exists `y : ℤ` with
`y ^ 2 = a ^ 2 * (k ^ 2 + 4) * (z + b) ^ 2 * (z + c) ^ 2 + 4 * (-1) ^ n` if and only if
`a * (z + b) * (z + c) = ± kFib k m` for some `m : ℕ` with `m % 2 = n % 2`. -/
theorem exists_sq_eq_mul_sq_add_four_mul_neg_one_pow_iff {k : ℤ} (hk : 1 ≤ k)
    (a b c z : ℤ) (n : ℕ) :
    (∃ y : ℤ, y ^ 2 = a ^ 2 * (k ^ 2 + 4) * (z + b) ^ 2 * (z + c) ^ 2 + 4 * (-1) ^ n) ↔
      ∃ m : ℕ, m % 2 = n % 2 ∧
        (a * (z + b) * (z + c) = kFib k m ∨ a * (z + b) * (z + c) = -kFib k m) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨m, hmod, hF, _⟩ := (sq_eq_mul_sq_add_four_mul_neg_one_pow_iff hk a b c z y n).mp hy
    exact ⟨m, hmod, hF⟩
  · rintro ⟨m, hmod, hF⟩
    exact ⟨kLucas k m,
      (sq_eq_mul_sq_add_four_mul_neg_one_pow_iff hk a b c z (kLucas k m) n).mpr
        ⟨m, hmod, hF, Or.inl rfl⟩⟩

/-- **Completing-the-square discriminant identity.** Whenever `a * (x + b) * (x + c) = u` in a
commutative ring `R`, `4 * a * u + (a * (b - c)) ^ 2 = (2 * a * x + a * (b + c)) ^ 2`. -/
theorem four_mul_add_sq_eq_sq_of_mul_eq {R : Type*} [CommRing R] {a b c x u : R}
    (h : a * (x + b) * (x + c) = u) :
    4 * a * u + (a * (b - c)) ^ 2 = (2 * a * x + a * (b + c)) ^ 2 := by
  linear_combination 4 * a * h.symm

/-- Whenever `a * (x + b) * (x + c) = u` in a commutative ring `R`, the discriminant expression
`4 * a * u + (a * (b - c)) ^ 2` is a square in `R`. -/
theorem isSquare_four_mul_add_sq_of_mul_eq {R : Type*} [CommRing R] {a b c x u : R}
    (h : a * (x + b) * (x + c) = u) :
    IsSquare (4 * a * u + (a * (b - c)) ^ 2) :=
  ⟨2 * a * x + a * (b + c), by linear_combination 4 * a * h.symm⟩

/-- **Exact integer quadratic solvability criterion at `a = 1`.** For all `b, c, u : ℤ`, there
exists `x : ℤ` with `(x + b) * (x + c) = u` if and only if `4 * u + (b - c) ^ 2` is a square in
`ℤ`. -/
theorem exists_int_mul_eq_iff_isSquare (b c u : ℤ) :
    (∃ x : ℤ, (x + b) * (x + c) = u) ↔ IsSquare (4 * u + (b - c) ^ 2) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨2 * x + (b + c), by linear_combination 4 * hx.symm⟩
  · rintro ⟨w, hw⟩
    have hpar : (2 : ℤ) ∣ w - (b + c) := by
      have hid : w ^ 2 - (b + c) ^ 2 = 4 * (u - b * c) := by linear_combination -hw
      have heven : (2 : ℤ) ∣ w ^ 2 - (b + c) ^ 2 - w * (w - 1) + (b + c) * (b + c - 1) := by
        rw [hid]
        exact dvd_add (dvd_sub ⟨2 * (u - b * c), by ring⟩ (Int.even_mul_pred_self w).two_dvd)
          (Int.even_mul_pred_self (b + c)).two_dvd
      have hlin : w - (b + c) = w ^ 2 - (b + c) ^ 2 - w * (w - 1) + (b + c) * (b + c - 1) := by
        ring
      rwa [hlin]
    obtain ⟨x, hx⟩ := hpar
    refine ⟨x, ?_⟩
    have hw_eq : w = 2 * x + (b + c) := by linarith
    rw [hw_eq] at hw
    have h4 : 4 * ((x + b) * (x + c) - u) = 0 := by linear_combination -hw
    omega

/-- **Exact rational quadratic solvability criterion for arbitrary `a ≠ 0`.** For integers
`a, b, c, u : ℤ` with `a ≠ 0`, there exists `x : ℚ` with `(a : ℚ) * (x + b) * (x + c) = u` if and
only if `4 * a * u + (a * (b - c)) ^ 2` is a square in `ℤ`. -/
theorem exists_rat_mul_eq_iff_isSquare {a : ℤ} (ha : a ≠ 0) (b c u : ℤ) :
    (∃ x : ℚ, (a : ℚ) * (x + b) * (x + c) = u) ↔ IsSquare (4 * a * u + (a * (b - c)) ^ 2) := by
  constructor
  · rintro ⟨x, hx⟩
    set q : ℚ := 2 * a * x + a * (b + c)
    have hq2 : q ^ 2 = ((4 * a * u + (a * (b - c)) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linear_combination 4 * (a : ℚ) * hx
    have hsqQ : IsSquare ((4 * a * u + (a * (b - c)) ^ 2 : ℤ) : ℚ) := ⟨q, by rw [← sq, hq2]⟩
    exact Rat.isSquare_intCast_iff.mp hsqQ
  · rintro ⟨w, hw⟩
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    refine ⟨((w : ℚ) - (a : ℚ) * ((b : ℚ) + (c : ℚ))) / (2 * (a : ℚ)), ?_⟩
    have hwQ : (4 : ℚ) * a * u + (a * ((b : ℚ) - c)) ^ 2 = (w : ℚ) ^ 2 := by
      exact_mod_cast hw.trans (sq w).symm
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) haQ)
    field_simp [haQ]
    linear_combination -hwQ

/-- If `a * (x + b) * (x + c) = kFib k n` over `ℤ`, then `4 * a * kFib k n + (a * (b - c)) ^ 2` is
a square. -/
theorem isSquare_four_mul_kFib_add_sq_of_eq {a b c x k : ℤ} {n : ℕ}
    (h : a * (x + b) * (x + c) = kFib k n) :
    IsSquare (4 * a * kFib k n + (a * (b - c)) ^ 2) :=
  isSquare_four_mul_add_sq_of_mul_eq h

/-- If `a * (x + b) * (x + c) = -kFib k n` over `ℤ`, then `-4 * a * kFib k n + (a * (b - c)) ^ 2`
is a square. -/
theorem isSquare_neg_four_mul_kFib_add_sq_of_eq {a b c x k : ℤ} {n : ℕ}
    (h : a * (x + b) * (x + c) = -kFib k n) :
    IsSquare (-4 * a * kFib k n + (a * (b - c)) ^ 2) := by
  have hsq := isSquare_four_mul_add_sq_of_mul_eq h
  rwa [show 4 * a * -kFib k n = -4 * a * kFib k n by ring] at hsq

/-- **Jacobi symbol `-1` obstruction (`+F_{k, n}` branch).** If `a * (x + b) * (x + c) = kFib k n`,
then `jacobiSym (4 * a * kFib k n + (a * (b - c)) ^ 2) s ≠ -1` for every `s : ℕ`. -/
theorem jacobiSym_four_mul_kFib_add_sq_ne_neg_one {a b c x k : ℤ} {n : ℕ}
    (h : a * (x + b) * (x + c) = kFib k n) (s : ℕ) :
    jacobiSym (4 * a * kFib k n + (a * (b - c)) ^ 2) s ≠ -1 :=
  jacobiSym.ne_neg_one_of_isSquare (isSquare_four_mul_kFib_add_sq_of_eq h) s

/-- **Jacobi symbol `-1` obstruction (`-F_{k, n}` branch).** If
`a * (x + b) * (x + c) = -kFib k n`, then
`jacobiSym (-4 * a * kFib k n + (a * (b - c)) ^ 2) s ≠ -1` for every `s : ℕ`. -/
theorem jacobiSym_neg_four_mul_kFib_add_sq_ne_neg_one {a b c x k : ℤ} {n : ℕ}
    (h : a * (x + b) * (x + c) = -kFib k n) (s : ℕ) :
    jacobiSym (-4 * a * kFib k n + (a * (b - c)) ^ 2) s ≠ -1 :=
  jacobiSym.ne_neg_one_of_isSquare (isSquare_neg_four_mul_kFib_add_sq_of_eq h) s

/-- **Coprime Jacobi symbol `= 1` consequence (`+F_{k, n}` branch).** If
`a * (x + b) * (x + c) = kFib k n` and `4 * a * kFib k n + (a * (b - c)) ^ 2` is coprime to `s`,
then `jacobiSym (4 * a * kFib k n + (a * (b - c)) ^ 2) s = 1`. -/
theorem jacobiSym_four_mul_kFib_add_sq_eq_one {a b c x k : ℤ} {n s : ℕ}
    (h : a * (x + b) * (x + c) = kFib k n)
    (hcop : IsCoprime (4 * a * kFib k n + (a * (b - c)) ^ 2) (s : ℤ)) :
    jacobiSym (4 * a * kFib k n + (a * (b - c)) ^ 2) s = 1 :=
  jacobiSym.eq_one_of_isSquare_of_isCoprime (isSquare_four_mul_kFib_add_sq_of_eq h) hcop

/-- **Coprime Jacobi symbol `= 1` consequence (`-F_{k, n}` branch).** If
`a * (x + b) * (x + c) = -kFib k n` and `-4 * a * kFib k n + (a * (b - c)) ^ 2` is coprime to `s`,
then `jacobiSym (-4 * a * kFib k n + (a * (b - c)) ^ 2) s = 1`. -/
theorem jacobiSym_neg_four_mul_kFib_add_sq_eq_one {a b c x k : ℤ} {n s : ℕ}
    (h : a * (x + b) * (x + c) = -kFib k n)
    (hcop : IsCoprime (-4 * a * kFib k n + (a * (b - c)) ^ 2) (s : ℤ)) :
    jacobiSym (-4 * a * kFib k n + (a * (b - c)) ^ 2) s = 1 :=
  jacobiSym.eq_one_of_isSquare_of_isCoprime (isSquare_neg_four_mul_kFib_add_sq_of_eq h) hcop

/-- Concrete witness at `(k, n, a, b, c) = (1, 3, 8, 0, 0)` showing that for `a ≠ ±1`, squareness
of `4 * a * kFib k n + (a * (b - c)) ^ 2` does not imply an *integer* root `x : ℤ` of
`a * (x + b) * (x + c) = kFib k n`. -/
theorem isSquare_and_not_exists_int_mul_eq_kFib :
    (8 : ℤ) ≠ 0 ∧
      IsSquare (4 * (8 : ℤ) * kFib 1 3 + ((8 : ℤ) * (0 - 0)) ^ 2) ∧
      ¬ ∃ x : ℤ, (8 : ℤ) * (x + 0) * (x + 0) = kFib 1 3 := by
  have hF3 : kFib (1 : ℤ) 3 = 2 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, kFib_add_two, kFib_two, kFib_one]
    norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hF3]
    exact ⟨8, by norm_num⟩
  · rintro ⟨x, hx⟩
    rw [hF3] at hx
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hx1 : x ≤ -1 := by omega
      nlinarith
    · norm_num at hx
    · have hx1 : 1 ≤ x := by omega
      nlinarith

/-- Concrete witness at `(k, n, a, b, c, s) = (1, 0, 1, 0, 3, 3)` showing that when the odd modulus
`s` is not coprime to `4 * a * kFib k n + (a * (b - c)) ^ 2`, the Jacobi symbol equals `0` rather
than `1`. -/
theorem exists_int_mul_eq_kFib_and_jacobiSym_eq_zero :
    (∃ x : ℤ, (1 : ℤ) * (x + 0) * (x + 3) = kFib 1 0) ∧
      Odd 3 ∧
      jacobiSym (4 * (1 : ℤ) * kFib 1 0 + ((1 : ℤ) * (0 - 3)) ^ 2) 3 = 0 := by
  refine ⟨⟨0, by simp⟩, by decide, ?_⟩
  rw [kFib_zero]
  norm_num
  exact jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩

/-! ### Section 2: Period-`6` modular congruences for `kLucas` and `kFib` -/

private lemma four_dvd_sq_add_three_of_odd {k : ℤ} (hk : Odd k) : (4 : ℤ) ∣ k ^ 2 + 3 := by
  obtain ⟨r, rfl⟩ := hk
  exact ⟨r ^ 2 + r + 1, by ring⟩

private lemma eight_dvd_sq_sub_one_of_odd {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self r
  refine ⟨t, ?_⟩
  calc
    (2 * r + 1) ^ 2 - 1 = 4 * (r * (r + 1)) := by ring
    _ = 4 * (t + t) := by rw [ht]
    _ = 8 * t := by ring

private lemma sq_emod_eight_eq_one_of_odd {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨t, ht⟩ := eight_dvd_sq_sub_one_of_odd hx
  omega

private lemma sq_emod_four_eq_one_of_odd {x : ℤ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  have h8 := sq_emod_eight_eq_one_of_odd hx
  omega

/-- For odd `k : ℤ`, `kLucas k` is periodic with period `6` modulo `4`. -/
theorem kLucas_add_six_modEq_four {k : ℤ} (hk : Odd k) (m : ℕ) :
    kLucas k (m + 6) ≡ kLucas k m [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  have h0 := kLucas_add_two k m
  have h1 := kLucas_add_two k (m + 1)
  have h2 := kLucas_add_two k (m + 2)
  have h3 := kLucas_add_two k (m + 3)
  have h4 := kLucas_add_two k (m + 4)
  have hid : kLucas k m - kLucas k (m + 6) =
      -((k ^ 2 + 3) * (k * (k ^ 2 + 1) * kLucas k (m + 1) + k ^ 2 * kLucas k m)) := by
    linear_combination -(h4 + k * h3 + (k ^ 2 + 1) * h2 + (k ^ 3 + 2 * k) * h1 +
      (k ^ 4 + 3 * k ^ 2 + 1) * h0)
  rw [hid, dvd_neg]
  exact dvd_mul_of_dvd_left (four_dvd_sq_add_three_of_odd hk) _

/-- For odd `k : ℤ`, `kFib k` is periodic with period `6` modulo `4`. -/
theorem kFib_add_six_modEq_four {k : ℤ} (hk : Odd k) (m : ℕ) :
    kFib k (m + 6) ≡ kFib k m [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  have h0 := kFib_add_two k m
  have h1 := kFib_add_two k (m + 1)
  have h2 := kFib_add_two k (m + 2)
  have h3 := kFib_add_two k (m + 3)
  have h4 := kFib_add_two k (m + 4)
  have hid : kFib k m - kFib k (m + 6) =
      -((k ^ 2 + 3) * (k * (k ^ 2 + 1) * kFib k (m + 1) + k ^ 2 * kFib k m)) := by
    linear_combination -(h4 + k * h3 + (k ^ 2 + 1) * h2 + (k ^ 3 + 2 * k) * h1 +
      (k ^ 4 + 3 * k ^ 2 + 1) * h0)
  rw [hid, dvd_neg]
  exact dvd_mul_of_dvd_left (four_dvd_sq_add_three_of_odd hk) _

private lemma kLucas_mod_six_modEq_four {k : ℤ} (hk : Odd k) (n : ℕ) :
    kLucas k n ≡ kLucas k (n % 6) [ZMOD 4] := by
  have haux : ∀ q r : ℕ, kLucas k (r + 6 * q) ≡ kLucas k r [ZMOD 4] := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 6 * (q + 1) = (r + 6 * q) + 6 by omega]
      exact (kLucas_add_six_modEq_four hk (r + 6 * q)).trans ih
  have hdiv : n % 6 + 6 * (n / 6) = n := Nat.mod_add_div n 6
  simpa [hdiv] using haux (n / 6) (n % 6)

private lemma kFib_mod_six_modEq_four {k : ℤ} (hk : Odd k) (n : ℕ) :
    kFib k n ≡ kFib k (n % 6) [ZMOD 4] := by
  have haux : ∀ q r : ℕ, kFib k (r + 6 * q) ≡ kFib k r [ZMOD 4] := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 6 * (q + 1) = (r + 6 * q) + 6 by omega]
      exact (kFib_add_six_modEq_four hk (r + 6 * q)).trans ih
  have hdiv : n % 6 + 6 * (n / 6) = n := Nat.mod_add_div n 6
  simpa [hdiv] using haux (n / 6) (n % 6)

/-- For odd `k : ℤ` and `n : ℕ` with `n % 6 = 2 ∨ n % 6 = 4`, `kLucas k n % 4 = 3`. -/
theorem kLucas_emod_four_eq_three {k : ℤ} (hk : Odd k) {n : ℕ}
    (hn : n % 6 = 2 ∨ n % 6 = 4) : kLucas k n % 4 = 3 := by
  have hmod := (kLucas_mod_six_modEq_four hk n).eq
  have hk2 : k ^ 2 % 4 = 1 := sq_emod_four_eq_one_of_odd hk
  rcases hn with h2 | h4
  · rw [h2, kLucas_two] at hmod
    omega
  · rw [h4] at hmod
    have hL3 := kLucas_add_two k 1
    have hL4' := kLucas_add_two k 2
    rw [kLucas_two, kLucas_one] at hL3
    rw [kLucas_two] at hL4'
    have hL4 : kLucas k 4 = k * (k ^ 2 + 3) * k + (k ^ 2 + 2) := by
      linear_combination hL4' + k * hL3
    obtain ⟨t, ht⟩ := four_dvd_sq_add_three_of_odd hk
    rw [hL4, ht] at hmod
    have hmul : k * (4 * t) * k + (k ^ 2 + 2) = 4 * (k ^ 2 * t) + (k ^ 2 + 2) := by ring
    rw [hmul] at hmod
    omega

/-- For odd `k : ℤ` and `n : ℕ` with `n % 6 = 2 ∨ n % 6 = 4`, `kLucas k (2 * n) % 8 = 7`. -/
theorem kLucas_two_mul_emod_eight_eq_seven {k : ℤ} (hk : Odd k) {n : ℕ}
    (hn : n % 6 = 2 ∨ n % 6 = 4) : kLucas k (2 * n) % 8 = 7 := by
  have heven : Even n := Nat.even_iff.mpr (by omega)
  have hL4 : kLucas k n % 4 = 3 := kLucas_emod_four_eq_three hk hn
  have hLodd : Odd (kLucas k n) := Int.odd_iff.mpr (by omega)
  have hsq8 : kLucas k n ^ 2 % 8 = 1 := sq_emod_eight_eq_one_of_odd hLodd
  rw [kLucas_two_mul, heven.neg_one_pow, mul_one]
  omega

private lemma negOnePow_half_sub_one_modEq_four {k : ℤ} (hk : Odd k) :
    ((k - 1) / 2).negOnePow ≡ k [ZMOD 4] := by
  obtain ⟨t, rfl⟩ := hk
  have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
  rw [hdiv]
  rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [Int.negOnePow_even _ ⟨s, rfl⟩]
    change (1 : ℤ) % 4 = (2 * (s + s) + 1) % 4
    omega
  · rw [Int.negOnePow_odd _ ⟨s, rfl⟩]
    change (-1 : ℤ) % 4 = (2 * (2 * s + 1) + 1) % 4
    omega

/-- For odd `k : ℤ` and `n % 6 = 2`, `kFib k n ≡ ((k - 1) / 2).negOnePow [ZMOD 4]`. -/
theorem kFib_modEq_four_of_emod_six_eq_two {k : ℤ} (hk : Odd k) {n : ℕ} (hn : n % 6 = 2) :
    kFib k n ≡ ((k - 1) / 2).negOnePow [ZMOD 4] := by
  have h1 : kFib k n ≡ kFib k 2 [ZMOD 4] := by simpa [hn] using kFib_mod_six_modEq_four hk n
  rw [kFib_two] at h1
  exact h1.trans (negOnePow_half_sub_one_modEq_four hk).symm

/-- For odd `k : ℤ` and `n % 6 = 4`, `kFib k n ≡ -((k - 1) / 2).negOnePow [ZMOD 4]`. -/
theorem kFib_modEq_four_of_emod_six_eq_four {k : ℤ} (hk : Odd k) {n : ℕ} (hn : n % 6 = 4) :
    kFib k n ≡ -((k - 1) / 2).negOnePow [ZMOD 4] := by
  have h1 : kFib k n ≡ kFib k 4 [ZMOD 4] := by simpa [hn] using kFib_mod_six_modEq_four hk n
  have hF4 : kFib k 4 ≡ -k [ZMOD 4] := by
    rw [Int.modEq_iff_dvd]
    have hF3 := kFib_add_two k 1
    have hF4' := kFib_add_two k 2
    rw [kFib_two, kFib_one] at hF3
    rw [kFib_two] at hF4'
    have hid : -k - kFib k 4 = -(k * (k ^ 2 + 3)) := by
      linear_combination -(hF4' + k * hF3)
    rw [hid, dvd_neg]
    exact dvd_mul_of_dvd_right (four_dvd_sq_add_three_of_odd hk) k
  exact (h1.trans hF4).trans (negOnePow_half_sub_one_modEq_four hk).symm.neg

/-- Combined modulo-`4` characterization of `kFib k n` for odd `k : ℤ` at `n % 6 = 2` and
`n % 6 = 4`. -/
theorem kFib_emod_four_of_odd {k : ℤ} (hk : Odd k) (n : ℕ) :
    (n % 6 = 2 → kFib k n ≡ ((k - 1) / 2).negOnePow [ZMOD 4] ∧ kFib k n % 4 = k % 4) ∧
      (n % 6 = 4 → kFib k n ≡ -((k - 1) / 2).negOnePow [ZMOD 4] ∧ kFib k n % 4 = (-k) % 4) := by
  refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_⟩
  · have hm := kFib_modEq_four_of_emod_six_eq_two hk h2
    exact ⟨hm, (hm.trans (negOnePow_half_sub_one_modEq_four hk)).eq⟩
  · have hm := kFib_modEq_four_of_emod_six_eq_four hk h4
    exact ⟨hm, (hm.trans (negOnePow_half_sub_one_modEq_four hk).neg).eq⟩

/-! ### Section 2: Master Jacobi symbol criterion and Fibonacci--Lucas specialization -/

private lemma isCoprime_natAbs_right_of_isCoprime {x y : ℤ} (h : IsCoprime x y) :
    IsCoprime x (y.natAbs : ℤ) := by
  set m : ℕ := y.natAbs
  rcases Int.natAbs_eq y with hy | hy
  · rwa [← hy]
  · obtain ⟨u, v, huv⟩ := h
    exact ⟨u, -v, by linear_combination huv - v * hy⟩

private lemma chi8_natAbs_eq_of_dvd_sub {M L : ℤ} (hL : 0 ≤ L) (hdvd : (8 : ℤ) ∣ M - L) :
    ZMod.χ₈ (M.natAbs : ZMod 8) = ZMod.χ₈ (L.toNat : ZMod 8) := by
  have hcast_eq : (M : ZMod 8) = (L : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨-t, by push_cast; linarith⟩
  have hL_cast : (L.toNat : ZMod 8) = (L : ZMod 8) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hL]
  rw [hL_cast, ← hcast_eq]
  set m : ℕ := M.natAbs
  rcases Int.natAbs_eq M with hM | hM
  · have hM' : (M : ZMod 8) = (m : ZMod 8) := by
      rw [hM, Int.cast_natCast]
    rw [hM']
  · have hM' : (M : ZMod 8) = -(m : ZMod 8) := by
      rw [hM, Int.cast_neg, Int.cast_natCast]
    rw [hM', ZMod.χ₈_neg]

/-- **Generalized Jacobi Symbol Criterion (`+4 * a` branch).** For arbitrary integers
`a, d, k : ℤ` and `n : ℕ` with `d` and `k` odd, `n % 6 = 2 ∨ n % 6 = 4`, and
`IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4)`,
`jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
  -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat`. -/
theorem jacobiSym_four_mul_kFib_two_mul_add_sq {a d k : ℤ} {n : ℕ}
    (hd : Odd d) (hk : Odd k) (hn : n % 6 = 2 ∨ n % 6 = 4)
    (hcop : IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n)
      (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4)) :
    jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
      -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
        (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  set F : ℤ := kFib k n
  set L : ℤ := kLucas k n
  set Δ : ℤ := k ^ 2 + 4
  set A₁ : ℤ := 4 * a * kFib k (2 * n) + d ^ 2
  set B₁ : ℤ := kLucas k (2 * n)
  set M : ℤ := 8 * a * F + d ^ 2 * L
  set N : ℤ := 64 * a ^ 2 + Δ * d ^ 4
  set R : ℤ := 8 * a * L - Δ * d ^ 2 * F
  have heven_n : Even n := Nat.even_iff.mpr (by omega)
  have hL_pos : 0 < L := kLucas_even_pos k heven_n
  have hB₁_pos : 0 < B₁ := kLucas_even_pos k (even_two_mul n)
  have hd_ne : d ≠ 0 := by obtain ⟨t, rfl⟩ := hd; omega
  have hN_pos : 0 < N := by
    have hd4 : 0 < d ^ 4 := by positivity
    have hΔ : 0 < Δ := by positivity
    positivity
  have hL_toNat : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hL_pos.le
  have hB₁_toNat : (B₁.toNat : ℤ) = B₁ := Int.toNat_of_nonneg hB₁_pos.le
  have hN_toNat : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN_pos.le
  have hL_natAbs : L.natAbs = L.toNat := by omega
  have hN_natAbs : N.natAbs = N.toNat := by omega
  -- Basic Pell and duplication identities
  have hPell : L ^ 2 - Δ * F ^ 2 = 4 := by
    simpa [L, F, Δ, heven_n.neg_one_pow] using kLucas_sq_sub_mul_kFib_sq k n
  have hF2 : kFib k (2 * n) = F * L := kFib_two_mul k n
  have hL2 : B₁ = L ^ 2 - 2 := by
    simpa [B₁, L, heven_n.neg_one_pow] using kLucas_two_mul k n
  have h2B₁ : 2 * B₁ = Δ * F ^ 2 + L ^ 2 := two_mul_kLucas_two_mul k n
  -- Congruence properties of L, B₁, M, and N
  have hL_mod4 : L % 4 = 3 := kLucas_emod_four_eq_three hk hn
  have hB₁_mod8 : B₁ % 8 = 7 := kLucas_two_mul_emod_eight_eq_seven hk hn
  have hB₁_toNat_mod8 : B₁.toNat % 8 = 7 := by omega
  have hB₁_toNat_mod4 : B₁.toNat % 4 = 3 := by omega
  have hB₁_odd : Odd B₁.toNat := Nat.odd_iff.mpr (by omega)
  have hL_toNat_mod4 : L.toNat % 4 = 3 := by omega
  have hL_odd : Odd L.toNat := Nat.odd_iff.mpr (by omega)
  have hML_dvd8 : (8 : ℤ) ∣ M - L := by
    obtain ⟨t, ht⟩ := eight_dvd_sq_sub_one_of_odd hd
    exact ⟨a * F + t * L, by linear_combination L * ht⟩
  have hM_mod4 : M % 4 = 3 := by
    obtain ⟨t, ht⟩ := hML_dvd8
    omega
  have hM_odd : Odd M.natAbs := by
    refine Nat.odd_iff.mpr ?_
    rcases Int.natAbs_eq M with hM | hM <;> omega
  have hN_mod4 : N % 4 = 1 := by
    have hd4 : (4 : ℤ) ∣ N - 1 := by
      obtain ⟨r, rfl⟩ := hd
      obtain ⟨s, rfl⟩ := hk
      refine ⟨16 * a ^ 2 + (s ^ 2 + s + 1) * (2 * r + 1) ^ 4 +
        4 * r ^ 4 + 8 * r ^ 3 + 6 * r ^ 2 + 2 * r, ?_⟩
      simp only [N, Δ]
      ring
    obtain ⟨t, ht⟩ := hd4
    omega
  have hN_toNat_mod4 : N.toNat % 4 = 1 := by omega
  have hN_odd : Odd N.toNat := Nat.odd_iff.mpr (by omega)
  -- Step 1: 2 * A₁ = L * M - d ^ 2 * B₁ and jacobiSym A₁ B₁.toNat = J(L | B₁) * J(M | B₁)
  have hid1 : 2 * A₁ = L * M - d ^ 2 * B₁ := by
    simp only [A₁, M, hF2, hL2]
    ring
  have hJ2_B₁ : jacobiSym 2 B₁.toNat = 1 := by
    rw [jacobiSym.at_two hB₁_odd, ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (by omega), ite_eq_left (Or.inr hB₁_toNat_mod8)]
  have hJA₁ : jacobiSym A₁ B₁.toNat = jacobiSym L B₁.toNat * jacobiSym M B₁.toNat := by
    have hmod : (2 * A₁) % (B₁.toNat : ℤ) = (L * M) % (B₁.toNat : ℤ) := by
      rw [hB₁_toNat]
      have hsub : 2 * A₁ = L * M + B₁ * (-d ^ 2) := by linear_combination hid1
      rw [hsub, Int.add_mul_emod_self_left]
    calc
      jacobiSym A₁ B₁.toNat = jacobiSym 2 B₁.toNat * jacobiSym A₁ B₁.toNat := by
        rw [hJ2_B₁, one_mul]
      _ = jacobiSym (2 * A₁) B₁.toNat := (jacobiSym.mul_left 2 A₁ B₁.toNat).symm
      _ = jacobiSym (L * M) B₁.toNat := jacobiSym.mod_left' hmod
      _ = jacobiSym L B₁.toNat * jacobiSym M B₁.toNat := jacobiSym.mul_left L M B₁.toNat
  -- Step 2: jacobiSym L B₁.toNat = ZMod.χ₈ L.toNat and jacobiSym M B₁.toNat = -jacobiSym B₁ |M|
  have hJL_B₁ : jacobiSym L B₁.toNat = ZMod.χ₈ L.toNat := by
    rw [jacobiSym.eq_neg_natAbs_of_emod_four_eq_three hL_mod4 hB₁_toNat_mod4,
      hB₁_toNat, hL_natAbs]
    have hmod : B₁ % (L.toNat : ℤ) = (-2 : ℤ) % (L.toNat : ℤ) := by
      rw [hL_toNat, hL2, show L ^ 2 - 2 = -2 + L * L by ring, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hmod, jacobiSym.neg 2 hL_odd,
      ZMod.χ₄_nat_three_mod_four hL_toNat_mod4, jacobiSym.at_two hL_odd]
    ring
  have hJM_B₁ : jacobiSym M B₁.toNat = -jacobiSym B₁ M.natAbs := by
    rw [jacobiSym.eq_neg_natAbs_of_emod_four_eq_three hM_mod4 hB₁_toNat_mod4, hB₁_toNat]
  -- Step 3: Coprimality IsCoprime R M via Cramer's linear combination 4 * N ∈ (R, M)
  have hRM_cop : IsCoprime R (M.natAbs : ℤ) := by
    have h4M : IsCoprime (4 : ℤ) M := ⟨M / 4 + 1, -1, by omega⟩
    obtain ⟨u, v, huv⟩ := h4M.mul_left hcop.symm
    have hlin : 4 * N = (8 * a * L + Δ * d ^ 2 * F) * R + (Δ * d ^ 2 * L - 8 * a * Δ * F) * M := by
      simp only [N, R, M]
      linear_combination -N * hPell
    have hRM : IsCoprime R M :=
      ⟨u * (8 * a * L + Δ * d ^ 2 * F), u * (Δ * d ^ 2 * L - 8 * a * Δ * F) + v,
        by linear_combination huv - u * hlin⟩
    exact isCoprime_natAbs_right_of_isCoprime hRM
  have hJR2 : jacobiSym (R ^ 2) M.natAbs = 1 :=
    jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hRM_cop)
  -- Step 4: 2 * B₁ * N = R ^ 2 + Δ * M ^ 2 yields jacobiSym B₁ |M| = χ₈ |M| * jacobiSym N |M|
  have hid2 : 2 * B₁ * N = R ^ 2 + Δ * M ^ 2 := by
    have h2 : (2 * B₁) * N = R ^ 2 + Δ * M ^ 2 := by
      rw [h2B₁]
      simp only [N, R, M]
      ring
    linear_combination h2
  have hJ2BN : jacobiSym 2 M.natAbs * jacobiSym B₁ M.natAbs * jacobiSym N M.natAbs = 1 := by
    have hMdvd : (M.natAbs : ℤ) ∣ Δ * M ^ 2 := by
      set m : ℕ := M.natAbs
      rcases Int.natAbs_eq M with hM | hM <;> exact ⟨Δ * m, by rw [hM]; ring⟩
    obtain ⟨q, hq⟩ := hMdvd
    have hmod : (2 * B₁ * N) % (M.natAbs : ℤ) = (R ^ 2) % (M.natAbs : ℤ) := by
      rw [hid2, hq, mul_comm (M.natAbs : ℤ) q, Int.add_mul_emod_self_right]
    have hprod := jacobiSym.mod_left' hmod
    rwa [hJR2, jacobiSym.mul_left, jacobiSym.mul_left] at hprod
  have hJ2M_sq : jacobiSym 2 M.natAbs * jacobiSym 2 M.natAbs = 1 := by
    rw [← sq, ← jacobiSym.pow_left, show (2 : ℤ) ^ 2 = 4 by norm_num, jacobiSym.at_four hM_odd]
  have hJNM_sq : jacobiSym N M.natAbs * jacobiSym N M.natAbs = 1 := by
    have hNM_cop : IsCoprime N (M.natAbs : ℤ) := isCoprime_natAbs_right_of_isCoprime hcop.symm
    rw [← sq]
    exact jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hNM_cop)
  have hJB₁_M : jacobiSym B₁ M.natAbs = ZMod.χ₈ M.natAbs * jacobiSym N M.natAbs := by
    calc
      jacobiSym B₁ M.natAbs =
          jacobiSym B₁ M.natAbs * (jacobiSym 2 M.natAbs * jacobiSym 2 M.natAbs) *
            (jacobiSym N M.natAbs * jacobiSym N M.natAbs) := by
        rw [hJ2M_sq, hJNM_sq, mul_one, mul_one]
      _ = (jacobiSym 2 M.natAbs * jacobiSym B₁ M.natAbs * jacobiSym N M.natAbs) *
            jacobiSym 2 M.natAbs * jacobiSym N M.natAbs := by ring
      _ = jacobiSym 2 M.natAbs * jacobiSym N M.natAbs := by rw [hJ2BN, one_mul]
      _ = ZMod.χ₈ M.natAbs * jacobiSym N M.natAbs := by rw [jacobiSym.at_two hM_odd]
  -- Step 5: Match χ₈(|M|) = χ₈(L) and flip jacobiSym N |M| = jacobiSym M N.toNat
  have hchi8_eq : (ZMod.χ₈ M.natAbs : ℤ) = (ZMod.χ₈ L.toNat : ℤ) := by
    exact congrArg Int.cast (chi8_natAbs_eq_of_dvd_sub hL_pos.le hML_dvd8)
  have hchi8_sq : (ZMod.χ₈ L.toNat : ℤ) * (ZMod.χ₈ L.toNat : ℤ) = 1 := by
    rw [← jacobiSym.at_two hL_odd, ← sq, ← jacobiSym.pow_left,
      show (2 : ℤ) ^ 2 = 4 by norm_num, jacobiSym.at_four hL_odd]
  have hJN_flip : jacobiSym N M.natAbs = jacobiSym M N.toNat := by
    rw [TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one hN_mod4 hM_odd, hN_natAbs]
    set m : ℕ := M.natAbs
    rcases Int.natAbs_eq M with hM | hM
    · rw [hM]
    · rw [hM, jacobiSym.neg _ hN_odd, ZMod.χ₄_nat_one_mod_four hN_toNat_mod4, one_mul]
  calc
    jacobiSym A₁ B₁.toNat
      = ZMod.χ₈ L.toNat * -(ZMod.χ₈ M.natAbs * jacobiSym N M.natAbs) := by
        rw [hJA₁, hJL_B₁, hJM_B₁, hJB₁_M]
    _ = -(((ZMod.χ₈ L.toNat : ℤ) * (ZMod.χ₈ L.toNat : ℤ)) * jacobiSym N M.natAbs) := by
        rw [hchi8_eq]
        ring
    _ = -jacobiSym M N.toNat := by rw [hchi8_sq, one_mul, hJN_flip]

/-- **Generalized Jacobi Symbol Criterion (`-4 * a` branch).** For arbitrary integers
`a, d, k : ℤ` and `n : ℕ` with `d` and `k` odd, `n % 6 = 2 ∨ n % 6 = 4`, and
`IsCoprime (-8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4)`,
`jacobiSym (-4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
  -jacobiSym (-8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat`. -/
theorem jacobiSym_neg_four_mul_kFib_two_mul_add_sq {a d k : ℤ} {n : ℕ}
    (hd : Odd d) (hk : Odd k) (hn : n % 6 = 2 ∨ n % 6 = 4)
    (hcop : IsCoprime (-8 * a * kFib k n + d ^ 2 * kLucas k n)
      (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4)) :
    jacobiSym (-4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
      -jacobiSym (-8 * a * kFib k n + d ^ 2 * kLucas k n)
        (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  have hcop' : IsCoprime (8 * (-a) * kFib k n + d ^ 2 * kLucas k n)
      (64 * (-a) ^ 2 + (k ^ 2 + 4) * d ^ 4) := by
    simpa [show 8 * (-a) = -8 * a by ring, show (-a) ^ 2 = a ^ 2 by ring] using hcop
  simpa [show 4 * (-a) = -4 * a by ring, show 8 * (-a) = -8 * a by ring,
    show (-a) ^ 2 = a ^ 2 by ring] using
    jacobiSym_four_mul_kFib_two_mul_add_sq hd hk hn hcop'

/-- **Fibonacci--Lucas Jacobi Symbol Criterion at `(k, a, d) = (1, 1, 3)` (`+4` branch).** When
`n % 6 = 2 ∨ n % 6 = 4` and `8 * fib n + 9 * lucas n` is coprime to `469`,
`jacobiSym (4 * fib (2 * n) + 9) (lucas (2 * n)) = -jacobiSym (8 * fib n + 9 * lucas n) 469`. -/
theorem jacobiSym_four_mul_fib_two_mul_add_nine {n : ℕ} (hn : n % 6 = 2 ∨ n % 6 = 4)
    (hcop : IsCoprime (8 * (Nat.fib n : ℤ) + 9 * (Nat.lucas n : ℤ)) 469) :
    jacobiSym (4 * (Nat.fib (2 * n) : ℤ) + 9) (Nat.lucas (2 * n)) =
      -jacobiSym (8 * (Nat.fib n : ℤ) + 9 * (Nat.lucas n : ℤ)) 469 := by
  have hd : Odd (3 : ℤ) := ⟨1, by ring⟩
  have hk : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hcop' : IsCoprime (8 * (1 : ℤ) * kFib 1 n + (3 : ℤ) ^ 2 * kLucas 1 n)
      (64 * (1 : ℤ) ^ 2 + ((1 : ℤ) ^ 2 + 4) * (3 : ℤ) ^ 4) := by
    simpa [kFib_one_eq_fib, kLucas_one_eq_lucas] using hcop
  have h := jacobiSym_four_mul_kFib_two_mul_add_sq hd hk hn hcop'
  simpa [kFib_one_eq_fib, kLucas_one_eq_lucas] using h

/-- **Fibonacci--Lucas Jacobi Symbol Criterion at `(k, a, d) = (1, 1, 3)` (`-4` branch).** When
`n % 6 = 2 ∨ n % 6 = 4` and `-8 * fib n + 9 * lucas n` is coprime to `469`,
`jacobiSym (-4 * fib (2 * n) + 9) (lucas (2 * n)) = -jacobiSym (-8 * fib n + 9 * lucas n) 469`. -/
theorem jacobiSym_neg_four_mul_fib_two_mul_add_nine {n : ℕ} (hn : n % 6 = 2 ∨ n % 6 = 4)
    (hcop : IsCoprime (-8 * (Nat.fib n : ℤ) + 9 * (Nat.lucas n : ℤ)) 469) :
    jacobiSym (-4 * (Nat.fib (2 * n) : ℤ) + 9) (Nat.lucas (2 * n)) =
      -jacobiSym (-8 * (Nat.fib n : ℤ) + 9 * (Nat.lucas n : ℤ)) 469 := by
  have hd : Odd (3 : ℤ) := ⟨1, by ring⟩
  have hk : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hcop' : IsCoprime (-8 * (1 : ℤ) * kFib 1 n + (3 : ℤ) ^ 2 * kLucas 1 n)
      (64 * (1 : ℤ) ^ 2 + ((1 : ℤ) ^ 2 + 4) * (3 : ℤ) ^ 4) := by
    simpa [kFib_one_eq_fib, kLucas_one_eq_lucas] using hcop
  have h := jacobiSym_neg_four_mul_kFib_two_mul_add_sq hd hk hn hcop'
  simpa [kFib_one_eq_fib, kLucas_one_eq_lucas] using h

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

private lemma even_kLucas_of_even {k : ℤ} (hk : Even k) (n : ℕ) : Even (kLucas k n) := by
  obtain ⟨r, rfl⟩ := hk
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp⟩
  | one => exact ⟨r, by simp⟩
  | more n ih0 ih1 =>
    obtain ⟨u, hu⟩ := ih0
    obtain ⟨v, hv⟩ := ih1
    rw [kLucas_add_two, hu, hv]
    exact ⟨(r + r) * v + u, by ring⟩

/-- Coprimality of `8 * a * kFib k n + d ^ 2 * kLucas k n` and `64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4`
automatically forces both `Odd d` and `Odd k` (since `2` divides both integers whenever either `d`
or `k` is even). -/
theorem odd_and_odd_of_isCoprime_kFib_kLucas {a d k : ℤ} {n : ℕ}
    (hcop : IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n)
      (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4)) :
    Odd d ∧ Odd k := by
  obtain ⟨u, v, huv⟩ := hcop
  constructor
  · rcases Int.even_or_odd d with ⟨r, rfl⟩ | hd
    · exfalso
      have h2 : (2 : ℤ) ∣ u * (8 * a * kFib k n + (r + r) ^ 2 * kLucas k n) +
          v * (64 * a ^ 2 + (k ^ 2 + 4) * (r + r) ^ 4) :=
        ⟨u * (4 * a * kFib k n + 2 * r ^ 2 * kLucas k n) +
          v * (32 * a ^ 2 + 8 * (k ^ 2 + 4) * r ^ 4), by ring⟩
      rw [huv] at h2
      omega
    · exact hd
  · rcases Int.even_or_odd k with hk | hk
    · exfalso
      obtain ⟨w, hw⟩ := even_kLucas_of_even hk n
      obtain ⟨r, rfl⟩ := hk
      have h2 : (2 : ℤ) ∣ u * (8 * a * kFib (r + r) n + d ^ 2 * kLucas (r + r) n) +
          v * (64 * a ^ 2 + ((r + r) ^ 2 + 4) * d ^ 4) :=
        ⟨u * (4 * a * kFib (r + r) n + d ^ 2 * w) +
          v * (32 * a ^ 2 + 2 * (r ^ 2 + 1) * d ^ 4), by rw [hw]; ring⟩
      rw [huv] at h2
      omega
    · exact hk

/-- **Joint intended-domain non-vacuity witness.** At `(k, a, d, n) = (3, 2, 7, 2)`, every standing
and local hypothesis of the source criterion holds simultaneously (`0 < a`, `0 < d`, `0 < k`,
`Odd d`, `Odd k`, `8 * a < d ^ 2`, `n % 6 = 2`, `IsCoprime a (kLucas k n)`, and `IsCoprime` on
both `±` branches), with `k > 1` and `a > 1`, and both `±` Jacobi criteria evaluate non-trivially.
-/
theorem intended_domain_jacobi_criterion_witness :
    let k : ℤ := 3
    let a : ℤ := 2
    let d : ℤ := 7
    let n : ℕ := 2
    0 < a ∧ 0 < d ∧ 0 < k ∧ Odd d ∧ Odd k ∧ 8 * a < d ^ 2 ∧
      (n % 6 = 2 ∨ n % 6 = 4) ∧
      IsCoprime a (kLucas k n) ∧
      IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4) ∧
      IsCoprime (-8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4) ∧
      jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
        -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat ∧
      jacobiSym (-4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat =
        -jacobiSym (-8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  dsimp only
  have hF2 : kFib (3 : ℤ) 2 = 3 := kFib_two 3
  have hL2 : kLucas (3 : ℤ) 2 = 11 := by rw [kLucas_two]; norm_num
  have hd : Odd (7 : ℤ) := ⟨3, by ring⟩
  have hk : Odd (3 : ℤ) := ⟨1, by ring⟩
  have hn : 2 % 6 = 2 ∨ 2 % 6 = 4 := Or.inl rfl
  have hcop_aL : IsCoprime (2 : ℤ) (kLucas 3 2) := by
    rw [hL2]
    exact ⟨6, -1, by norm_num⟩
  have hcop_pos : IsCoprime (8 * (2 : ℤ) * kFib 3 2 + 7 ^ 2 * kLucas 3 2)
      (64 * (2 : ℤ) ^ 2 + (3 ^ 2 + 4) * 7 ^ 4) := by
    rw [hF2, hL2]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have hcop_neg : IsCoprime (-8 * (2 : ℤ) * kFib 3 2 + 7 ^ 2 * kLucas 3 2)
      (64 * (2 : ℤ) ^ 2 + (3 ^ 2 + 4) * 7 ^ 4) := by
    rw [hF2, hL2]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  refine ⟨by norm_num, by norm_num, by norm_num, hd, hk, by norm_num, hn, hcop_aL, hcop_pos,
    hcop_neg, jacobiSym_four_mul_kFib_two_mul_add_sq hd hk hn hcop_pos,
    jacobiSym_neg_four_mul_kFib_two_mul_add_sq hd hk hn hcop_neg⟩

/-- **Sharpness of `Odd d`.** At `(k, a, d, n) = (1, 1, 2, 2)`, `Odd k` and `n % 6 = 2` hold while
`d = 2` is even, and the two Jacobi symbols in the criterion are unequal (`1 ≠ 0`). -/
theorem jacobi_criterion_counterexample_even_d :
    let k : ℤ := 1
    let a : ℤ := 1
    let d : ℤ := 2
    let n : ℕ := 2
    ¬ Odd d ∧ Odd k ∧ (n % 6 = 2 ∨ n % 6 = 4) ∧
      jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat ≠
        -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  dsimp only
  refine ⟨by decide, ⟨0, by ring⟩, Or.inl rfl, ?_⟩
  have hF2 : kFib (1 : ℤ) 2 = 1 := kFib_two 1
  have hL2 : kLucas (1 : ℤ) 2 = 3 := by rw [kLucas_two]; norm_num
  have hF4 : kFib (1 : ℤ) (2 * 2) = 3 := by rw [kFib_two_mul, hF2, hL2]; norm_num
  have hL4 : kLucas (1 : ℤ) (2 * 2) = 7 := by rw [kLucas_two_mul, hL2]; norm_num
  rw [hF2, hL2, hF4, hL4]
  have hL_eval : jacobiSym (4 * 1 * 3 + 2 ^ 2) (Int.toNat 7) = 1 := by
    change jacobiSym ((4 : ℤ) ^ 2) 7 = 1
    exact jacobiSym.sq_one' (by decide)
  have hR_eval : jacobiSym (8 * 1 * 1 + 2 ^ 2 * 3)
      (64 * (1 : ℤ) ^ 2 + (1 ^ 2 + 4) * 2 ^ 4).toNat = 0 := by
    change jacobiSym 20 144 = 0
    exact jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩
  rw [hL_eval, hR_eval]
  norm_num

/-- **Sharpness of `Odd k`.** At `(k, a, d, n) = (2, 1, 11, 2)`, `Odd d`, `8 * a < d ^ 2`, and
`n % 6 = 2` hold while `k = 2` is even, and the two Jacobi symbols in the criterion are unequal
(`1 ≠ 0`). -/
theorem jacobi_criterion_counterexample_even_k :
    let k : ℤ := 2
    let a : ℤ := 1
    let d : ℤ := 11
    let n : ℕ := 2
    Odd d ∧ ¬ Odd k ∧ 8 * a < d ^ 2 ∧ (n % 6 = 2 ∨ n % 6 = 4) ∧
      jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat ≠
        -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  dsimp only
  have hF2 : kFib (2 : ℤ) 2 = 2 := kFib_two 2
  have hL2 : kLucas (2 : ℤ) 2 = 6 := by rw [kLucas_two]; norm_num
  have hF4 : kFib (2 : ℤ) (2 * 2) = 12 := by rw [kFib_two_mul, hF2, hL2]; norm_num
  have hL4 : kLucas (2 : ℤ) (2 * 2) = 34 := by rw [kLucas_two_mul, hL2]; norm_num
  refine ⟨⟨5, by ring⟩, by decide, by norm_num, Or.inl rfl, ?_⟩
  rw [hF2, hL2, hF4, hL4]
  have hL_eval : jacobiSym (4 * 1 * 12 + 11 ^ 2) (Int.toNat 34) = 1 := by
    change jacobiSym ((13 : ℤ) ^ 2) 34 = 1
    exact jacobiSym.sq_one' (by decide)
  have hR_eval : jacobiSym (8 * 1 * 2 + 11 ^ 2 * 6)
      (64 * (1 : ℤ) ^ 2 + (2 ^ 2 + 4) * 11 ^ 4).toNat = 0 := by
    change jacobiSym 742 117192 = 0
    exact jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩
  rw [hL_eval, hR_eval]
  norm_num

/-- **Sharpness of `n % 6 = 2 ∨ n % 6 = 4`.** At `(k, a, d, n) = (1, 1, 3, 7)`, all other
hypotheses (`0 < a`, `0 < d`, `0 < k`, `Odd d`, `Odd k`, `8 * a < d ^ 2`,
`IsCoprime a (kLucas k n)`, `Odd (kLucas k (2 * n)).toNat`, and `IsCoprime` on the right-hand side)
hold, yet `n % 6 = 1` and the criterion fails (`-1 ≠ 1`). -/
theorem jacobi_criterion_counterexample_mod_six :
    let k : ℤ := 1
    let a : ℤ := 1
    let d : ℤ := 3
    let n : ℕ := 7
    0 < a ∧ 0 < d ∧ 0 < k ∧ Odd d ∧ Odd k ∧ 8 * a < d ^ 2 ∧
      ¬ (n % 6 = 2 ∨ n % 6 = 4) ∧
      IsCoprime a (kLucas k n) ∧
      Odd (kLucas k (2 * n)).toNat ∧
      IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4) ∧
      jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat ≠
        -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  dsimp only
  have hF7 : kFib (1 : ℤ) 7 = 13 := by rw [kFib_one_eq_fib]; rfl
  have hL7 : kLucas (1 : ℤ) 7 = 29 := by
    have h2 := kLucas_two (1 : ℤ)
    have h3 := kLucas_add_two (1 : ℤ) 1
    have h4 := kLucas_add_two (1 : ℤ) 2
    have h5 := kLucas_add_two (1 : ℤ) 3
    have h6 := kLucas_add_two (1 : ℤ) 4
    have h7 := kLucas_add_two (1 : ℤ) 5
    have h1 := kLucas_one (1 : ℤ)
    linarith
  have hF14 : kFib (1 : ℤ) (2 * 7) = 377 := by rw [kFib_two_mul, hF7, hL7]; norm_num
  have hL14 : kLucas (1 : ℤ) (2 * 7) = 843 := by rw [kLucas_two_mul, hL7]; norm_num
  rw [hF7, hL7, hF14, hL14]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨1, by ring⟩, ⟨0, by ring⟩, by norm_num,
    by omega, isCoprime_one_left, ⟨421, by decide⟩,
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide), ?_⟩
  have hLHS : jacobiSym (4 * 1 * 377 + 3 ^ 2) (Int.toNat 843) = -1 := by
    change jacobiSym 1517 (3 * 281) = -1
    rw [jacobiSym.mul_right' 1517 (by decide) (by decide)]
    have h1 : jacobiSym 1517 3 = -1 := by
      rw [jacobiSym.mod_left' (a₁ := 1517) (a₂ := -1) (b := 3) (by decide),
        jacobiSym.at_neg_one (b := 3) (by decide)]
      decide
    have h2 : jacobiSym 1517 281 = 1 := by
      rw [jacobiSym.mod_left' (a₁ := 1517) (a₂ := (4 : ℤ) ^ 2 * 7) (b := 281) (by decide),
        TauCeti.jacobiSym_sq_mul_of_isCoprime (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))]
      have hflip := TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one
        (a := 281) (b := 7) rfl ⟨3, rfl⟩
      change jacobiSym 281 7 = jacobiSym 7 281 at hflip
      rw [← hflip, jacobiSym.mod_left' (a₁ := 281) (a₂ := 1) (b := 7) (by decide),
        jacobiSym.one_left]
    rw [h1, h2]
    norm_num
  have hRHS : jacobiSym (8 * 1 * 13 + 3 ^ 2 * 29)
      (64 * (1 : ℤ) ^ 2 + (1 ^ 2 + 4) * 3 ^ 4).toNat = -1 := by
    change jacobiSym 365 469 = -1
    have hflip1 := TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one
      (a := 365) (b := 469) rfl ⟨234, rfl⟩
    change jacobiSym 365 469 = jacobiSym 469 365 at hflip1
    rw [hflip1,
      jacobiSym.mod_left' (a₁ := 469) (a₂ := (2 : ℤ) ^ 2 * (2 * 13)) (b := 365) (by decide),
      TauCeti.jacobiSym_sq_mul_of_isCoprime (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)),
      jacobiSym.mul_left]
    have h2 : jacobiSym 2 365 = -1 := by
      rw [jacobiSym.at_two (b := 365) (by decide)]
      decide
    have h13 : jacobiSym 13 365 = 1 := by
      have hflip2 := TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one
        (a := 13) (b := 365) rfl ⟨182, rfl⟩
      change jacobiSym 13 365 = jacobiSym 365 13 at hflip2
      rw [hflip2, jacobiSym.mod_left' (a₁ := 365) (a₂ := 1) (b := 13) (by decide),
        jacobiSym.one_left]
    rw [h2, h13]
    norm_num
  rw [hLHS, hRHS]
  norm_num

/-- **Sharpness of `IsCoprime` (properness of the right-hand Jacobi symbol).** At
`(k, a, d, n) = (1, 3, 9, 4)`, every other hypothesis of the source theorem (`0 < a`, `0 < d`,
`0 < k`, `Odd d`, `Odd k`, `8 * a < d ^ 2`, `n % 6 = 4`, and `IsCoprime a (kLucas k n)`) holds, yet
`gcd(8 * a * kFib k n + d ^ 2 * kLucas k n, 64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4) = 9` and the
criterion fails (`1 ≠ 0`). -/
theorem jacobi_criterion_counterexample_not_isCoprime :
    let k : ℤ := 1
    let a : ℤ := 3
    let d : ℤ := 9
    let n : ℕ := 4
    0 < a ∧ 0 < d ∧ 0 < k ∧ Odd d ∧ Odd k ∧ 8 * a < d ^ 2 ∧
      (n % 6 = 2 ∨ n % 6 = 4) ∧
      IsCoprime a (kLucas k n) ∧
      ¬ IsCoprime (8 * a * kFib k n + d ^ 2 * kLucas k n) (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4) ∧
      jacobiSym (4 * a * kFib k (2 * n) + d ^ 2) (kLucas k (2 * n)).toNat ≠
        -jacobiSym (8 * a * kFib k n + d ^ 2 * kLucas k n)
          (64 * a ^ 2 + (k ^ 2 + 4) * d ^ 4).toNat := by
  dsimp only
  have hF4 : kFib (1 : ℤ) 4 = 3 := by rw [kFib_one_eq_fib]; rfl
  have hL4 : kLucas (1 : ℤ) 4 = 7 := by
    have h2 : kLucas (1 : ℤ) 2 = 3 := by rw [kLucas_two]; norm_num
    rw [show (4 : ℕ) = 2 * 2 from rfl, kLucas_two_mul, h2]
    norm_num
  have hF8 : kFib (1 : ℤ) (2 * 4) = 21 := by rw [kFib_two_mul, hF4, hL4]; norm_num
  have hL8 : kLucas (1 : ℤ) (2 * 4) = 47 := by rw [kLucas_two_mul, hL4]; norm_num
  rw [hF4, hL4, hF8, hL8]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨4, by ring⟩, ⟨0, by ring⟩, by norm_num,
    Or.inr rfl, Int.isCoprime_iff_gcd_eq_one.mpr (by decide),
    fun h ↦ absurd (Int.isCoprime_iff_gcd_eq_one.mp h) (by decide), ?_⟩
  have hLHS : jacobiSym (4 * 3 * 21 + 9 ^ 2) (Int.toNat 47) = 1 := by
    change jacobiSym 333 47 = 1
    rw [jacobiSym.mod_left' (a₁ := 333) (a₂ := (2 : ℤ) ^ 2) (b := 47) (by decide)]
    exact jacobiSym.sq_one' (by decide)
  have hRHS : jacobiSym (8 * 3 * 3 + 9 ^ 2 * 7)
      (64 * (3 : ℤ) ^ 2 + (1 ^ 2 + 4) * 9 ^ 4).toNat = 0 := by
    change jacobiSym 639 33381 = 0
    exact jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩
  rw [hLHS, hRHS]
  norm_num

end LinearRecurrence

end Papers.arxiv_2203_11755

