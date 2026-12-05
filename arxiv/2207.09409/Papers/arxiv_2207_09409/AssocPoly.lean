module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2207_09409.Defs

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Associated Polynomials $P_n^g(X)$, Turán Polynomials $\Delta_n^g(X)$, and Kostant's Formula

Recursive polynomial family $P_n^g(X)$, guarded Turán discriminant $\Delta_n^g(X)$, Möbius-inverted
Euler exponents $f^g(n)$, formal exponential generating series, positivity and monotonicity on
$(0, \infty)$, and Kostant's ordered-composition formula for Bernhard Heim and Markus Neuhauser,
*Turán Inequalities for Infinite Product Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* `Papers.arxiv_2207_09409.assocPoly`, `Papers.arxiv_2207_09409.turanPoly`,
  `Papers.arxiv_2207_09409.exceptionSet`, `Papers.arxiv_2207_09409.eulerExp`,
  `Papers.arxiv_2207_09409.mul_eulerExp_eq_sum_divisors`,
  `Papers.arxiv_2207_09409.sum_divisors_mul_eulerExp_eq`.
* `Papers.arxiv_2207_09409.mk_eval_assocPoly`,
  `Papers.arxiv_2207_09409.eval_assocPoly_eq_sum_posCompositionsOfLength`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_eq_sum_posCompositionsOfLength`,
  `Papers.arxiv_2207_09409.eval_assocPoly_eq_sum_Icc_posCompositionsOfLength`.
* `Papers.arxiv_2207_09409.eval_assocPoly_nonneg`,
  `Papers.arxiv_2207_09409.eval_assocPoly_pos`,
  `Papers.arxiv_2207_09409.eval_assocPoly_mono`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Abstract (`lines 134-155`), Section 1 (`lines 215-243`), Section 3 (`lines 490-493`),
  and Section 4 Kostant formula (`lines 610-615`).

## Formalization Notes

None in this module (`turanPoly` and `eulerExp` are guarded at `n = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Polynomial
open scoped Nat BigOperators PowerSeries

/-! ### 1. Associated polynomials $P_n^g(X)$, Turán polynomials $\Delta_n^g(X)$, and `eulerExp` -/

/-- The polynomial family $P_n^g(X) \in K[X]$ attached to `g : ℕ → K`, defined recursively by
$P_0^g(X) = 1$ and $P_n^g(X) = \frac{X}{n} \sum_{k = 1}^n g(k)\, P_{n - k}^g(X)$ for $n \ge 1$. -/
def assocPoly {K : Type*} [Field K] (g : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | n + 1 =>
    C (1 / ((n : K) + 1)) * X *
      ∑ j ∈ (Finset.range (n + 1)).attach, C (g (n + 1 - j.1)) * assocPoly g j.1
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp j.2

@[simp]
theorem assocPoly_zero {K : Type*} [Field K] (g : ℕ → K) :
    assocPoly g 0 = 1 := by
  rw [assocPoly]

theorem assocPoly_succ {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    assocPoly g (n + 1) =
      C (1 / ((n : K) + 1)) * X *
        ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * assocPoly g (n + 1 - k) := by
  conv_lhs => rw [assocPoly]
  rw [Finset.sum_attach (Finset.range (n + 1)) fun j ↦ C (g (n + 1 - j)) * assocPoly g j]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ n + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨n + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n + 1 - (n + 1 - j) = j := by omega
    rw [hsub]

theorem assocPoly_of_one_le {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    assocPoly g n =
      C (1 / (n : K)) * X * ∑ k ∈ Finset.Icc 1 n, C (g k) * assocPoly g (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.cast_add, Nat.cast_one] using assocPoly_succ g m

theorem eval_assocPoly_zero {K : Type*} [Field K] (g : ℕ → K) (x : K) :
    (assocPoly g 0).eval x = 1 := by
  simp

theorem eval_assocPoly_succ {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) (x : K) :
    (assocPoly g (n + 1)).eval x =
      x / ((n : K) + 1) * ∑ k ∈ Finset.Icc 1 (n + 1), g k * (assocPoly g (n + 1 - k)).eval x := by
  rw [assocPoly_succ, eval_mul, eval_mul, eval_C, eval_X]
  have hsum : (∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * assocPoly g (n + 1 - k)).eval x =
      ∑ k ∈ Finset.Icc 1 (n + 1), g k * (assocPoly g (n + 1 - k)).eval x := by
    simpa only [Polynomial.coe_evalRingHom, eval_mul, eval_C] using
      map_sum (Polynomial.evalRingHom x) (fun k ↦ C (g k) * assocPoly g (n + 1 - k))
        (Finset.Icc 1 (n + 1))
  rw [hsum]
  ring

theorem eval_assocPoly_of_one_le {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    (assocPoly g n).eval x =
      x / (n : K) * ∑ k ∈ Finset.Icc 1 n, g k * (assocPoly g (n - k)).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.cast_add, Nat.cast_one] using eval_assocPoly_succ g m x

@[simp]
theorem eval_zero_assocPoly_succ {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    (assocPoly g (n + 1)).eval 0 = 0 := by
  rw [eval_assocPoly_succ]; simp

theorem eval_zero_assocPoly_of_one_le {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) : (assocPoly g n).eval 0 = 0 := by
  rw [eval_assocPoly_of_one_le g hn]; simp

@[simp]
theorem coeff_zero_assocPoly_succ {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    (assocPoly g (n + 1)).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_assocPoly_succ]

/-- Compatibility of `assocPoly` with field homomorphisms. -/
theorem map_assocPoly {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (g : ℕ → K) (n : ℕ) :
    (assocPoly g n).map φ = assocPoly (fun k ↦ φ (g k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [assocPoly_succ, assocPoly_succ]
      simp only [Polynomial.map_mul, map_C, map_div₀, map_one, map_add, map_natCast, map_X,
        Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ih (m + 1 - k) (by omega)]

/-- The guarded Turán polynomial $\Delta_n^g(X) = P_n^g(X)^2 - P_{n - 1}^g(X) P_{n + 1}^g(X)$
for $n \ge 1$ (`0` at $n = 0$ to guard against natural-number subtraction clamping). -/
def turanPoly {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) : K[X] :=
  if n = 0 then 0 else assocPoly g n ^ 2 - assocPoly g (n - 1) * assocPoly g (n + 1)

theorem turanPoly_def {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    turanPoly g n =
      if n = 0 then 0 else assocPoly g n ^ 2 - assocPoly g (n - 1) * assocPoly g (n + 1) := by rfl

@[simp]
theorem turanPoly_zero {K : Type*} [Field K] (g : ℕ → K) :
    turanPoly g 0 = 0 := by rfl

theorem turanPoly_of_one_le {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    turanPoly g n = assocPoly g n ^ 2 - assocPoly g (n - 1) * assocPoly g (n + 1) := by
  rw [turanPoly_def, ite_eq_right (by omega)]

@[simp]
theorem turanPoly_succ {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    turanPoly g (n + 1) = assocPoly g (n + 1) ^ 2 - assocPoly g n * assocPoly g (n + 2) :=
  turanPoly_of_one_le g (Nat.succ_pos n)

theorem eval_turanPoly_of_one_le {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    (turanPoly g n).eval x =
      (assocPoly g n).eval x ^ 2 - (assocPoly g (n - 1)).eval x * (assocPoly g (n + 1)).eval x := by
  rw [turanPoly_of_one_le g hn]
  simp

@[simp]
theorem eval_zero_turanPoly {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    (turanPoly g n).eval 0 = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [turanPoly_succ]
    simp

/-- Bridge between `(turanPoly g n).eval x₀` and `logConcaveDiscr`. -/
theorem eval_turanPoly_eq_logConcaveDiscr (g : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    (turanPoly g n).eval x₀ =
      logConcaveDiscr (fun m ↦ (assocPoly g m).eval x₀) n := by
  cases n with
  | zero => simp [logConcaveDiscr_zero]
  | succ m =>
    rw [turanPoly_succ, logConcaveDiscr_succ]
    simp

/-- At `1 ≤ n`, log-concavity of $m \mapsto P_m^g(x_0)$ at `n` is equivalent to
`0 ≤ (turanPoly g n).eval x₀`. -/
theorem isLogConcaveAt_eval_assocPoly_iff (g : ℕ → ℝ) (x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt (fun m ↦ (assocPoly g m).eval x₀) n ↔
      0 ≤ (turanPoly g n).eval x₀ := by
  rw [eval_turanPoly_eq_logConcaveDiscr, logConcaveDiscr_nonneg_iff hn]

/-- Strict log-convexity of $m \mapsto P_m^g(x_0)$ at `n` is equivalent to
`(turanPoly g n).eval x₀ < 0`. -/
theorem isStrictLogConvexAt_eval_assocPoly_iff (g : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    IsStrictLogConvexAt (fun m ↦ (assocPoly g m).eval x₀) n ↔
      (turanPoly g n).eval x₀ < 0 := by
  rw [eval_turanPoly_eq_logConcaveDiscr, logConcaveDiscr_neg_iff]

/-- The exception set $E^g = \{n \in \mathbb{N}_{\ge 1} \mid \Delta_n^g(1) < 0\}$ of positive
indices at which $\{P_n^g(1)\}$ is strictly log-convex. -/
def exceptionSet (g : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (turanPoly g n).eval 1 < 0}

theorem exceptionSet_def (g : ℕ → ℝ) :
    exceptionSet g = {n : ℕ | 1 ≤ n ∧ (turanPoly g n).eval 1 < 0} := by rfl

@[simp]
theorem mem_exceptionSet_iff {g : ℕ → ℝ} {n : ℕ} :
    n ∈ exceptionSet g ↔ 1 ≤ n ∧ (turanPoly g n).eval 1 < 0 := by rfl

/-- The Möbius-inverted Euler exponent $f^g(n) = \frac{1}{n} \sum_{\ell \mid n} \mu(\ell) g(n/\ell)$
for $n \ge 1$ (`0` at $n = 0$). -/
def eulerExp {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) : K :=
  if n = 0 then 0
  else (1 / (n : K)) * ∑ ℓ ∈ n.divisors, (ArithmeticFunction.moebius ℓ : K) * g (n / ℓ)

theorem eulerExp_def {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    eulerExp g n =
      if n = 0 then 0
      else (1 / (n : K)) * ∑ ℓ ∈ n.divisors, (ArithmeticFunction.moebius ℓ : K) * g (n / ℓ) := by
  rfl

@[simp]
theorem eulerExp_zero {K : Type*} [Field K] (g : ℕ → K) :
    eulerExp g 0 = 0 := by rfl

/-- Defining relation $n\, f^g(n) = \sum_{\ell \mid n} \mu(\ell)\, g(n/\ell)$ for `1 ≤ n`. -/
theorem mul_eulerExp_eq_sum_divisors {K : Type*} [Field K] [CharZero K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    (n : K) * eulerExp g n =
      ∑ ℓ ∈ n.divisors, (ArithmeticFunction.moebius ℓ : K) * g (n / ℓ) := by
  rw [eulerExp_def, ite_eq_right (by omega)]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Möbius inversion recovers $g(n) = \sum_{k \mid n} k\, f^g(k)$ for every $n \ge 1$. -/
theorem sum_divisors_mul_eulerExp_eq {K : Type*} [Field K] [CharZero K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ n.divisors, (k : K) * eulerExp g k = g n := by
  have hiff := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := K) (f := fun k ↦ (k : K) * eulerExp g k) (g := g)
  refine hiff.mpr (fun m hm ↦ ?_) n hn
  rw [mul_eulerExp_eq_sum_divisors g hm, ← Nat.sum_divisorsAntidiagonal fun a b ↦
    (ArithmeticFunction.moebius a : K) * g b]

/-! ### 2. Formal exponential generating series and Kostant's composition formula -/

private def formalLogSeries {K : Type*} [Field K] (g : ℕ → K) (x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else x * g n / (n : K)

private lemma coeff_formalLogSeries {K : Type*} [Field K] (g : ℕ → K) (x : K)
    (n : ℕ) :
    PowerSeries.coeff n (formalLogSeries g x) = if n = 0 then 0 else x * g n / (n : K) := by
  simp [formalLogSeries]

private lemma constantCoeff_formalLogSeries {K : Type*} [Field K] (g : ℕ → K)
    (x : K) : PowerSeries.constantCoeff (formalLogSeries g x) = 0 := by
  simp [formalLogSeries]

private lemma derivative_formalLogSeries {K : Type*} [Field K] [CharZero K] (g : ℕ → K) (x : K) :
    PowerSeries.derivative (formalLogSeries g x) = PowerSeries.mk fun m ↦ x * g (m + 1) := by
  ext m
  rw [PowerSeries.coeff_derivative, coeff_formalLogSeries, PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hm : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast
  field_simp

/-- Formal generating-series identity
$\sum_{n = 0}^\infty P_n^g(x)\, X^n = \exp\bigl(x \sum_{n = 1}^\infty g(n) \frac{X^n}{n}\bigr)$
in $K\llbracket X \rrbracket$. -/
theorem mk_eval_assocPoly {K : Type*} [Field K] [CharZero K] (g : ℕ → K) (x : K) :
    PowerSeries.mk (fun n ↦ (assocPoly g n).eval x) =
      (PowerSeries.exp K).subst
        (x • PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : K)) := by
  have harg : (x • PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : K)) =
      formalLogSeries g x := by
    ext n
    simp only [formalLogSeries, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
    split_ifs <;> ring
  rw [harg]
  set F : K⟦X⟧ := PowerSeries.mk fun n ↦ (assocPoly g n).eval x
  set G : K⟦X⟧ := (PowerSeries.exp K).subst (formalLogSeries g x)
  set P : K⟦X⟧ := PowerSeries.mk fun m ↦ x * g (m + 1)
  have hnil : PowerSeries.HasSubst (formalLogSeries g x) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_formalLogSeries g x)
  have hdF : PowerSeries.derivative F = P * F := by
    ext m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, eval_assocPoly_succ,
      PowerSeries.coeff_mul]
    have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    calc (x / ((m : K) + 1) *
            ∑ k ∈ Finset.Icc 1 (m + 1), g k * (assocPoly g (m + 1 - k)).eval x) * ((m : K) + 1)
        = ∑ k ∈ Finset.Icc 1 (m + 1), (x * g k) * (assocPoly g (m + 1 - k)).eval x := by
          have hcancel : (x / ((m : K) + 1) *
              ∑ k ∈ Finset.Icc 1 (m + 1), g k * (assocPoly g (m + 1 - k)).eval x) *
                ((m : K) + 1) =
              x * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (assocPoly g (m + 1 - k)).eval x := by
            field_simp
          rw [hcancel, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 F := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
            PowerSeries.coeff i P * PowerSeries.coeff j F]
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro i hi
            rw [Finset.mem_range] at hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            simp only [P, F, PowerSeries.coeff_mk]
            have hk1 : k - 1 + 1 = k := by omega
            have hk2 : m - (k - 1) = m + 1 - k := by omega
            rw [hk1, hk2]
  have hdG : PowerSeries.derivative G = P * G := by
    change PowerSeries.derivative ((PowerSeries.exp K).subst (formalLogSeries g x)) = P * G
    rw [PowerSeries.derivative_subst hnil, PowerSeries.derivative_exp, derivative_formalLogSeries,
      mul_comm]
  have h0F : PowerSeries.coeff 0 F = 1 := by simp [F]
  have h0G : PowerSeries.coeff 0 G = 1 := by
    change PowerSeries.coeff 0 ((PowerSeries.exp K).subst (formalLogSeries g x)) = 1
    rw [Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength (PowerSeries.exp K)
      (constantCoeff_formalLogSeries g x) 0]
    simp [Combinatorics.posCompositionsOfLength_zero_right]
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [h0F, h0G]
    | succ m =>
      have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hmul_eq : PowerSeries.coeff m (P * F) = PowerSeries.coeff m (P * G) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        have hp2 : p.2 < m + 1 := by omega
        rw [ih p.2 hp2]
      have hd_eq : PowerSeries.coeff m (PowerSeries.derivative F) =
          PowerSeries.coeff m (PowerSeries.derivative G) := by
        rw [hdF, hdG, hmul_eq]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hd_eq
      exact mul_right_cancel₀ hm1 hd_eq

private lemma prod_map_mul_const {K : Type*} [CommSemiring K] (c : K) (f : ℕ → K) (M : List ℕ) :
    (M.map fun m ↦ c * f m).prod = c ^ M.length * (M.map f).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
    ring

/-- Kostant's ordered-composition formula for $P_n^g(x)$. -/
theorem eval_assocPoly_eq_sum_posCompositionsOfLength {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) (n : ℕ) (x : K) :
    (assocPoly g n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : K)) *
          (∑ M ∈ Combinatorics.posCompositionsOfLength k n,
            (M.map fun m ↦ g m / (m : K)).prod) * x ^ k := by
  have hmk := congr_arg (PowerSeries.coeff n) (mk_eval_assocPoly g x)
  rw [PowerSeries.coeff_mk] at hmk
  have harg : (x • PowerSeries.mk fun m ↦ if m = 0 then 0 else g m / (m : K)) =
      formalLogSeries g x := by
    ext m
    simp only [formalLogSeries, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
    split_ifs <;> ring
  rw [harg, Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength (PowerSeries.exp K)
    (constantCoeff_formalLogSeries g x) n] at hmk
  rw [hmk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp]
  have hcast : (algebraMap ℚ K) (1 / (k.factorial : ℚ)) = 1 / (k.factorial : K) := by
    simp
  rw [hcast]
  have hsum : (∑ M ∈ Combinatorics.posCompositionsOfLength k n,
      (M.map fun m ↦ PowerSeries.coeff m (formalLogSeries g x)).prod) =
      (∑ M ∈ Combinatorics.posCompositionsOfLength k n,
        (M.map fun m ↦ g m / (m : K)).prod) * x ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [Combinatorics.mem_posCompositionsOfLength_iff] at hM
    have hmap : M.map (fun m ↦ PowerSeries.coeff m (formalLogSeries g x)) =
        M.map (fun m ↦ x * (g m / (m : K))) := by
      refine List.map_congr_left fun m hm ↦ ?_
      have hm1 : 1 ≤ m := hM.2.1 m hm
      rw [coeff_formalLogSeries, ite_eq_right (by omega), mul_div_assoc]
    rw [hmap, prod_map_mul_const, hM.1]
    ring
  rw [hsum, mul_assoc]

/-- Kostant's ordered-composition formula for the degree-`k` coefficient of $P_n^g(X)$. -/
theorem coeff_assocPoly_eq_sum_posCompositionsOfLength {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) (n k : ℕ) :
    (assocPoly g n).coeff k =
      (1 / (k.factorial : K)) *
        ∑ M ∈ Combinatorics.posCompositionsOfLength k n,
          (M.map fun m ↦ g m / (m : K)).prod := by
  let c : ℕ → K := fun j ↦
    (1 / (j.factorial : K)) *
      ∑ M ∈ Combinatorics.posCompositionsOfLength j n,
        (M.map fun m ↦ g m / (m : K)).prod
  let Q : K[X] := ∑ j ∈ Finset.range (n + 1), C (c j) * X ^ j
  have h_eq : assocPoly g n = Q := by
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    apply Polynomial.funext
    intro x
    rw [eval_assocPoly_eq_sum_posCompositionsOfLength]
    have hQ_eval : Q.eval x = ∑ j ∈ Finset.range (n + 1), c j * x ^ j := by
      have h1 : Q.eval x = ∑ j ∈ Finset.range (n + 1), (C (c j) * X ^ j).eval x := by
        simpa only [Q, Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom x) (fun j ↦ C (c j) * X ^ j) (Finset.range (n + 1))
      exact h1.trans (Finset.sum_congr rfl fun j _ ↦ by simp)
    rw [hQ_eval]
  have hQ_coeff : Q.coeff k = ∑ j ∈ Finset.range (n + 1), (C (c j) * X ^ j).coeff k := by
    simpa only [Q, Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff K k) (fun j ↦ C (c j) * X ^ j) (Finset.range (n + 1))
  rw [h_eq, hQ_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [c]
    · intro j _ hjk
      exact ite_eq_right (Ne.symm hjk)
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk_not
  · have hlt : n < k := by omega
    rw [Combinatorics.posCompositionsOfLength_eq_empty_of_lt hlt, Finset.sum_empty, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by
      rw [Finset.mem_range] at hj
      omega
    exact ite_eq_right hjk

/-- Kostant's ordered-composition formula over `1 ≤ k ≤ n` when `1 ≤ n`. -/
theorem eval_assocPoly_eq_sum_Icc_posCompositionsOfLength {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (assocPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (k.factorial : K)) *
          (∑ M ∈ Combinatorics.posCompositionsOfLength k n,
            (M.map fun m ↦ g m / (m : K)).prod) * x ^ k := by
  rw [eval_assocPoly_eq_sum_posCompositionsOfLength]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : Combinatorics.posCompositionsOfLength 0 n = ∅ := by
    rw [Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right (by omega)]
  simp [h0]

/-! ### 3. Nonnegativity, strict positivity, and coefficientwise monotonicity over $\mathbb{R}$ -/

/-- Nonnegativity of $P_n^g(x)$ for $x \ge 0$ when $g(m) \ge 0$ on $1 \le m \le n$. -/
theorem eval_assocPoly_nonneg {g : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hg : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ g m) (hx : 0 ≤ x) :
    0 ≤ (assocPoly g n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eval_assocPoly_succ]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      exact mul_nonneg (hg k hk.1 hk.2)
        (ih (m + 1 - k) (by omega) fun j hj1 hj2 ↦ hg j hj1 (by omega))

/-- Strict positivity of $P_n^g(x)$ for $x > 0$ when $g(1) = 1$ and $g(m) \ge 0$ on
$1 \le m \le n$. -/
theorem eval_assocPoly_pos {g : ℕ → ℝ} {n : ℕ} {x : ℝ} (hg1 : IsNormalizedArithFun g)
    (hg : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ g m) (hx : 0 < x) :
    0 < (assocPoly g n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eval_assocPoly_succ]
      refine mul_pos (by positivity) ?_
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have h1 : 0 < g 1 * (assocPoly g (m + 1 - 1)).eval x := by
        rw [isNormalizedArithFun_iff.mp hg1, one_mul, Nat.add_sub_cancel]
        exact ih m (Nat.lt_succ_self m) fun j hj1 hj2 ↦ hg j hj1 (by omega)
      refine lt_of_lt_of_le h1
        (Finset.single_le_sum (f := fun k ↦ g k * (assocPoly g (m + 1 - k)).eval x)
          (fun k hk ↦ ?_) hmem)
      rw [Finset.mem_Icc] at hk
      exact mul_nonneg (hg k hk.1 hk.2)
        (eval_assocPoly_nonneg (fun j hj1 hj2 ↦ hg j hj1 (by omega)) hx.le)

/-- Monotonicity of $P_n^g(x)$ with respect to $g$ for $x \ge 0$. -/
theorem eval_assocPoly_mono {g₁ g₂ : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hg : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ g₁ m ∧ g₁ m ≤ g₂ m) (hx : 0 ≤ x) :
    (assocPoly g₁ n).eval x ≤ (assocPoly g₂ n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eval_assocPoly_succ, eval_assocPoly_succ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
      rw [Finset.mem_Icc] at hk
      have hk_bound := hg k hk.1 hk.2
      have hnonneg1 : 0 ≤ (assocPoly g₁ (m + 1 - k)).eval x :=
        eval_assocPoly_nonneg (fun j hj1 hj2 ↦ (hg j hj1 (by omega)).1) hx
      have hnonneg2 : 0 ≤ g₂ k := hk_bound.1.trans hk_bound.2
      exact mul_le_mul hk_bound.2
        (ih (m + 1 - k) (by omega) fun j hj1 hj2 ↦ hg j hj1 (by omega)) hnonneg1 hnonneg2

end Papers.arxiv_2207_09409
