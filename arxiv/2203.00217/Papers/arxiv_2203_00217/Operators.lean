module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some results on
   degenerate Fubini and degenerate Bell polynomials", arXiv:2203.00217 (v1),
   https://arxiv.org/abs/2203.00217. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differential Operators, Dobinski Series, and Falling-Factorial Sums

This module formalizes under standard Lean axioms the consecutive-integer degenerate
falling-factorial sums, Dobinski-type infinite series for degenerate Bell polynomials, the
degenerate Euler differential operator $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{n,\lambda}$,
and the Pochhammer-type differential operator
$D_r = \frac{1}{r!} \left(\frac{\mathrm{d}}{\mathrm{d}x}\right)^r x^r$ studied by Kim and Kim in
`arXiv:2203.00217v1`.

## Main declarations

- `Papers.arxiv_2203_00217.fallingFactorialSum`,
  `Papers.arxiv_2203_00217.fallingFactorialSum_eq_sum_stirlingSecond`:
  consecutive-integer sum $S_{n,\lambda}(p) = \sum_{k=1}^n (k)_{p,\lambda}$ and its hockey-stick
  expansion in terms of degenerate Stirling numbers of the second kind.
- `Papers.arxiv_2203_00217.hasSum_dobinski_degenerateBellPoly`,
  `Papers.arxiv_2203_00217.degenerateBellPoly_eq_exp_neg_mul_tsum`,
  `Papers.arxiv_2203_00217.hasSum_dobinski_degenerateBellPoly_pos`:
  Dobinski's formula $\sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k = e^x \phi_{n,\lambda}(x)$
  and its positive-index specialization for $p \ge 1$.
- `Papers.arxiv_2203_00217.eulerDerivOp`, `Papers.arxiv_2203_00217.degEulerDerivOp`,
  `Papers.arxiv_2203_00217.degEulerDerivOpRight`,
  `Papers.arxiv_2203_00217.degEulerDerivOpRight_eq_degEulerDerivOp`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_pow`:
  degenerate Euler differential operator
  $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{n,\lambda}$, commutation of shifted Euler factors
  verifying factor-order independence on smooth functions, and eigenfunction action on monomials
  $x^m$.
- `Papers.arxiv_2203_00217.degEulerDerivOp_exp`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_exp_eq_tsum`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_exp_eq_tsum_and_bell`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_inv_one_sub_pow`:
  action of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda}$ on $e^x$ and on
  $(1 - x)^{-(r + 1)}$.
- `Papers.arxiv_2203_00217.pochhammerDerivOp`, `Papers.arxiv_2203_00217.pochhammerDerivPoly`,
  `Papers.arxiv_2203_00217.pochhammerDerivPoly_degenerateFubini`,
  `Papers.arxiv_2203_00217.pochhammerDerivOp_degenerateFubiniPoly`,
  `Papers.arxiv_2203_00217.pochhammerDerivOp_degenerateFubiniPoly_eq_order`:
  analytic and polynomial operator $D_r = \frac{1}{r!} \left(\frac{\mathrm{d}}{\mathrm{d}x}\right)^r
  x^r$ and its action sending $F_{n,\lambda}(x)$ to $F_{n,\lambda}^{(r + 1)}(x)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.00217v1`):

- Section 1, line 79 & Section 2, Eq. (21): `fallingFactorialSum`, `fallingFactorialSum_def`,
  `fallingFactorialSum_zero`, `fallingFactorialSum_succ`, `fallingFactorialSum_one`,
  `fallingFactorialSum_zero_deg`, `map_fallingFactorialSum`,
  `fallingFactorialSum_eq_sum_stirlingSecond`.
- Section 1, Eq. (13) (line 147) & Section 2, line 209: `hasSum_dobinski_degenerateBellPoly`,
  `degenerateBellPoly_eq_exp_neg_mul_tsum`, `hasSum_dobinski_degenerateBellPoly_pos`.
- Section 2, Eqs. (30)--(31), Theorem 5 (lines 247--261), Eq. (36), and Eq. (43):
  `eulerDerivOp`, `degEulerDerivOp`, `degEulerDerivOpRight`,
  `degEulerDerivOpRight_eq_degEulerDerivOp_of_contDiffOn`,
  `degEulerDerivOpRight_eq_degEulerDerivOp`, `degEulerDerivOp_congr_nhds`, `degEulerDerivOp_pow`,
  `degEulerDerivOp_exp`, `degEulerDerivOp_exp_eq_tsum`, `degEulerDerivOp_exp_eq_tsum_and_bell`,
  `degEulerDerivOp_inv_one_sub_pow`.
- Section 2, Eqs. (40)--(41) and Theorem 10 (lines 344--360): `pochhammerDerivOp`,
  `pochhammerDerivPoly`, `pochhammerDerivPoly_degenerateFubini`,
  `pochhammerDerivOp_degenerateFubiniPoly`, `pochhammerDerivOp_degenerateFubiniPoly_eq_order`.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology ContDiff

namespace Papers.arxiv_2203_00217

/-! ### 1. Consecutive-integer falling-factorial sums -/

section FallingFactorialSum

variable {A : Type*} [CommRing A]

/-- Consecutive-integer degenerate falling-factorial sum
$S_{n,\lambda}(p) = \sum_{k=1}^n (k)_{p,\lambda}$ in a commutative ring $A$. -/
def fallingFactorialSum (lam : A) (p n : ℕ) : A :=
  ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam (k : A) p

/-- Unfolding identity for `fallingFactorialSum`. -/
theorem fallingFactorialSum_def (lam : A) (p n : ℕ) :
    fallingFactorialSum lam p n =
      ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam (k : A) p :=
  rfl

/-- Empty-sum evaluation $S_{0,\lambda}(p) = 0$. -/
@[simp, grind =]
theorem fallingFactorialSum_zero (lam : A) (p : ℕ) :
    fallingFactorialSum lam p 0 = 0 := by
  simp [fallingFactorialSum_def]

/-- Step recurrence $S_{n + 1,\lambda}(p) = S_{n,\lambda}(p) + (n + 1)_{p,\lambda}$. -/
theorem fallingFactorialSum_succ (lam : A) (p n : ℕ) :
    fallingFactorialSum lam p (n + 1) =
      fallingFactorialSum lam p n + degenerateDescFactorial lam ((n + 1 : ℕ) : A) p := by
  rw [fallingFactorialSum_def, fallingFactorialSum_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Single-term evaluation $S_{1,\lambda}(p) = (1)_{p,\lambda}$. -/
@[simp, grind =]
theorem fallingFactorialSum_one (lam : A) (p : ℕ) :
    fallingFactorialSum lam p 1 = degenerateDescFactorial lam 1 p := by
  simp [fallingFactorialSum_def]

/-- Degree-zero evaluation $S_{n,\lambda}(0) = n$. -/
@[simp, grind =]
theorem fallingFactorialSum_zero_deg (lam : A) (n : ℕ) :
    fallingFactorialSum lam 0 n = (n : A) := by
  simp [fallingFactorialSum_def]

/-- Ring homomorphisms preserve `fallingFactorialSum`. -/
theorem map_fallingFactorialSum {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (p n : ℕ) :
    f (fallingFactorialSum lam p n) = fallingFactorialSum (f lam) p n := by
  simp [fallingFactorialSum_def, RingHom.map_degenerateDescFactorial]

private lemma sum_Icc_choose_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k.choose m = (n + 1).choose (m + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction n with
  | zero =>
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < 1 + j + 1)]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih,
      show 1 + j + 1 = (1 + j) + 1 from rfl, add_comm ((n + 1).choose _),
      ← Nat.choose_succ_succ (n + 1) (1 + j)]

/-- Hockey-stick expansion of $S_{n,\lambda}(p)$ in terms of degenerate Stirling numbers of the
second kind for $p \ge 1$:
$S_{n,\lambda}(p) = \sum_{m=1}^p m!\, S_{2,\lambda}(p, m) \binom{n + 1}{m + 1}$. -/
theorem fallingFactorialSum_eq_sum_stirlingSecond (lam : A) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fallingFactorialSum lam p n =
      ∑ m ∈ Finset.Icc 1 p,
        (m.factorial : A) * degenerateStirlingSecond lam p m * ((n + 1).choose (m + 1) : A) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [fallingFactorialSum_def]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      degenerateDescFactorial lam (k : A) (q + 1) =
        ∑ m ∈ Finset.Icc 1 (q + 1),
          (m.factorial : A) * degenerateStirlingSecond lam (q + 1) m * (k.choose m : A) := by
    intro k _
    rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond]
    symm
    refine (Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun m _ ↦ ?_)
    · rw [Finset.mem_Icc] at hm
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hm0 : m = 0 := by omega
      subst hm0
      simp
    · rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_Icc_choose_eq (Finset.mem_Icc.mp hm).1 n]

end FallingFactorialSum

/-! ### 2. Dobinski's formula for degenerate Bell polynomials -/

section Dobinski

private lemma hasSum_descPochhammer_div_factorial_mul_pow (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * x ^ j) := by
  have hexp : HasSum (fun m : ℕ ↦ x ^ j * (x ^ m / (m.factorial : ℝ))) (x ^ j * Real.exp x) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h0
    exact h0.mul_left (x ^ j)
  have hshift :
      HasSum
        (fun m : ℕ ↦
          (descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) / ((m + j).factorial : ℝ) * x ^ (m + j))
        (Real.exp x * x ^ j -
          ∑ k ∈ Finset.range j,
            (descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k) := by
    have hlow :
        ∑ k ∈ Finset.range j,
          (descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
      simp
    rw [hlow, sub_zero, mul_comm (Real.exp x) (x ^ j)]
    refine hexp.congr_fun fun m ↦ ?_
    have hfac : ((m + j).descFactorial j : ℝ) * (m.factorial : ℝ) = ((m + j).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
      rw [Nat.add_sub_cancel] at hch
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast by linarith
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmj0 : ((m + j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
    rw [descPochhammer_eval_eq_descFactorial, ← hfac, pow_add]
    field_simp [hm0, hmj0]
  exact (hasSum_nat_add_iff' j).mp hshift

/-- Dobinski's convergent infinite series for degenerate Bell polynomials:
$\sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k = e^x \phi_{n,\lambda}(x)$ for all
$\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem hasSum_dobinski_degenerateBellPoly (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * degenerateBellPoly lam x n) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (n + 1),
            degenerateStirlingSecond lam n j *
              ((descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k))
        (∑ j ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam n j * (Real.exp x * x ^ j)) :=
    hasSum_sum fun j _ ↦
      (hasSum_descPochhammer_div_factorial_mul_pow x j).mul_left (degenerateStirlingSecond lam n j)
  have htarget :
      (∑ j ∈ Finset.range (n + 1), degenerateStirlingSecond lam n j * (Real.exp x * x ^ j)) =
        Real.exp x * degenerateBellPoly lam x n := by
    rw [degenerateBellPoly_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dobinski `tsum` representation
$\phi_{n,\lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k$ for all
$\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem degenerateBellPoly_eq_exp_neg_mul_tsum (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n =
      Real.exp (-x) *
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k := by
  rw [(hasSum_dobinski_degenerateBellPoly lam x n).tsum_eq, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- Positive-index Dobinski series for $p \ge 1$:
$\sum_{n=0}^\infty \frac{(n + 1)_{p,\lambda}}{(n + 1)!} x^{n + 1} = e^x \phi_{p,\lambda}(x)$. -/
theorem hasSum_dobinski_degenerateBellPoly_pos (lam x : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    HasSum
      (fun n : ℕ ↦
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p / ((n + 1).factorial : ℝ) * x ^ (n + 1))
      (Real.exp x * degenerateBellPoly lam x p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_dobinski_degenerateBellPoly lam x (q + 1))
  simpa [Finset.sum_range_one] using h0

end Dobinski

/-! ### 3. Degenerate Euler differential operator -/

section DegEulerDerivOp

/-- The classical Euler differential operator $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right) f(x)
= x f'(x)$ on functions $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def eulerDerivOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x

/-- Unfolding identity for `eulerDerivOp`. -/
theorem eulerDerivOp_def (f : ℝ → ℝ) (x : ℝ) : eulerDerivOp f x = x * deriv f x :=
  rfl

/-- Pointwise evaluation of `eulerDerivOp`. -/
@[simp, grind =]
theorem eulerDerivOp_apply (f : ℝ → ℝ) (x : ℝ) : eulerDerivOp f x = x * deriv f x :=
  rfl

/-- The degenerate Euler differential operator
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{n,\lambda}$ defined by applying the shifted Euler
factors $x \frac{\mathrm{d}}{\mathrm{d}x} - k\lambda$ for $k = 0, \dots, n - 1$. -/
noncomputable def degEulerDerivOp (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f =>
      fun x ↦ x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x

/-- Pattern-matching characterization of `degEulerDerivOp`. -/
theorem degEulerDerivOp_def (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    degEulerDerivOp lam n f =
      match n with
      | 0 => f
      | n + 1 =>
          fun x ↦
            x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x := by
  cases n <;> rfl

/-- Order-zero evaluation $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{0,\lambda} f = f$. -/
@[simp, grind =]
theorem degEulerDerivOp_zero (lam : ℝ) (f : ℝ → ℝ) :
    degEulerDerivOp lam 0 f = f :=
  rfl

/-- Step recurrence for `degEulerDerivOp`. -/
theorem degEulerDerivOp_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    degEulerDerivOp lam (n + 1) f =
      fun x ↦ x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x :=
  rfl

/-- Pointwise step recurrence for `degEulerDerivOp`. -/
theorem degEulerDerivOp_succ_apply (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    degEulerDerivOp lam (n + 1) f x =
      x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x :=
  rfl

/-- Order-one evaluation
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{1,\lambda} f = x f'$. -/
@[simp, grind =]
theorem degEulerDerivOp_one (lam : ℝ) (f : ℝ → ℝ) :
    degEulerDerivOp lam 1 f = eulerDerivOp f := by
  ext x
  simp [degEulerDerivOp_succ_apply]

/-- Reverse-order composition
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)
\left(x \frac{\mathrm{d}}{\mathrm{d}x} - \lambda\right) \cdots
\left(x \frac{\mathrm{d}}{\mathrm{d}x} - (n - 1)\lambda\right) f$, applying
$x \frac{\mathrm{d}}{\mathrm{d}x} - (n - 1)\lambda$ innermost first. -/
noncomputable def degEulerDerivOpRight (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => degEulerDerivOpRight lam n (fun x ↦ x * deriv f x - (n : ℝ) * lam * f x)

/-- Pattern-matching characterization of `degEulerDerivOpRight`. -/
theorem degEulerDerivOpRight_def (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    degEulerDerivOpRight lam n f =
      match n with
      | 0 => f
      | n + 1 => degEulerDerivOpRight lam n (fun x ↦ x * deriv f x - (n : ℝ) * lam * f x) := by
  cases n <;> rfl

/-- Order-zero evaluation of `degEulerDerivOpRight`. -/
@[simp, grind =]
theorem degEulerDerivOpRight_zero (lam : ℝ) (f : ℝ → ℝ) :
    degEulerDerivOpRight lam 0 f = f :=
  rfl

/-- Step recurrence for `degEulerDerivOpRight`. -/
theorem degEulerDerivOpRight_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    degEulerDerivOpRight lam (n + 1) f =
      degEulerDerivOpRight lam n (fun x ↦ x * deriv f x - (n : ℝ) * lam * f x) :=
  rfl

private noncomputable def shiftEulerOp (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x - a * f x

private lemma degEulerDerivOp_eventuallyEq_nhds {lam : ℝ} (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    degEulerDerivOp lam n f =ᶠ[𝓝 x] degEulerDerivOp lam n g := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    have hnhds : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g := eventually_nhds_iff.mpr
      (let ⟨t, ht1, ht2, htx⟩ := eventually_nhds_iff.mp h
      ⟨t, fun y hy ↦ eventually_nhds_iff.mpr ⟨t, ht1, ht2, hy⟩, ht2, htx⟩)
    refine hnhds.mono fun y hy ↦ ?_
    have hiy := ih hy
    rw [degEulerDerivOp_succ_apply, degEulerDerivOp_succ_apply, hiy.deriv_eq, hiy.eq_of_nhds]

/-- Local germ congruence: `degEulerDerivOp lam n f x` depends only on the germ of `f` at `x`. -/
theorem degEulerDerivOp_congr_nhds {lam : ℝ} (n : ℕ) {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    degEulerDerivOp lam n f x = degEulerDerivOp lam n g x :=
  (degEulerDerivOp_eventuallyEq_nhds n h).eq_of_nhds

private lemma contDiffOn_shiftEulerOp {m : ℕ∞ω} {s : Set ℝ} (hs : IsOpen s) (a : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f s) :
    ContDiffOn ℝ m (shiftEulerOp a f) s :=
  (contDiffOn_id.mul (hf.deriv_of_isOpen hs le_rfl)).sub (contDiffOn_const.mul (hf.of_le (by simp)))

private lemma shiftEulerOp_comm_of_contDiffOn_two {s : Set ℝ} (hs : IsOpen s) (a b : ℝ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 : ℕ) f s) {x : ℝ} (hx : x ∈ s) :
    shiftEulerOp a (shiftEulerOp b f) x = shiftEulerOp b (shiftEulerOp a f) x := by
  have hc2 : ((1 : ℕ) : ℕ∞ω) + 1 = ((2 : ℕ) : ℕ∞ω) := by norm_cast
  have hf2 : ContDiffOn ℝ (((1 : ℕ) : ℕ∞ω) + 1) f s := hc2.symm ▸ hf
  have hf1 := (contDiffOn_succ_iff_deriv_of_isOpen hs).mp hf2
  have hc1 : ((0 : ℕ) : ℕ∞ω) + 1 = ((1 : ℕ) : ℕ∞ω) := by norm_cast
  have hdf_cd : ContDiffOn ℝ (((0 : ℕ) : ℕ∞ω) + 1) (deriv f) s := hc1.symm ▸ hf1.2.2
  have hdf1 := (contDiffOn_succ_iff_deriv_of_isOpen hs).mp hdf_cd
  have hdf_at : DifferentiableAt ℝ f x := (hf1.1 x hx).differentiableAt (hs.mem_nhds hx)
  have hddf_at : DifferentiableAt ℝ (deriv f) x := (hdf1.1 x hx).differentiableAt (hs.mem_nhds hx)
  have hd_shift : ∀ c : ℝ,
      deriv (shiftEulerOp c f) x = (1 * deriv f x + x * deriv (deriv f) x) - c * deriv f x := by
    intro c
    have hd : HasDerivAt (shiftEulerOp c f)
        ((1 * deriv f x + x * deriv (deriv f) x) - c * deriv f x) x :=
      ((hasDerivAt_id' x).fun_mul hddf_at.hasDerivAt).fun_sub (hdf_at.hasDerivAt.const_mul c)
    exact hd.deriv
  simp only [shiftEulerOp, hd_shift a, hd_shift b]
  ring

private lemma contDiffOn_degEulerDerivOp {m : ℕ∞ω} {s : Set ℝ} (hs : IsOpen s) (lam : ℝ) :
    ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ (m + n) f s → ContDiffOn ℝ m (degEulerDerivOp lam n f) s
  | 0, _, hf => by simpa using hf
  | n + 1, f, hf => by
    have hadd : (m + 1 : ℕ∞ω) + (n : ℕ∞ω) = m + ((n + 1 : ℕ) : ℕ∞ω) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℕ∞ω), ← add_assoc]
    have h1 : ContDiffOn ℝ (m + 1) (degEulerDerivOp lam n f) s :=
      contDiffOn_degEulerDerivOp hs lam n (hadd.symm ▸ hf)
    exact contDiffOn_shiftEulerOp hs ((n : ℝ) * lam) h1

private lemma degEulerDerivOp_shiftEulerOp_comm {s : Set ℝ} (hs : IsOpen s) (lam a : ℝ) :
    ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f s →
      ∀ {x : ℝ}, x ∈ s →
        degEulerDerivOp lam n (shiftEulerOp a f) x = shiftEulerOp a (degEulerDerivOp lam n f) x
  | 0, _, _, _, _ => rfl
  | n + 1, f, hf, x, hx => by
    have hf_sub : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f s := hf.of_le (by norm_cast; omega)
    have hloc : degEulerDerivOp lam n (shiftEulerOp a f) =ᶠ[𝓝 x]
        shiftEulerOp a (degEulerDerivOp lam n f) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦
        degEulerDerivOp_shiftEulerOp_comm hs lam a n hf_sub hy
    have hadd : ((2 : ℕ) : ℕ∞ω) + (n : ℕ∞ω) = ((n + 1 + 1 : ℕ) : ℕ∞ω) := by
      norm_cast
      omega
    have hdeg_cd : ContDiffOn ℝ (2 : ℕ) (degEulerDerivOp lam n f) s :=
      contDiffOn_degEulerDerivOp (m := (2 : ℕ)) hs lam n (hadd.symm ▸ hf)
    change shiftEulerOp ((n : ℝ) * lam) (degEulerDerivOp lam n (shiftEulerOp a f)) x =
      shiftEulerOp a (shiftEulerOp ((n : ℝ) * lam) (degEulerDerivOp lam n f)) x
    rw [shiftEulerOp, hloc.deriv_eq, hloc.eq_of_nhds, ← shiftEulerOp,
      shiftEulerOp_comm_of_contDiffOn_two hs ((n : ℝ) * lam) a hdeg_cd hx]

/-- Sharp $C^n$ factor-order independence: on any open set $s \subseteq \mathbb{R}$, the reverse
and forward factor orderings of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{n,\lambda}$ agree on
every $C^n$ function $f$. -/
theorem degEulerDerivOpRight_eq_degEulerDerivOp_of_contDiffOn (lam : ℝ) (n : ℕ) {f : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ (n : ℕ) f s) {x : ℝ} (hx : x ∈ s) :
    degEulerDerivOpRight lam n f x = degEulerDerivOp lam n f x := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
    have hcast : ((n : ℕ) : ℕ∞ω) + 1 = ((n + 1 : ℕ) : ℕ∞ω) := by norm_cast
    have hg_cd : ContDiffOn ℝ (n : ℕ) (shiftEulerOp ((n : ℝ) * lam) f) s :=
      contDiffOn_shiftEulerOp (m := (n : ℕ)) hs ((n : ℝ) * lam) (hcast.symm ▸ hf)
    rw [degEulerDerivOpRight_succ]
    change degEulerDerivOpRight lam n (shiftEulerOp ((n : ℝ) * lam) f) x = _
    rw [ih hg_cd hx, degEulerDerivOp_shiftEulerOp_comm hs lam ((n : ℝ) * lam) n hf hx]
    rfl

/-- Factor-order independence on smooth functions: on any open set $s \subseteq \mathbb{R}$, the
reverse-order composition `degEulerDerivOpRight` agrees pointwise with `degEulerDerivOp` on every
smooth ($C^\infty$) function $f$. -/
theorem degEulerDerivOpRight_eq_degEulerDerivOp (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : ℝ} (hx : x ∈ s) :
    degEulerDerivOpRight lam n f x = degEulerDerivOp lam n f x :=
  degEulerDerivOpRight_eq_degEulerDerivOp_of_contDiffOn lam n hs (hf.of_le (by simp)) hx

/-- Eigenfunction action on monomials:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{n,\lambda} x^m = (m)_{n,\lambda} x^m$. -/
theorem degEulerDerivOp_pow (lam : ℝ) (n m : ℕ) :
    degEulerDerivOp lam n (fun x : ℝ ↦ x ^ m) =
      fun x : ℝ ↦ degenerateDescFactorial lam (m : ℝ) n * x ^ m := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    ext x
    rw [degEulerDerivOp_succ_apply, ih, degenerateDescFactorial_succ]
    have hderiv :
        deriv (fun y : ℝ ↦ degenerateDescFactorial lam (m : ℝ) n * y ^ m) x =
          degenerateDescFactorial lam (m : ℝ) n * ((m : ℝ) * x ^ (m - 1)) := by
      exact ((hasDerivAt_pow m x).const_mul (degenerateDescFactorial lam (m : ℝ) n)).deriv
    rw [hderiv]
    cases m with
    | zero =>
      simp
      ring
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hxk : x * x ^ k = x ^ (k + 1) := by rw [pow_succ']
      linear_combination degenerateDescFactorial lam ((k : ℝ) + 1) n * ((k : ℝ) + 1) * hxk

/-! ### 4. Action on exponentials and rational powers -/

private lemma hasDerivAt_degenerateBellPoly (lam x : ℝ) (p : ℕ) :
    HasDerivAt (fun y : ℝ ↦ degenerateBellPoly lam y p)
      (∑ k ∈ Finset.range (p + 1),
        degenerateStirlingSecond lam p k * ((k : ℝ) * x ^ (k - 1))) x := by
  rw [show (fun y : ℝ ↦ degenerateBellPoly lam y p) =
      fun y : ℝ ↦ ∑ k ∈ Finset.range (p + 1), degenerateStirlingSecond lam p k * y ^ k from
      funext fun y ↦ degenerateBellPoly_def lam y p]
  exact HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pow k x).const_mul (degenerateStirlingSecond lam p k)

private lemma euler_recurrence_degenerateBellPoly (lam x : ℝ) (p : ℕ) :
    x * (∑ k ∈ Finset.range (p + 1),
          degenerateStirlingSecond lam p k * ((k : ℝ) * x ^ (k - 1))) +
      x * degenerateBellPoly lam x p - (p : ℝ) * lam * degenerateBellPoly lam x p =
      degenerateBellPoly lam x (p + 1) := by
  have hx_mul :
      x * (∑ k ∈ Finset.range (p + 1),
            degenerateStirlingSecond lam p k * ((k : ℝ) * x ^ (k - 1))) =
        ∑ k ∈ Finset.range (p + 1), (k : ℝ) * degenerateStirlingSecond lam p k * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring
  have hshift :
      ∑ k ∈ Finset.range (p + 1),
          ((k : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p k * x ^ k =
        ∑ k ∈ Finset.range (p + 1),
          ((k + 1 : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p (k + 1) *
            x ^ (k + 1) := by
    have hbot : (((0 : ℕ) : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p 0 * x ^ 0 = 0 :=
      by cases p <;> simp
    have htop :
        ((p + 1 : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p (p + 1) *
          x ^ (p + 1) = 0 := by
      simp [degenerateStirlingSecond_eq_zero_of_lt lam p.lt_succ_self]
    rw [Finset.sum_range_succ' _ p, hbot, add_zero, Finset.sum_range_succ _ p, htop, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hx_mul, degenerateBellPoly_def lam x p, Finset.mul_sum, Finset.mul_sum]
  have hcomb :
      (∑ k ∈ Finset.range (p + 1), (k : ℝ) * degenerateStirlingSecond lam p k * x ^ k) +
        (∑ k ∈ Finset.range (p + 1), x * (degenerateStirlingSecond lam p k * x ^ k)) -
        (∑ k ∈ Finset.range (p + 1),
          (p : ℝ) * lam * (degenerateStirlingSecond lam p k * x ^ k)) =
      (∑ k ∈ Finset.range (p + 1), degenerateStirlingSecond lam p k * x ^ (k + 1)) +
        ∑ k ∈ Finset.range (p + 1),
          ((k : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p k * x ^ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb, hshift, ← Finset.sum_add_distrib, degenerateBellPoly_def lam x (p + 1),
    Finset.sum_range_succ' _ (p + 1), degenerateStirlingSecond_succ_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateStirlingSecond_succ_succ]
  ring

/-- Action of the degenerate Euler differential operator on the exponential function:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} e^x = e^x \phi_{p,\lambda}(x)$. -/
theorem degEulerDerivOp_exp (lam : ℝ) (p : ℕ) (x : ℝ) :
    degEulerDerivOp lam p Real.exp x = Real.exp x * degenerateBellPoly lam x p := by
  suffices h : degEulerDerivOp lam p Real.exp = fun y ↦ Real.exp y * degenerateBellPoly lam y p by
    exact congrFun h x
  induction p with
  | zero =>
    ext y
    simp
  | succ p ih =>
    ext y
    rw [degEulerDerivOp_succ_apply, ih]
    have hd : HasDerivAt (fun z ↦ Real.exp z * degenerateBellPoly lam z p)
        (Real.exp y * degenerateBellPoly lam y p +
          Real.exp y * ∑ k ∈ Finset.range (p + 1),
            degenerateStirlingSecond lam p k * ((k : ℝ) * y ^ (k - 1))) y :=
      (Real.hasDerivAt_exp y).fun_mul (hasDerivAt_degenerateBellPoly lam y p)
    rw [hd.deriv, ← euler_recurrence_degenerateBellPoly lam y p]
    ring

/-- Positive-order Dobinski series form of `degEulerDerivOp_exp` for $p \ge 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} e^x =
\sum_{n=0}^\infty \frac{(n + 1)_{p,\lambda}}{(n + 1)!} x^{n + 1}$. -/
theorem degEulerDerivOp_exp_eq_tsum (lam x : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    degEulerDerivOp lam p Real.exp x =
      ∑' n : ℕ,
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p / ((n + 1).factorial : ℝ) *
          x ^ (n + 1) := by
  rw [degEulerDerivOp_exp, (hasSum_dobinski_degenerateBellPoly_pos lam x hp).tsum_eq]

/-- Three-way identity for $p \ge 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} e^x =
\sum_{n=0}^\infty \frac{(n + 1)_{p,\lambda}}{(n + 1)!} x^{n + 1} = e^x \phi_{p,\lambda}(x)$. -/
theorem degEulerDerivOp_exp_eq_tsum_and_bell (lam x : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    degEulerDerivOp lam p Real.exp x =
      (∑' n : ℕ,
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p / ((n + 1).factorial : ℝ) *
          x ^ (n + 1)) ∧
    (∑' n : ℕ,
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p / ((n + 1).factorial : ℝ) *
          x ^ (n + 1)) =
      Real.exp x * degenerateBellPoly lam x p :=
  ⟨degEulerDerivOp_exp_eq_tsum lam x hp,
    (hasSum_dobinski_degenerateBellPoly_pos lam x hp).tsum_eq⟩

private lemma choose_mul_factorial_succ_eq (r k : ℕ) :
    ((k + r).choose k : ℝ) * (k.factorial : ℝ) * (k + r + 1 : ℝ) =
      ((k + 1 + r).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k + 1) r)
  rw [Nat.add_sub_cancel_left] at h1 h2
  have hnat : (k + r).choose k * k.factorial * (k + r + 1) =
      (k + 1 + r).choose (k + 1) * (k + 1).factorial := by
    refine Nat.mul_right_cancel (Nat.factorial_pos r) ?_
    calc (k + r).choose k * k.factorial * (k + r + 1) * r.factorial
        = (k + r + 1) * ((k + r).choose k * k.factorial * r.factorial) := by ring
      _ = (k + 1 + r).factorial := by
          rw [h1, show k + 1 + r = (k + r) + 1 by omega, Nat.factorial_succ]
      _ = (k + 1 + r).choose (k + 1) * (k + 1).factorial * r.factorial := h2.symm
  exact_mod_cast hnat

private lemma hasDerivAt_pow_mul_inv_one_sub_pow (r k : ℕ) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (fun y : ℝ ↦ y ^ k * (1 / (1 - y)) ^ (k + r + 1))
      ((k : ℝ) * x ^ (k - 1) * (1 / (1 - x)) ^ (k + r + 1) +
        x ^ k * ((k + r + 1 : ℝ) * (1 / (1 - x)) ^ (k + 1 + r + 1))) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (1 - y)) ((1 / (1 - x)) ^ 2) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_div hsub h1x).congr_deriv ?_
    field_simp [h1x]
    ring
  have hpow_inv : HasDerivAt (fun y : ℝ ↦ (1 / (1 - y)) ^ (k + r + 1))
      ((k + r + 1 : ℝ) * (1 / (1 - x)) ^ (k + 1 + r + 1)) x := by
    refine (hinv.fun_pow (k + r + 1)).congr_deriv ?_
    rw [show k + r + 1 - 1 = k + r by omega, show k + 1 + r + 1 = (k + r) + 2 by omega, pow_add]
    push_cast
    ring
  exact (hasDerivAt_pow k x).fun_mul hpow_inv

/-- Action of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda}$ on rational powers
$(1 - x)^{-(r + 1)}$ away from $x = 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \left(\frac{1}{1 - x}\right)^{r + 1}
= \left(\frac{1}{1 - x}\right)^{r + 1} F_{p,\lambda}^{(r + 1)}\!\left(\frac{x}{1 - x}\right)$. -/
theorem degEulerDerivOp_inv_one_sub_pow (lam : ℝ) (p r : ℕ) {x : ℝ} (hx : x ≠ 1) :
    degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x =
      (1 / (1 - x)) ^ (r + 1) * degenerateFubiniPolyOrder (r + 1) lam (x / (1 - x)) p := by
  induction p generalizing x with
  | zero =>
    simp
  | succ p ih =>
    let u : ℕ → ℝ → ℝ := fun k y ↦ y ^ k * (1 / (1 - y)) ^ (k + r + 1)
    let b : ℕ → ℝ := fun k ↦ ((k + r).choose k : ℝ) * (k.factorial : ℝ)
    have hrhs_eq : ∀ y : ℝ,
        (1 / (1 - y)) ^ (r + 1) * degenerateFubiniPolyOrder (r + 1) lam (y / (1 - y)) p =
          ∑ k ∈ Finset.range (p + 1), b k * degenerateStirlingSecond lam p k * u k y := by
      intro y
      rw [degenerateFubiniPolyOrder_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [b, u]
      rw [show k + (r + 1) - 1 = k + r by omega, show y / (1 - y) = y * (1 / (1 - y)) by ring,
        mul_pow, show k + r + 1 = (r + 1) + k by omega, pow_add]
      ring
    have hloc : degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑ k ∈ Finset.range (p + 1), b k * degenerateStirlingSecond lam p k * u k y := by
      refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ ?_
      rw [ih hy, hrhs_eq y]
    have hd_sum :
        HasDerivAt
          (fun y : ℝ ↦ ∑ k ∈ Finset.range (p + 1), b k * degenerateStirlingSecond lam p k * u k y)
          (∑ k ∈ Finset.range (p + 1),
            b k * degenerateStirlingSecond lam p k *
              ((k : ℝ) * x ^ (k - 1) * (1 / (1 - x)) ^ (k + r + 1) +
                x ^ k * ((k + r + 1 : ℝ) * (1 / (1 - x)) ^ (k + 1 + r + 1)))) x :=
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pow_mul_inv_one_sub_pow r k hx).const_mul
          (b k * degenerateStirlingSecond lam p k)
    rw [degEulerDerivOp_succ_apply, hloc.deriv_eq, hloc.eq_of_nhds, hd_sum.deriv]
    have hx_term :
        x * (∑ k ∈ Finset.range (p + 1),
              b k * degenerateStirlingSecond lam p k *
                ((k : ℝ) * x ^ (k - 1) * (1 / (1 - x)) ^ (k + r + 1) +
                  x ^ k * ((k + r + 1 : ℝ) * (1 / (1 - x)) ^ (k + 1 + r + 1)))) =
          ∑ k ∈ Finset.range (p + 1),
            (b k * (k : ℝ) * degenerateStirlingSecond lam p k * u k x +
              b (k + 1) * degenerateStirlingSecond lam p k * u (k + 1) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb : b k * (k + r + 1 : ℝ) = b (k + 1) := choose_mul_factorial_succ_eq r k
      cases k with
      | zero =>
        dsimp only [u]
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, pow_one]
        linear_combination degenerateStirlingSecond lam p 0 * x * (1 / (1 - x)) ^ (1 + r + 1) * hb
      | succ j =>
        dsimp only [u]
        simp only [Nat.add_sub_cancel]
        have hx1 : x * x ^ j = x ^ (j + 1) := (pow_succ' x j).symm
        have hx2 : x * x ^ (j + 1) = x ^ (j + 1 + 1) := (pow_succ' x (j + 1)).symm
        calc x * (b (j + 1) * degenerateStirlingSecond lam p (j + 1) *
              (((j + 1 : ℕ) : ℝ) * x ^ j * (1 / (1 - x)) ^ (j + 1 + r + 1) +
                x ^ (j + 1) * (((j + 1 : ℕ) + r + 1 : ℝ) * (1 / (1 - x)) ^ (j + 1 + 1 + r + 1))))
            = b (j + 1) * ((j + 1 : ℕ) : ℝ) * degenerateStirlingSecond lam p (j + 1) *
                ((x * x ^ j) * (1 / (1 - x)) ^ (j + 1 + r + 1)) +
              (b (j + 1) * (((j + 1 : ℕ) + r + 1 : ℝ))) * degenerateStirlingSecond lam p (j + 1) *
                ((x * x ^ (j + 1)) * (1 / (1 - x)) ^ (j + 1 + 1 + r + 1)) := by ring
          _ = b (j + 1) * ((j + 1 : ℕ) : ℝ) * degenerateStirlingSecond lam p (j + 1) *
                (x ^ (j + 1) * (1 / (1 - x)) ^ (j + 1 + r + 1)) +
              b (j + 1 + 1) * degenerateStirlingSecond lam p (j + 1) *
                (x ^ (j + 1 + 1) * (1 / (1 - x)) ^ (j + 1 + 1 + r + 1)) := by
              rw [hx1, hx2, hb]
    rw [hx_term, Finset.mul_sum]
    have hsub :
        (∑ k ∈ Finset.range (p + 1),
            (b k * (k : ℝ) * degenerateStirlingSecond lam p k * u k x +
              b (k + 1) * degenerateStirlingSecond lam p k * u (k + 1) x)) -
          (∑ k ∈ Finset.range (p + 1),
            (p : ℝ) * lam * (b k * degenerateStirlingSecond lam p k * u k x)) =
        (∑ k ∈ Finset.range (p + 1),
            b (k + 1) * degenerateStirlingSecond lam p k * u (k + 1) x) +
          ∑ k ∈ Finset.range (p + 1),
            b k * ((k : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p k * u k x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hshift :
        ∑ k ∈ Finset.range (p + 1),
            b k * ((k : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p k * u k x =
          ∑ k ∈ Finset.range (p + 1),
            b (k + 1) * ((k + 1 : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p (k + 1) *
              u (k + 1) x := by
      have hbot :
          b 0 * (((0 : ℕ) : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p 0 * u 0 x = 0 :=
        by cases p <;> simp
      have htop :
          b (p + 1) * ((p + 1 : ℝ) - (p : ℝ) * lam) * degenerateStirlingSecond lam p (p + 1) *
            u (p + 1) x = 0 := by
        simp [degenerateStirlingSecond_eq_zero_of_lt lam p.lt_succ_self]
      rw [Finset.sum_range_succ' _ p, hbot, add_zero, Finset.sum_range_succ _ p, htop, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    rw [hsub, hshift, ← Finset.sum_add_distrib, degenerateFubiniPolyOrder_def, Finset.mul_sum,
      Finset.sum_range_succ' _ (p + 1)]
    simp only [degenerateStirlingSecond_succ_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b, u]
    rw [degenerateStirlingSecond_succ_succ, show k + 1 + (r + 1) - 1 = k + 1 + r by omega,
      show x / (1 - x) = x * (1 / (1 - x)) by ring, mul_pow,
      show k + 1 + r + 1 = (r + 1) + (k + 1) by omega, pow_add]
    ring

end DegEulerDerivOp

/-! ### 5. Pochhammer differential operator and higher-order Fubini polynomials -/

section PochhammerDerivOp

/-- Analytic differential operator
$D_r f(x) = \frac{1}{r!} \frac{\mathrm{d}^r}{\mathrm{d}x^r} \bigl[x^r f(x)\bigr]$ over a
nontrivially normed field $\mathbb{k}$. -/
noncomputable def pochhammerDerivOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (r : ℕ) (f : 𝕜 → 𝕜)
    (x : 𝕜) : 𝕜 :=
  (1 / (r.factorial : 𝕜)) * iteratedDeriv r (fun y : 𝕜 ↦ y ^ r * f y) x

/-- Unfolding identity for `pochhammerDerivOp`. -/
theorem pochhammerDerivOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (r : ℕ) (f : 𝕜 → 𝕜)
    (x : 𝕜) :
    pochhammerDerivOp r f x =
      (1 / (r.factorial : 𝕜)) * iteratedDeriv r (fun y : 𝕜 ↦ y ^ r * f y) x :=
  rfl

/-- Order-zero evaluation $D_0 f(x) = f(x)$. -/
@[simp, grind =]
theorem pochhammerDerivOp_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) (x : 𝕜) :
    pochhammerDerivOp 0 f x = f x := by
  simp [pochhammerDerivOp_def]

/-- Algebraic polynomial operator
$D_r p(X) = \frac{1}{r!} \frac{\mathrm{d}^r}{\mathrm{d}X^r} \bigl[X^r p(X)\bigr]$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def pochhammerDerivPoly {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ)
    (p : R[X]) : R[X] :=
  algebraMap ℚ R (1 / (r.factorial : ℚ)) • Polynomial.derivative^[r] (Polynomial.X ^ r * p)

/-- Unfolding identity for `pochhammerDerivPoly`. -/
theorem pochhammerDerivPoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (p : R[X]) :
    pochhammerDerivPoly r p =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) • Polynomial.derivative^[r] (Polynomial.X ^ r * p) :=
  rfl

/-- Order-zero evaluation $D_0 p = p$ on polynomials. -/
@[simp, grind =]
theorem pochhammerDerivPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (p : R[X]) :
    pochhammerDerivPoly 0 p = p := by
  simp [pochhammerDerivPoly_def]

/-- Action of $D_r$ on the degenerate Fubini polynomial in $R[X]$:
$D_r F_{n,\lambda}(X) = F_{n,\lambda}^{(r + 1)}(X)$. -/
theorem pochhammerDerivPoly_degenerateFubini {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ)
    (lam : R) (n : ℕ) :
    pochhammerDerivPoly r (Polynomial.degenerateFubini R lam n) =
      Polynomial.degenerateFubiniOrder R (r + 1) lam n := by
  ext k
  rw [pochhammerDerivPoly_def, Algebra.smul_def, Polynomial.algebraMap_eq, coeff_C_mul,
    coeff_iterate_derivative, coeff_X_pow_mul, coeff_degenerateFubini, coeff_degenerateFubiniOrder,
    show k + (r + 1) - 1 = k + r by omega, nsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose,
    show (k + r).choose r = (k + r).choose k by rw [Nat.add_comm k r, Nat.choose_symm_add]]
  have hr : algebraMap ℚ R (1 / (r.factorial : ℚ)) * (r.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one]
  push_cast
  linear_combination ((k + r).choose k : R) * (k.factorial : R) *
    degenerateStirlingSecond lam n k * hr

private lemma iteratedDeriv_eval_poly {𝕜 : Type*} [NontriviallyNormedField 𝕜] (r : ℕ) (p : 𝕜[X])
    (x : 𝕜) :
    iteratedDeriv r (fun y : 𝕜 ↦ p.eval y) x = (Polynomial.derivative^[r] p).eval x := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (fun y : 𝕜 ↦ p.eval y) = fun y : 𝕜 ↦ p.derivative.eval y from
        funext fun y ↦ p.deriv]
    exact ih p.derivative

/-- Analytic action of $D_r$ on degenerate Fubini polynomials over any characteristic-zero
nontrivially normed field $\mathbb{k}$ (covering both $\mathbb{R}$ and $\mathbb{C}$):
$D_r F_{n,\lambda}(x) = F_{n,\lambda}^{(r + 1)}(x)$. -/
@[simp]
theorem pochhammerDerivOp_degenerateFubiniPoly_eq_order {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] (r n : ℕ) (lam x : 𝕜) :
    pochhammerDerivOp r (fun y : 𝕜 ↦ degenerateFubiniPoly lam y n) x =
      degenerateFubiniPolyOrder (r + 1) lam x n := by
  have hfun : (fun y : 𝕜 ↦ y ^ r * degenerateFubiniPoly lam y n) =
      fun y : 𝕜 ↦ (Polynomial.X ^ r * Polynomial.degenerateFubini 𝕜 lam n).eval y := by
    ext y
    simp
  have heval :
      (pochhammerDerivPoly r (Polynomial.degenerateFubini 𝕜 lam n)).eval x =
        (1 / (r.factorial : 𝕜)) *
          (Polynomial.derivative^[r]
            (Polynomial.X ^ r * Polynomial.degenerateFubini 𝕜 lam n)).eval x := by
    rw [pochhammerDerivPoly_def, eval_smul, smul_eq_mul]
    simp
  rw [pochhammerDerivOp_def, hfun, iteratedDeriv_eval_poly, ← heval,
    pochhammerDerivPoly_degenerateFubini, eval_degenerateFubiniOrder]

/-- Coefficient-sum expansion of $D_r F_{n,\lambda}(x)$ over any characteristic-zero nontrivially
normed field $\mathbb{k}$:
$D_r F_{n,\lambda}(x) = \sum_{k=0}^n \binom{k + r}{k} k!\, S_{2,\lambda}(n, k) x^k$. -/
theorem pochhammerDerivOp_degenerateFubiniPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] (r n : ℕ) (lam x : 𝕜) :
    pochhammerDerivOp r (fun y : 𝕜 ↦ degenerateFubiniPoly lam y n) x =
      ∑ k ∈ Finset.range (n + 1),
        ((k + r).choose k : 𝕜) * (k.factorial : 𝕜) * degenerateStirlingSecond lam n k * x ^ k := by
  rw [pochhammerDerivOp_degenerateFubiniPoly_eq_order, degenerateFubiniPolyOrder_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show k + (r + 1) - 1 = k + r by omega]

end PochhammerDerivOp

end Papers.arxiv_2203_00217
