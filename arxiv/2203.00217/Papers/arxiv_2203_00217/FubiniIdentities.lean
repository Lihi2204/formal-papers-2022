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

public import Papers.arxiv_2203_00217.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degenerate Fubini Generating Functions, Operator Identities, and Differential Equations

This module formalizes under standard Lean axioms the ordinary generating functions for
degenerate falling-factorial values and consecutive-integer falling-factorial sums, geometric-tail
series identities, higher-order Pochhammer-operator generating series, and the differential-operator
identity for degenerate Fubini polynomials established by Kim and Kim in `arXiv:2203.00217v1`.

## Main declarations

- `Papers.arxiv_2203_00217.degEulerDerivOp_one_div_one_sub`,
  `Papers.arxiv_2203_00217.hasSum_degenerateDescFactorial_pow_eq_fubini`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_one_div_one_sub_eq_tsum_and_fubini`:
  action of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda}$ on $(1 - x)^{-1}$ and its
  convergent power-series expansion in terms of $F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$.
- `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_mul_pow`,
  `Papers.arxiv_2203_00217.tsum_fallingFactorialSum_mul_pow`:
  ordinary generating function
  $\sum_{n=1}^\infty S_{n,\lambda}(p) x^n =
  (1 - x)^{-2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$ for $p \ge 1$ and $|x| < 1$.
- `Papers.arxiv_2203_00217.hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`,
  `Papers.arxiv_2203_00217.tsum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`:
  geometric-remainder series
  $\sum_{n=1}^\infty (n)_{p,\lambda} \left(\frac{1}{1 - x} - \sum_{l=0}^n x^l\right) =
  \frac{x}{(1 - x)^2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$ for $p \ge 1$ and $|x| < 1$.
- `Papers.arxiv_2203_00217.degEulerDerivOp_inv_one_sub_pow_eq_pochhammerDerivOp`,
  `Papers.arxiv_2203_00217.hasSum_choose_mul_degenerateDescFactorial_eq_pochhammerDerivOp`,
  `Papers.arxiv_2203_00217.degEulerDerivOp_inv_one_sub_pow_eq_tsum_and_pochhammerDerivOp`:
  action of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda}$ on $(1 - x)^{-(r + 1)}$
  and negative-binomial generating identity in terms of
  $D_r F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$ for all $p, r \ge 0$.
- `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_mul_choose_pow`,
  `Papers.arxiv_2203_00217.hasSum_degenerateFubini_diff_eq`,
  `Papers.arxiv_2203_00217.degenerateFubini_diff_eq_tsum`:
  iterated-derivative generating identity for $S_{n,\lambda}(p) \binom{n + r}{r}$ and the resulting
  differential-operator series identity for degenerate Fubini polynomials.
- `Papers.arxiv_2203_00217.exists_fubiniIdentities_witness`:
  intended-domain non-vacuity and hypothesis-sharpness witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.00217v1`):

- Section 2, Eqs. (35)--(37) and Theorem 8 (lines 298--324):
  `degEulerDerivOp_one_div_one_sub`, `hasSum_degenerateDescFactorial_pow_eq_fubini`,
  `degEulerDerivOp_one_div_one_sub_eq_tsum_and_fubini`, `hasSum_fallingFactorialSum_mul_pow`,
  `tsum_fallingFactorialSum_mul_pow`.
- Section 2, Eq. (38) and Corollary 9 (lines 325--338):
  `hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`,
  `tsum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`.
- Section 2, Eqs. (42)--(43) and Theorem 11 (lines 361--380):
  `degEulerDerivOp_inv_one_sub_pow_eq_pochhammerDerivOp`,
  `hasSum_choose_mul_degenerateDescFactorial_eq_pochhammerDerivOp`,
  `degEulerDerivOp_inv_one_sub_pow_eq_tsum_and_pochhammerDerivOp`.
- Section 2, Eqs. (44)--(45) and Theorem 12 (lines 381--401):
  `hasSum_fallingFactorialSum_mul_choose_pow`, `hasSum_degenerateFubini_diff_eq`,
  `degenerateFubini_diff_eq_tsum`, `exists_fubiniIdentities_witness`.
-/

public section

open Finset
open scoped Topology

namespace Papers.arxiv_2203_00217

/-! ### 1. Ordinary generating functions for falling factorials and their consecutive sums -/

section OrdinaryGeneratingFunctions

private lemma hasSum_choose_mul_pow_succ {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2).choose (d + 1) : ℝ) * x ^ (n + 1))
      (x ^ d * (1 - x)⁻¹ ^ (d + 2)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm := (Real.hasSum_choose_add_mul_pow (c + 2) hx).mul_left (x ^ (c + 1))
  have hshift :
      HasSum (fun l : ℕ ↦ ((l + c + 2).choose (c + 1 + 1) : ℝ) * x ^ (l + c + 1))
        (x ^ (c + 1) * (1 - x)⁻¹ ^ (c + 1 + 2) -
          ∑ s ∈ Finset.range c, ((s + 2).choose (c + 1 + 1) : ℝ) * x ^ (s + 1)) := by
    have hlow : ∑ s ∈ Finset.range c, ((s + 2).choose (c + 1 + 1) : ℝ) * x ^ (s + 1) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hslt : s < c := Finset.mem_range.mp hs
        simp [Nat.choose_eq_zero_of_lt (by omega : s + 2 < c + 1 + 1)]
    rw [hlow, sub_zero]
    refine hm.congr_fun fun l ↦ ?_
    have hch : (l + (c + 2)).choose l = (l + c + 2).choose (c + 1 + 1) := by
      rw [Nat.choose_symm_add, show l + (c + 2) = l + c + 2 by omega]
    rw [hch, show x ^ (c + 1) * (((l + c + 2).choose (c + 1 + 1) : ℝ) * x ^ l) =
      ((l + c + 2).choose (c + 1 + 1) : ℝ) * (x ^ (c + 1) * x ^ l) by ring, ← pow_add,
      show c + 1 + l = l + c + 1 by omega]
  exact (hasSum_nat_add_iff' c).mp hshift

private lemma degenerateFubiniPoly_eq_sum_Icc {A : Type*} [CommRing A] (lam z : A) {p : ℕ}
    (hp : 1 ≤ p) :
    degenerateFubiniPoly lam z p =
      ∑ m ∈ Finset.Icc 1 p, (m.factorial : A) * degenerateStirlingSecond lam p m * z ^ m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [degenerateFubiniPoly_def]
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_
  · rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc, not_and_or] at hnot
    have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- Action of the degenerate Euler differential operator on $(1 - x)^{-1}$ away from $x = 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \frac{1}{1 - x} =
\frac{1}{1 - x} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem degEulerDerivOp_one_div_one_sub (lam : ℝ) (p : ℕ) {x : ℝ} (hx : x ≠ 1) :
    degEulerDerivOp lam p (fun y : ℝ ↦ 1 / (1 - y)) x =
      1 / (1 - x) * degenerateFubiniPoly lam (x / (1 - x)) p := by
  simpa using degEulerDerivOp_inv_one_sub_pow lam p 0 hx

/-- Convergent power-series identity for degenerate falling-factorial values on $|x| < 1$:
$\sum_{n=0}^\infty (n)_{p,\lambda} x^n =
\frac{1}{1 - x} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem hasSum_degenerateDescFactorial_pow_eq_fubini (lam : ℝ) (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ degenerateDescFactorial lam (n : ℝ) p * x ^ n)
      (1 / (1 - x) * degenerateFubiniPoly lam (x / (1 - x)) p) := by
  simpa [one_div] using Real.hasSum_degenerateDescFactorial_mul_pow lam p hx

/-- Combined operator, power-series, and degenerate Fubini polynomial identity on $|x| < 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \frac{1}{1 - x} =
\sum_{n=0}^\infty (n)_{p,\lambda} x^n =
\frac{1}{1 - x} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem degEulerDerivOp_one_div_one_sub_eq_tsum_and_fubini (lam : ℝ) (p : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    degEulerDerivOp lam p (fun y : ℝ ↦ 1 / (1 - y)) x =
      (∑' n : ℕ, degenerateDescFactorial lam (n : ℝ) p * x ^ n) ∧
    (∑' n : ℕ, degenerateDescFactorial lam (n : ℝ) p * x ^ n) =
      1 / (1 - x) * degenerateFubiniPoly lam (x / (1 - x)) p := by
  have hx1 : x ≠ 1 := ne_of_lt (abs_lt.mp hx).2
  have hs := (hasSum_degenerateDescFactorial_pow_eq_fubini lam p hx).tsum_eq
  exact ⟨(degEulerDerivOp_one_div_one_sub lam p hx1).trans hs.symm, hs⟩

/-- Ordinary generating function for consecutive-integer degenerate falling-factorial sums on
$|x| < 1$ for $p \ge 1$:
$\sum_{n=0}^\infty S_{n + 1,\lambda}(p) x^{n + 1} =
\frac{1}{(1 - x)^2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem hasSum_fallingFactorialSum_mul_pow {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * x ^ (n + 1))
      (1 / (1 - x) ^ 2 * degenerateFubiniPoly lam (x / (1 - x)) p) := by
  have hsum :
      HasSum
        (fun n : ℕ ↦
          ∑ m ∈ Finset.Icc 1 p,
            ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
              (((n + 2).choose (m + 1) : ℝ) * x ^ (n + 1)))
        (∑ m ∈ Finset.Icc 1 p,
          ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
            (x ^ m * (1 - x)⁻¹ ^ (m + 2))) :=
    hasSum_sum fun m hm ↦
      (hasSum_choose_mul_pow_succ (Finset.mem_Icc.mp hm).1 hx).mul_left
        ((m.factorial : ℝ) * degenerateStirlingSecond lam p m)
  have htarget :
      (∑ m ∈ Finset.Icc 1 p,
          ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
            (x ^ m * (1 - x)⁻¹ ^ (m + 2))) =
        1 / (1 - x) ^ 2 * degenerateFubiniPoly lam (x / (1 - x)) p := by
    rw [degenerateFubiniPoly_eq_sum_Icc lam (x / (1 - x)) hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [div_eq_mul_inv, ← inv_pow, mul_pow, pow_add]
    ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [fallingFactorialSum_eq_sum_stirlingSecond lam hp (n + 1), Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- `tsum` form of `hasSum_fallingFactorialSum_mul_pow` for $p \ge 1$ and $|x| < 1$. -/
theorem tsum_fallingFactorialSum_mul_pow {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    (∑' n : ℕ, fallingFactorialSum lam p (n + 1) * x ^ (n + 1)) =
      1 / (1 - x) ^ 2 * degenerateFubiniPoly lam (x / (1 - x)) p :=
  (hasSum_fallingFactorialSum_mul_pow hp lam hx).tsum_eq

end OrdinaryGeneratingFunctions

/-! ### 2. Geometric-remainder series identity -/

section GeometricRemainder

private lemma one_div_one_sub_sub_geom_sum {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    1 / (1 - x) - ∑ l ∈ Finset.range (m + 1), x ^ l = x ^ (m + 1) / (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one]
    field_simp [h1x]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    field_simp [h1x]
    ring

/-- Convergent geometric-remainder series identity for $p \ge 1$ and $|x| < 1$:
$\sum_{n=0}^\infty (n + 1)_{p,\lambda} \left(\frac{1}{1 - x} - \sum_{l=0}^{n + 1} x^l\right) =
\frac{x}{(1 - x)^2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom {p : ℕ} (hp : 1 ≤ p) (lam : ℝ)
    {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p *
          (1 / (1 - x) - ∑ l ∈ Finset.range ((n + 1) + 1), x ^ l))
      (x / (1 - x) ^ 2 * degenerateFubiniPoly lam (x / (1 - x)) p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hx1 : x ≠ 1 := ne_of_lt (abs_lt.mp hx).2
  have hpos :
      HasSum (fun n : ℕ ↦ degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) (q + 1) * x ^ (n + 1))
        (1 / (1 - x) * degenerateFubiniPoly lam (x / (1 - x)) (q + 1)) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr
      (hasSum_degenerateDescFactorial_pow_eq_fubini lam (q + 1) hx)
    simpa [Finset.sum_range_one] using h0
  refine (hpos.mul_left (x / (1 - x))).congr_fun (fun n ↦ ?_) |>.trans_eq
    (congrArg nhds (by simp only [div_eq_mul_inv, ← inv_pow]; ring))
  rw [one_div_one_sub_sub_geom_sum hx1 (n + 1), show (n + 1) + 1 = n + 2 from rfl, pow_succ']
  ring

/-- `tsum` form of `hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`. -/
theorem tsum_degenerateDescFactorial_mul_inv_one_sub_sub_geom {p : ℕ} (hp : 1 ≤ p) (lam : ℝ)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ,
        degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) p *
          (1 / (1 - x) - ∑ l ∈ Finset.range ((n + 1) + 1), x ^ l)) =
      x / (1 - x) ^ 2 * degenerateFubiniPoly lam (x / (1 - x)) p :=
  (hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom hp lam hx).tsum_eq

end GeometricRemainder

/-! ### 3. Higher-order rational-power and Pochhammer-operator generating identities -/

section PochhammerGeneratingIdentities

/-- Action of $\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda}$ on $(1 - x)^{-(r + 1)}$
in terms of the Pochhammer differential operator $D_r$ away from $x = 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \left(\frac{1}{1 - x}\right)^{r + 1} =
\left(\frac{1}{1 - x}\right)^{r + 1} D_r F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem degEulerDerivOp_inv_one_sub_pow_eq_pochhammerDerivOp (lam : ℝ) (p r : ℕ) {x : ℝ}
    (hx : x ≠ 1) :
    degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x =
      (1 / (1 - x)) ^ (r + 1) *
        pochhammerDerivOp r (fun z : ℝ ↦ degenerateFubiniPoly lam z p) (x / (1 - x)) := by
  rw [degEulerDerivOp_inv_one_sub_pow lam p r hx, pochhammerDerivOp_degenerateFubiniPoly_eq_order]

/-- Convergent negative-binomial generating series for degenerate falling factorials in terms of
$D_r F_{p,\lambda}$ on $|x| < 1$:
$\sum_{n=0}^\infty \binom{n + r}{n} (n)_{p,\lambda} x^n =
\left(\frac{1}{1 - x}\right)^{r + 1} D_r F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem hasSum_choose_mul_degenerateDescFactorial_eq_pochhammerDerivOp (lam : ℝ) (p r : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ ((n + r).choose n : ℝ) * degenerateDescFactorial lam (n : ℝ) p * x ^ n)
      ((1 / (1 - x)) ^ (r + 1) *
        pochhammerDerivOp r (fun z : ℝ ↦ degenerateFubiniPoly lam z p) (x / (1 - x))) := by
  simpa [Nat.choose_symm_add, one_div] using
    Real.hasSum_choose_mul_degenerateDescFactorial_mul_pow lam p r hx

/-- Combined operator, negative-binomial series, and Pochhammer-operator identity on $|x| < 1$:
$\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \left(\frac{1}{1 - x}\right)^{r + 1} =
\sum_{n=0}^\infty \binom{n + r}{n} (n)_{p,\lambda} x^n =
\left(\frac{1}{1 - x}\right)^{r + 1} D_r F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)$. -/
theorem degEulerDerivOp_inv_one_sub_pow_eq_tsum_and_pochhammerDerivOp (lam : ℝ) (p r : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x =
      (∑' n : ℕ, ((n + r).choose n : ℝ) * degenerateDescFactorial lam (n : ℝ) p * x ^ n) ∧
    (∑' n : ℕ, ((n + r).choose n : ℝ) * degenerateDescFactorial lam (n : ℝ) p * x ^ n) =
      (1 / (1 - x)) ^ (r + 1) *
        pochhammerDerivOp r (fun z : ℝ ↦ degenerateFubiniPoly lam z p) (x / (1 - x)) := by
  have hx1 : x ≠ 1 := ne_of_lt (abs_lt.mp hx).2
  have hs := (hasSum_choose_mul_degenerateDescFactorial_eq_pochhammerDerivOp lam p r hx).tsum_eq
  exact ⟨(degEulerDerivOp_inv_one_sub_pow_eq_pochhammerDerivOp lam p r hx1).trans hs.symm, hs⟩

end PochhammerGeneratingIdentities

/-! ### 4. Differential equation for degenerate Fubini polynomials -/

section DifferentialEquation

private lemma factorial_mul_choose_succ_eq (k j : ℕ) :
    (j.factorial : ℝ) * ((k + j).choose j : ℝ) * (k + j + 1 : ℝ) =
      ((j + 1).factorial : ℝ) * ((k + (j + 1)).choose (j + 1) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (j + 1) k)
  rw [Nat.add_sub_cancel] at h1 h2
  have hnat : j.factorial * (k + j).choose j * (k + j + 1) =
      (j + 1).factorial * (k + (j + 1)).choose (j + 1) := by
    refine Nat.mul_right_cancel (Nat.factorial_pos k) ?_
    calc j.factorial * (k + j).choose j * (k + j + 1) * k.factorial
        = (k + j + 1) * ((k + j).choose j * j.factorial * k.factorial) := by ring
      _ = (k + (j + 1)).factorial := by
          rw [h1, show k + (j + 1) = (k + j) + 1 by omega, Nat.factorial_succ]
      _ = (k + (j + 1)).choose (j + 1) * (j + 1).factorial * k.factorial := h2.symm
      _ = (j + 1).factorial * (k + (j + 1)).choose (j + 1) * k.factorial := by ring
  exact_mod_cast hnat

private lemma iteratedDeriv_inv_one_sub_pow (k j : ℕ) {x : ℝ} (hx : x ≠ 1) :
    iteratedDeriv j (fun y : ℝ ↦ (1 - y)⁻¹ ^ (k + 1)) x =
      (j.factorial : ℝ) * ((k + j).choose j : ℝ) * (1 - x)⁻¹ ^ (k + 1 + j) := by
  induction j generalizing x with
  | zero =>
    simp
  | succ j ih =>
    have hloc : iteratedDeriv j (fun y : ℝ ↦ (1 - y)⁻¹ ^ (k + 1)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (j.factorial : ℝ) * ((k + j).choose j : ℝ) * (1 - y)⁻¹ ^ (k + 1 + j) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ ih hy
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hinv : HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) ((1 - x)⁻¹ ^ 2) x := by
      rw [show (fun y : ℝ ↦ (1 - y)⁻¹) = fun y : ℝ ↦ 1 / (1 - y) from
        funext fun y ↦ (one_div _).symm]
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div hsub h1x).congr_deriv ?_
      field_simp [h1x]
      ring
    have hpow : HasDerivAt
        (fun y : ℝ ↦ (j.factorial : ℝ) * ((k + j).choose j : ℝ) * (1 - y)⁻¹ ^ (k + 1 + j))
        (((j + 1).factorial : ℝ) * ((k + (j + 1)).choose (j + 1) : ℝ) *
          (1 - x)⁻¹ ^ (k + 1 + (j + 1))) x := by
      refine ((hinv.fun_pow (k + 1 + j)).const_mul
        ((j.factorial : ℝ) * ((k + j).choose j : ℝ))).congr_deriv ?_
      have hsc := factorial_mul_choose_succ_eq k j
      rw [show k + 1 + j - 1 = k + j by omega,
        show k + 1 + (j + 1) = (k + j) + 2 by omega, pow_add]
      push_cast
      linear_combination (1 - x)⁻¹ ^ (k + j) * (1 - x)⁻¹ ^ 2 * hsc
    rw [iteratedDeriv_succ, hloc.deriv_eq, hpow.deriv]

private lemma inv_factorial_mul_iteratedDeriv_monomial_div (r m : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (1 / (r.factorial : ℝ)) *
        iteratedDeriv r (fun y : ℝ ↦ (1 - y)⁻¹ ^ (m + 2) * y ^ (m + r)) x =
      ∑ j ∈ Finset.range (r + 1),
        ((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ) *
          x ^ (m + j) * (1 - x)⁻¹ ^ (m + 2 + j) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hcd1 : ContDiffAt ℝ r (fun y : ℝ ↦ (1 - y)⁻¹ ^ (m + 2)) x :=
    ((contDiffAt_const.sub contDiffAt_id).inv h1x).pow (m + 2)
  have hcd2 : ContDiffAt ℝ r (fun y : ℝ ↦ y ^ (m + r)) x :=
    contDiffAt_id.pow (m + r)
  rw [iteratedDeriv_fun_mul hcd1 hcd2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) =
      (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
  have hrf : (1 / (r.factorial : ℝ)) * (r.factorial : ℝ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [show m + 2 = (m + 1) + 1 from rfl, iteratedDeriv_inv_one_sub_pow (m + 1) j hx,
    iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose,
    show m + r - (r - j) = m + j by omega]
  push_cast
  calc (1 / (r.factorial : ℝ)) *
        ((r.choose j : ℝ) *
          ((j.factorial : ℝ) * ((m + 1 + j).choose j : ℝ) * (1 - x)⁻¹ ^ (m + 1 + 1 + j)) *
          (((r - j).factorial : ℝ) * ((m + r).choose (r - j) : ℝ) * x ^ (m + j)))
      = ((1 / (r.factorial : ℝ)) *
          ((r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ))) *
          (((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ) *
            x ^ (m + j) * (1 - x)⁻¹ ^ (m + 2 + j)) := by ring
    _ = ((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ) *
          x ^ (m + j) * (1 - x)⁻¹ ^ (m + 2 + j) := by rw [hch, hrf, one_mul]

private lemma choose_mul_choose_succ_sub (m j n : ℕ) :
    (m + 1 + j).choose j * (n + 2).choose (m + 1 + j) =
      (n + 2).choose (m + 1) * (n + 1 - m).choose j := by
  by_cases hmn : n + 1 < m
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < m + 1 + j),
      Nat.choose_eq_zero_of_lt (by omega : n + 2 < m + 1)]
    simp
  · by_cases hjn : n + 1 - m < j
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < m + 1 + j),
        Nat.choose_eq_zero_of_lt hjn]
      simp
    · refine Nat.mul_right_cancel
        (by positivity : 0 < (m + 1).factorial * j.factorial * (n + 1 - m - j).factorial) ?_
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j (m + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 + j ≤ n + 2)
      have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ n + 2)
      have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n + 1 - m)
      rw [Nat.add_sub_cancel] at h1
      rw [show n + 2 - (m + 1 + j) = n + 1 - m - j by omega] at h2
      rw [show n + 2 - (m + 1) = n + 1 - m by omega] at h3
      calc (m + 1 + j).choose j * (n + 2).choose (m + 1 + j) *
            ((m + 1).factorial * j.factorial * (n + 1 - m - j).factorial)
          = (n + 2).choose (m + 1 + j) *
              ((m + 1 + j).choose j * j.factorial * (m + 1).factorial) *
              (n + 1 - m - j).factorial := by ring
        _ = (n + 2).factorial := by rw [h1, h2]
        _ = (n + 2).choose (m + 1) * (m + 1).factorial * (n + 1 - m).factorial := h3.symm
        _ = (n + 2).choose (m + 1) * (n + 1 - m).choose j *
              ((m + 1).factorial * j.factorial * (n + 1 - m - j).factorial) := by
            rw [← h4]; ring

private lemma sum_vandermonde_choose_eq (r m n : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
        (m + r).choose (r - j) * ((m + 1 + j).choose j * (n + 2).choose (m + 1 + j)) =
      (n + 2).choose (m + 1) * (n + 1 + r).choose r := by
  simp_rw [choose_mul_choose_succ_sub, ← mul_assoc,
    show ∀ j : ℕ, (m + r).choose (r - j) * (n + 2).choose (m + 1) =
      (n + 2).choose (m + 1) * (m + r).choose (r - j) from fun _ ↦ mul_comm _ _,
    mul_assoc, ← Finset.mul_sum]
  by_cases hmn : n + 1 < m
  · simp [Nat.choose_eq_zero_of_lt (by omega : n + 2 < m + 1)]
  · congr 1
    have hv := Nat.add_choose_eq (n + 1 - m) (m + r) r
    rw [show n + 1 - m + (m + r) = n + 1 + r by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hv.symm

/-- Convergent iterated-derivative generating series for consecutive-integer falling-factorial
sums weighted by $\binom{n + r}{r}$ on $|x| < 1$ for $p \ge 1$:
$\sum_{n=0}^\infty S_{n + 1,\lambda}(p) \binom{n + 1 + r}{r} x^{n + 1} =
\frac{1}{r!} \frac{\mathrm{d}^r}{\mathrm{d}x^r}
\left[\frac{x^r}{(1 - x)^2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)\right]$. -/
theorem hasSum_fallingFactorialSum_mul_choose_pow (r : ℕ) {p : ℕ} (hp : 1 ≤ p) (lam : ℝ)
    {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * ((n + 1 + r).choose r : ℝ) * x ^ (n + 1))
      ((1 / (r.factorial : ℝ)) *
        iteratedDeriv r
          (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x) := by
  have hx1 : x ≠ 1 := ne_of_lt (abs_lt.mp hx).2
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hfun :
      (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) =
        fun y : ℝ ↦
          ∑ m ∈ Finset.Icc 1 p,
            ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
              ((1 - y)⁻¹ ^ (m + 2) * y ^ (m + r)) := by
    ext y
    rw [degenerateFubiniPoly_eq_sum_Icc lam (y / (1 - y)) hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [div_eq_mul_inv, ← inv_pow, mul_pow, pow_add]
    ring
  have hderiv :
      (1 / (r.factorial : ℝ)) *
          iteratedDeriv r
            (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x =
        ∑ m ∈ Finset.Icc 1 p,
          ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
            ∑ j ∈ Finset.range (r + 1),
              ((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ) *
                (x ^ (m + j) * (1 - x)⁻¹ ^ (m + 2 + j)) := by
    have hcd : ∀ m ∈ Finset.Icc 1 p,
        ContDiffAt ℝ r
          (fun y : ℝ ↦
            ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
              ((1 - y)⁻¹ ^ (m + 2) * y ^ (m + r))) x :=
      fun m _ ↦ contDiffAt_const.mul
        ((((contDiffAt_const.sub contDiffAt_id).inv h1x).pow (m + 2)).mul
          (contDiffAt_id.pow (m + r)))
    rw [hfun, iteratedDeriv_fun_sum hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedDeriv_const_mul_field,
      show (1 / (r.factorial : ℝ)) *
          (((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
            iteratedDeriv r (fun y : ℝ ↦ (1 - y)⁻¹ ^ (m + 2) * y ^ (m + r)) x) =
        ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
          ((1 / (r.factorial : ℝ)) *
            iteratedDeriv r (fun y : ℝ ↦ (1 - y)⁻¹ ^ (m + 2) * y ^ (m + r)) x) by ring,
      inv_factorial_mul_iteratedDeriv_monomial_div r m hx1]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum :
      HasSum
        (fun n : ℕ ↦
          ∑ m ∈ Finset.Icc 1 p,
            ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
              ∑ j ∈ Finset.range (r + 1),
                (((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ)) *
                  (((n + 2).choose (m + 1 + j) : ℝ) * x ^ (n + 1)))
        (∑ m ∈ Finset.Icc 1 p,
          ((m.factorial : ℝ) * degenerateStirlingSecond lam p m) *
            ∑ j ∈ Finset.range (r + 1),
              ((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ) *
                (x ^ (m + j) * (1 - x)⁻¹ ^ (m + 2 + j))) := by
    refine hasSum_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    refine (hasSum_sum fun j _ ↦ ?_).mul_left
      ((m.factorial : ℝ) * degenerateStirlingSecond lam p m)
    have hmj : 1 ≤ m + j := by omega
    simpa [show m + j + 1 = m + 1 + j by omega, show m + j + 2 = m + 2 + j by omega] using
      (hasSum_choose_mul_pow_succ hmj hx).mul_left
        (((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ))
  rw [hderiv]
  refine hsum.congr_fun fun n ↦ ?_
  rw [fallingFactorialSum_eq_sum_stirlingSecond lam hp (n + 1), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hv_cast :
      (∑ j ∈ Finset.range (r + 1),
          (((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ)) *
            (((n + 2).choose (m + 1 + j) : ℝ) * x ^ (n + 1))) =
        (((n + 2).choose (m + 1) : ℝ) * ((n + 1 + r).choose r : ℝ)) * x ^ (n + 1) := by
    calc (∑ j ∈ Finset.range (r + 1),
            (((m + r).choose (r - j) : ℝ) * ((m + 1 + j).choose j : ℝ)) *
              (((n + 2).choose (m + 1 + j) : ℝ) * x ^ (n + 1)))
        = (∑ j ∈ Finset.range (r + 1),
            (((m + r).choose (r - j) *
              ((m + 1 + j).choose j * (n + 2).choose (m + 1 + j)) : ℕ) : ℝ)) *
            x ^ (n + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      _ = (((n + 2).choose (m + 1) : ℝ) * ((n + 1 + r).choose r : ℝ)) * x ^ (n + 1) := by
          rw [← Nat.cast_sum, sum_vandermonde_choose_eq, Nat.cast_mul]
  rw [hv_cast]
  ring

private lemma sum_range_degenerateDescFactorial_succ (lam : ℝ) (p n : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p =
      fallingFactorialSum lam p n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, fallingFactorialSum_succ]

private lemma degenerateDescFactorial_nonneg_of_nonpos {mu : ℝ} (hmu : mu ≤ 0) (k p : ℕ) :
    0 ≤ degenerateDescFactorial mu ((k + 1 : ℕ) : ℝ) p := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have h1 : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (j : ℝ) * (-mu) := mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hmu)
  linarith

private lemma abs_degenerateDescFactorial_le (lam : ℝ) (k p : ℕ) :
    |degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p| ≤
      degenerateDescFactorial (-|lam|) ((k + 1 : ℕ) : ℝ) p := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _)
      (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) k p)
    have htri := abs_sub_le (((k + 1 : ℕ) : ℝ)) 0 ((p : ℝ) * lam)
    have ha : |((k + 1 : ℕ) : ℝ) - 0| = ((k + 1 : ℕ) : ℝ) := by
      rw [sub_zero]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    have hb : |0 - (p : ℝ) * lam| = (p : ℝ) * |lam| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith

private lemma hasSum_fallingFactorialSum_pred_mul_choose_pow (r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p n * (((n + 1 + r).choose r : ℝ) * x ^ (n + 1)))
      ((1 / (r.factorial : ℝ)) *
          iteratedDeriv r
            (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x -
        degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hx1 : x ≠ 1 := ne_of_lt (abs_lt.mp hx).2
  have h1 := hasSum_fallingFactorialSum_mul_choose_pow r hp lam hx
  have h2 :
      HasSum
        (fun n : ℕ ↦
          degenerateDescFactorial lam ((n + 1 : ℕ) : ℝ) (q + 1) *
            ((n + 1 + r).choose r : ℝ) * x ^ (n + 1))
        (degEulerDerivOp lam (q + 1) (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr
      (hasSum_choose_mul_degenerateDescFactorial_eq_pochhammerDerivOp lam (q + 1) r hx)
    rw [Finset.sum_range_one, ← degEulerDerivOp_inv_one_sub_pow_eq_pochhammerDerivOp lam (q + 1) r
      hx1] at h0
    simp only [Nat.cast_zero, degenerateDescFactorial_zero_arg_succ, mul_zero, zero_mul,
      sub_zero] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [Nat.choose_symm_add]
    ring
  refine (h1.sub h2).congr_fun fun n ↦ ?_
  rw [fallingFactorialSum_succ]
  ring

/-- Differential-operator and negative-binomial remainder series identity for degenerate Fubini
polynomials on $|x| < 1$ for $p \ge 1$:
$\sum_{k=0}^\infty (k + 1)_{p,\lambda}
\left(\frac{1}{(1 - x)^{r + 1}} - \sum_{j=0}^{k + 1} \binom{r + j}{j} x^j\right) =
\frac{1}{r!} \frac{\mathrm{d}^r}{\mathrm{d}x^r}
\left[\frac{x^r}{(1 - x)^2} F_{p,\lambda}\!\left(\frac{x}{1 - x}\right)\right] -
\left(x \frac{\mathrm{d}}{\mathrm{d}x}\right)_{p,\lambda} \left(\frac{1}{1 - x}\right)^{r + 1}$. -/
theorem hasSum_degenerateFubini_diff_eq (r : ℕ) {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum
      (fun k : ℕ ↦
        degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
          (1 / (1 - x) ^ (r + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((r + j).choose j : ℝ) * x ^ j))
      ((1 / (r.factorial : ℝ)) *
          iteratedDeriv r
            (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x -
        degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x) := by
  let fAux : ℝ → ℝ → ℕ × ℕ → ℝ := fun mu y q ↦
    if q.1 + 1 ≤ q.2 then
      degenerateDescFactorial mu ((q.1 + 1 : ℕ) : ℝ) p *
        (((q.2 + 1 + r).choose r : ℝ) * y ^ (q.2 + 1))
    else 0
  have hcol : ∀ (mu y : ℝ) (n : ℕ),
      HasSum (fun k : ℕ ↦ fAux mu y (k, n))
        (fallingFactorialSum mu p n * (((n + 1 + r).choose r : ℝ) * y ^ (n + 1))) := by
    intro mu y n
    have hfin : ∀ k ∉ Finset.range n, fAux mu y (k, n) = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [fAux]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    refine (hasSum_sum_of_ne_finset_zero hfin).trans_eq (congrArg nhds ?_)
    rw [← sum_range_degenerateDescFactorial_succ mu p n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k + 1 ≤ n := Finset.mem_range.mp hk
    dsimp only [fAux]
    split_ifs
    rfl
  have hrow : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ fAux lam x (k, n))
        (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
          (1 / (1 - x) ^ (r + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((r + j).choose j : ℝ) * x ^ j)) := by
    intro k
    have htail :
        HasSum
          (fun m : ℕ ↦
            degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
              (((m + (k + 2) + r).choose (m + (k + 2)) : ℝ) * x ^ (m + (k + 2))))
          (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
            (1 / (1 - x) ^ (r + 1) -
              ∑ j ∈ Finset.range ((k + 1) + 1), ((r + j).choose j : ℝ) * x ^ j)) := by
      have hb := (hasSum_nat_add_iff' (k + 2)).mpr (Real.hasSum_choose_add_mul_pow r hx)
      have hb' :
          HasSum (fun m : ℕ ↦ ((m + (k + 2) + r).choose (m + (k + 2)) : ℝ) * x ^ (m + (k + 2)))
            (1 / (1 - x) ^ (r + 1) -
              ∑ j ∈ Finset.range ((k + 1) + 1), ((r + j).choose j : ℝ) * x ^ j) := by
        refine hb.trans_eq (congrArg nhds ?_)
        rw [one_div, ← inv_pow]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm j r]
      exact hb'.mul_left (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p)
    have hlow : ∑ s ∈ Finset.range (k + 1), fAux lam x (k, s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hslt : s < k + 1 := Finset.mem_range.mp hs
        dsimp only [fAux]
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    refine (hasSum_nat_add_iff' (k + 1)).mp ?_
    rw [hlow, sub_zero]
    refine htail.congr_fun fun m ↦ ?_
    dsimp only [fAux]
    split_ifs with h
    · rw [show m + (k + 1) + 1 = m + (k + 2) by omega, Nat.choose_symm_add]
    · exact absurd (by omega : k + 1 ≤ m + (k + 1)) h
  have habs_x : |(|x|)| < 1 := by simpa only [abs_abs] using hx
  let gSwap : ℕ × ℕ → ℝ := fun q ↦ fAux (-|lam|) |x| (q.2, q.1)
  have hg_nonneg : 0 ≤ gSwap := fun q ↦ by
    dsimp only [gSwap, fAux]
    split_ifs
    · exact mul_nonneg
        (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) q.2 p)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg x) _))
    · exact le_rfl
  have hg_outer :=
    (hasSum_fallingFactorialSum_pred_mul_choose_pow r hp (-|lam|) habs_x).congr_fun fun n ↦
      (hcol (-|lam|) |x| n).tsum_eq
  have hg_sum : Summable (fAux (-|lam|) |x|) :=
    ((summable_prod_of_nonneg hg_nonneg).mpr
      ⟨fun n ↦ (hcol (-|lam|) |x| n).summable, hg_outer.summable⟩).prod_symm
  have hf_bound : ∀ q : ℕ × ℕ, ‖fAux lam x q‖ ≤ fAux (-|lam|) |x| q := fun q ↦ by
    dsimp only [fAux]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow]
      exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_le lam q.1 p)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg x) _))
    · simp
  have hf_sum : Summable (fAux lam x) := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col_outer := hasSum_fallingFactorialSum_pred_mul_choose_pow r hp lam hx
  have houter : HasSum (fun k : ℕ ↦ ∑' n : ℕ, fAux lam x (k, n))
      (∑' k : ℕ, ∑' n : ℕ, fAux lam x (k, n)) :=
    hf_sum.prod.hasSum
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, fAux lam x (k, n)) = ∑' n : ℕ, ∑' k : ℕ, fAux lam x (k, n) :=
    (hf_sum.tsum_comm (f := fun k n ↦ fAux lam x (k, n))).symm
  have hsum_col :
      (∑' n : ℕ, ∑' k : ℕ, fAux lam x (k, n)) =
        (1 / (r.factorial : ℝ)) *
            iteratedDeriv r
              (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x -
          degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x := by
    simp_rw [(hcol lam x _).tsum_eq]
    exact hf_col_outer.tsum_eq
  rw [hcomm, hsum_col] at houter
  exact houter.congr_fun fun k ↦ (hrow k).tsum_eq.symm

/-- Differential equation and infinite-series identity (`tsum` form) for degenerate Fubini
polynomials on $|x| < 1$ for $p \ge 1$. -/
theorem degenerateFubini_diff_eq_tsum (r : ℕ) {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    (1 / (r.factorial : ℝ)) *
        iteratedDeriv r
          (fun y : ℝ ↦ y ^ r / (1 - y) ^ 2 * degenerateFubiniPoly lam (y / (1 - y)) p) x -
      degEulerDerivOp lam p (fun y : ℝ ↦ (1 / (1 - y)) ^ (r + 1)) x =
      ∑' k : ℕ,
        degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
          (1 / (1 - x) ^ (r + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((r + j).choose j : ℝ) * x ^ j) :=
  (hasSum_degenerateFubini_diff_eq r hp lam hx).tsum_eq.symm

end DifferentialEquation

/-! ### 5. Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete intended-domain evaluation witness at $(p, r, \lambda, x) = (2, 1, 1/3, 1/2)$
(`1 ≤ p`, `λ ≠ 0`, `λ ≠ 1`, `x ≠ 0`, `|x| < 1`, `|λ x| < 1`) together with sharpness counterexamples
at $p = 0$ and $x = 1$. -/
theorem exists_fubiniIdentities_witness :
    (1 ≤ (2 : ℕ) ∧ (1 / 3 : ℝ) ≠ 0 ∧ (1 / 3 : ℝ) ≠ 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      |(1 / 2 : ℝ)| < 1 ∧ |(1 / 3 : ℝ) * (1 / 2 : ℝ)| < 1) ∧
    degEulerDerivOp (1 / 3) 2 (fun y : ℝ ↦ 1 / (1 - y)) (1 / 2) = 16 / 3 ∧
    (∑' n : ℕ, degenerateDescFactorial (1 / 3) (n : ℝ) 2 * (1 / 2 : ℝ) ^ n) = 16 / 3 ∧
    (∑' n : ℕ, fallingFactorialSum (1 / 3) 2 (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) = 32 / 3 ∧
    (∑' n : ℕ,
        degenerateDescFactorial (1 / 3) ((n + 1 : ℕ) : ℝ) 2 *
          (1 / (1 - (1 / 2 : ℝ)) - ∑ l ∈ Finset.range ((n + 1) + 1), (1 / 2 : ℝ) ^ l)) =
      16 / 3 ∧
    degEulerDerivOp (1 / 3) 2 (fun y : ℝ ↦ (1 / (1 - y)) ^ (1 + 1)) (1 / 2) = 88 / 3 ∧
    (∑' n : ℕ,
        ((n + 1).choose n : ℝ) * degenerateDescFactorial (1 / 3) (n : ℝ) 2 * (1 / 2 : ℝ) ^ n) =
      88 / 3 ∧
    (∑' k : ℕ,
        degenerateDescFactorial (1 / 3) ((k + 1 : ℕ) : ℝ) 2 *
          (1 / (1 - (1 / 2 : ℝ)) ^ (1 + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((1 + j).choose j : ℝ) * (1 / 2 : ℝ) ^ j)) =
      40 ∧
    (∑' n : ℕ, fallingFactorialSum (1 / 3) 0 (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) ≠
      1 / (1 - (1 / 2 : ℝ)) ^ 2 *
        degenerateFubiniPoly (1 / 3) ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) 0 ∧
    ((1 / ((0 : ℕ).factorial : ℝ)) *
        iteratedDeriv 0
          (fun y : ℝ ↦ y ^ 0 / (1 - y) ^ 2 * degenerateFubiniPoly (1 / 3) (y / (1 - y)) 0)
          (1 / 2) -
      degEulerDerivOp (1 / 3) 0 (fun y : ℝ ↦ (1 / (1 - y)) ^ (0 + 1)) (1 / 2)) ≠
      (∑' k : ℕ,
        degenerateDescFactorial (1 / 3) ((k + 1 : ℕ) : ℝ) 0 *
          (1 / (1 - (1 / 2 : ℝ)) ^ (0 + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((0 + j).choose j : ℝ) * (1 / 2 : ℝ) ^ j)) ∧
    ¬ HasSum (fun n : ℕ ↦ degenerateDescFactorial (1 / 3) (n : ℝ) 1 * (1 : ℝ) ^ n)
        (1 / (1 - (1 : ℝ)) * degenerateFubiniPoly (1 / 3) ((1 : ℝ) / (1 - (1 : ℝ))) 1) := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hx1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hp2 : 1 ≤ (2 : ℕ) := by decide
  have hs21 : degenerateStirlingSecond (1 / 3 : ℝ) 2 1 = 2 / 3 := by
    have hrec := degenerateStirlingSecond_succ_succ (1 / 3 : ℝ) 1 0
    simp only [Nat.reduceAdd, degenerateStirlingSecond_succ_zero, Nat.cast_zero, zero_add,
      Nat.cast_one, one_mul, degenerateStirlingSecond_self] at hrec
    norm_num at hrec
    exact hrec
  have hfub2 : degenerateFubiniPoly (1 / 3 : ℝ) 1 2 = 8 / 3 := by
    rw [degenerateFubiniPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hs21, degenerateStirlingSecond_succ_zero, degenerateStirlingSecond_self]
    norm_num [Nat.factorial]
  have hfubOrd2 : degenerateFubiniPolyOrder 2 (1 / 3 : ℝ) 1 2 = 22 / 3 := by
    rw [degenerateFubiniPolyOrder_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hs21, degenerateStirlingSecond_succ_zero, degenerateStirlingSecond_self]
    norm_num [Nat.factorial]
  have harg : (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  have ht8a := degEulerDerivOp_one_div_one_sub_eq_tsum_and_fubini (1 / 3) 2 hx
  have hv8a : 1 / (1 - (1 / 2 : ℝ)) *
      degenerateFubiniPoly (1 / 3) ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) 2 = 16 / 3 := by
    rw [harg, hfub2]; norm_num
  have ht8b :
      (∑' n : ℕ, fallingFactorialSum (1 / 3) 2 (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) = 32 / 3 := by
    rw [tsum_fallingFactorialSum_mul_pow hp2 (1 / 3) hx, harg, hfub2]; norm_num
  have hc9 :
      (∑' n : ℕ,
        degenerateDescFactorial (1 / 3) ((n + 1 : ℕ) : ℝ) 2 *
          (1 / (1 - (1 / 2 : ℝ)) - ∑ l ∈ Finset.range ((n + 1) + 1), (1 / 2 : ℝ) ^ l)) =
        16 / 3 := by
    rw [tsum_degenerateDescFactorial_mul_inv_one_sub_sub_geom hp2 (1 / 3) hx, harg, hfub2]
    norm_num
  have ht11 := degEulerDerivOp_inv_one_sub_pow_eq_tsum_and_pochhammerDerivOp (1 / 3) 2 1 hx
  have hv11 :
      (1 / (1 - (1 / 2 : ℝ))) ^ (1 + 1) *
        pochhammerDerivOp 1 (fun z : ℝ ↦ degenerateFubiniPoly (1 / 3) z 2)
          ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) = 88 / 3 := by
    rw [pochhammerDerivOp_degenerateFubiniPoly_eq_order, harg, hfubOrd2]; norm_num
  have heq44 :
      (1 / ((1 : ℕ).factorial : ℝ)) *
        iteratedDeriv 1
          (fun y : ℝ ↦ y ^ 1 / (1 - y) ^ 2 * degenerateFubiniPoly (1 / 3) (y / (1 - y)) 2)
          (1 / 2) = 208 / 3 := by
    have hfun :
        (fun y : ℝ ↦ y ^ 1 / (1 - y) ^ 2 * degenerateFubiniPoly (1 / 3) (y / (1 - y)) 2) =
          fun y : ℝ ↦
            (2 / 3 : ℝ) * ((1 - y)⁻¹ ^ 3 * y ^ 2) + 2 * ((1 - y)⁻¹ ^ 4 * y ^ 3) := by
      ext y
      rw [degenerateFubiniPoly_eq_sum_Icc (1 / 3) (y / (1 - y)) hp2,
        show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs21, degenerateStirlingSecond_self]
      simp only [Nat.factorial, div_eq_mul_inv, ← inv_pow, mul_pow]
      push_cast
      ring
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (fun y : ℝ ↦ (2 / 3 : ℝ) * ((1 - y)⁻¹ ^ 3 * y ^ 2))
        (1 / 2) :=
      contDiffAt_const.mul
        ((((contDiffAt_const.sub contDiffAt_id).inv (by norm_num)).pow 3).mul
          (contDiffAt_id.pow 2))
    have hcd2 : ContDiffAt ℝ (1 : ℕ) (fun y : ℝ ↦ (2 : ℝ) * ((1 - y)⁻¹ ^ 4 * y ^ 3)) (1 / 2) :=
      contDiffAt_const.mul
        ((((contDiffAt_const.sub contDiffAt_id).inv (by norm_num)).pow 4).mul
          (contDiffAt_id.pow 3))
    have hd1 := inv_factorial_mul_iteratedDeriv_monomial_div 1 1 hx1
    have hd2 := inv_factorial_mul_iteratedDeriv_monomial_div 1 2 hx1
    simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul] at hd1 hd2 ⊢
    rw [hfun, iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hd1, hd2, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have ht12 :
      (∑' k : ℕ,
        degenerateDescFactorial (1 / 3) ((k + 1 : ℕ) : ℝ) 2 *
          (1 / (1 - (1 / 2 : ℝ)) ^ (1 + 1) -
            ∑ j ∈ Finset.range ((k + 1) + 1), ((1 + j).choose j : ℝ) * (1 / 2 : ℝ) ^ j)) =
        40 := by
    rw [← degenerateFubini_diff_eq_tsum 1 hp2 (1 / 3) hx, heq44, ht11.1, ht11.2, hv11]
    norm_num
  have hp0_t8 :
      (∑' n : ℕ, fallingFactorialSum (1 / 3) 0 (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) ≠
        1 / (1 - (1 / 2 : ℝ)) ^ 2 *
          degenerateFubiniPoly (1 / 3) ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) 0 := by
    have hs0 :
        HasSum (fun n : ℕ ↦ fallingFactorialSum (1 / 3 : ℝ) 0 (n + 1) * (1 / 2 : ℝ) ^ (n + 1))
          2 := by
      have hm := (Real.hasSum_choose_add_mul_pow 1 hx).mul_left (1 / 2 : ℝ)
      refine (hm.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by norm_num))
      rw [Nat.choose_symm_add, Nat.choose_one_right]
      simp only [fallingFactorialSum_zero_deg, Nat.cast_add, Nat.cast_one, pow_succ']
      ring
    rw [hs0.tsum_eq, degenerateFubiniPoly_zero]
    norm_num
  have hp0_t12 :
      ((1 / ((0 : ℕ).factorial : ℝ)) *
          iteratedDeriv 0
            (fun y : ℝ ↦ y ^ 0 / (1 - y) ^ 2 * degenerateFubiniPoly (1 / 3) (y / (1 - y)) 0)
            (1 / 2) -
        degEulerDerivOp (1 / 3) 0 (fun y : ℝ ↦ (1 / (1 - y)) ^ (0 + 1)) (1 / 2)) ≠
        (∑' k : ℕ,
          degenerateDescFactorial (1 / 3) ((k + 1 : ℕ) : ℝ) 0 *
            (1 / (1 - (1 / 2 : ℝ)) ^ (0 + 1) -
              ∑ j ∈ Finset.range ((k + 1) + 1), ((0 + j).choose j : ℝ) * (1 / 2 : ℝ) ^ j)) := by
    have hgeom :
        HasSum
          (fun k : ℕ ↦
            degenerateDescFactorial (1 / 3 : ℝ) ((k + 1 : ℕ) : ℝ) 0 *
              (1 / (1 - (1 / 2 : ℝ)) ^ (0 + 1) -
                ∑ j ∈ Finset.range ((k + 1) + 1), ((0 + j).choose j : ℝ) * (1 / 2 : ℝ) ^ j))
          1 := by
      have hg := (Real.hasSum_choose_add_mul_pow 0 hx).mul_left (1 / 2 : ℝ)
      refine (hg.congr_fun fun k ↦ ?_).trans_eq (congrArg nhds (by norm_num))
      simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul,
        degenerateDescFactorial_zero, zero_add, pow_one]
      rw [one_div_one_sub_sub_geom_sum hx1 (k + 1), show (k + 1) + 1 = k + 2 from rfl, pow_succ']
      ring
    rw [hgeom.tsum_eq]
    simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, one_mul,
      iteratedDeriv_zero, pow_zero, degenerateFubiniPoly_zero, mul_one, degEulerDerivOp_zero,
      zero_add, pow_one]
    norm_num
  have hx1_sharp :
      ¬ HasSum (fun n : ℕ ↦ degenerateDescFactorial (1 / 3) (n : ℝ) 1 * (1 : ℝ) ^ n)
          (1 / (1 - (1 : ℝ)) * degenerateFubiniPoly (1 / 3) ((1 : ℝ) / (1 - (1 : ℝ))) 1) := by
    intro hs
    have ht := hs.summable.tendsto_atTop_zero
    have hge : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simp only [degenerateDescFactorial_one, one_pow, mul_one]
        exact_mod_cast hn⟩)
    norm_num at hge
  refine ⟨⟨hp2, by norm_num, by norm_num, by norm_num, hx, by norm_num⟩,
    ht8a.1.trans (ht8a.2.trans hv8a), ht8a.2.trans hv8a, ht8b, hc9,
    ht11.1.trans (ht11.2.trans hv11), ht11.2.trans hv11, ht12, hp0_t8, hp0_t12, hx1_sharp⟩

end Witnesses

end Papers.arxiv_2203_00217
