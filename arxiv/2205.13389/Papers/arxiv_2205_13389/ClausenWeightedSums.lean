module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran, "New
   Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions",
   arXiv:2205.13389, https://arxiv.org/abs/2205.13389. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13389.ClausenSummation

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Weighted Clausen Summation Identities (Lemma 1.11)

This module formalizes the four weighted unit-argument Clausen summation identities of Lemma
1.11 from Section 1 of K. Chandrasekran and D. J. Prabhakaran, *New Hohlov Type
Integral Operator involving Clausen's Hypergeometric Functions* (`arXiv:2205.13389`) under
standard Lean axioms:

- Part (1): `summable_realClausenUnitCoeff_mul_succ`, `tsum_realClausenUnitCoeff_mul_succ`.
- Part (2): `summable_realClausenUnitCoeff_mul_succ_sq`, `tsum_realClausenUnitCoeff_mul_succ_sq`.
- Part (3): `summable_realClausenUnitCoeff_mul_succ_cube`,
  `tsum_realClausenUnitCoeff_mul_succ_cube`.
- Part (4): `summable_realClausenUnitCoeff_div_succ`,
  `tsum_realClausenUnitCoeff_div_succ_poleFree`, `tsum_realClausenUnitCoeff_div_succ`.

## Source correspondence

In `main.tex` (Section 1, lines 234–377):
- Lines 234–377 (`\label{ch3lem1eq1}`, Lemma 1.11(1)–(4)):
  `summable_realClausenUnitCoeff_mul_succ`, `tsum_realClausenUnitCoeff_mul_succ`,
  `summable_realClausenUnitCoeff_mul_succ_sq`, `tsum_realClausenUnitCoeff_mul_succ_sq`,
  `summable_realClausenUnitCoeff_mul_succ_cube`, `tsum_realClausenUnitCoeff_mul_succ_cube`,
  `summable_realClausenUnitCoeff_div_succ`, `tsum_realClausenUnitCoeff_div_succ_poleFree`,
  `tsum_realClausenUnitCoeff_div_succ`.

## Formalization Notes

None (in Part (4), the paper implicitly excludes the removable pole `c = a + b` when splitting
`Γ(c - a - b + 1)` as `(c - a - b) Γ(c - a - b)`, which is separated cleanly between
`tsum_realClausenUnitCoeff_div_succ_poleFree` and `tsum_realClausenUnitCoeff_div_succ`).
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2205_13389

/-! ### 1. Weighted Clausen Summation Identities (Parts (1)–(3)) -/

private lemma ascPochhammer_eval_add_real (x : ℝ) (m k : ℕ) :
    (ascPochhammer ℝ (m + k)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ k).eval (x + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma realClausenUnitCoeff_shift_one {a b c : ℝ} (hc : 0 < c) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 1) =
      (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
        realClausenUnitCoeff (a + 1) (b + 2) (c + 2) m := by
  have hpc_m1 : (ascPochhammer ℝ (2 * (m + 1))).eval c ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos hc (2 * (m + 1))).ne'
  have hpc_m : (ascPochhammer ℝ (2 * m)).eval (c + 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) (2 * m)).ne'
  have hpc_2 : (ascPochhammer ℝ 2).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc 2).ne'
  have hfac : (((m + 1).factorial : ℝ)) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hrat1 := clausen_pochhammer_ratio b c (m + 1) hpc_m1
  have hrat2 := clausen_pochhammer_ratio (b + 2) (c + 2) m hpc_m
  have ha1 : (ascPochhammer ℝ (m + 1)).eval a = a * (ascPochhammer ℝ m).eval (a + 1) := by
    rw [show m + 1 = 1 + m by omega, ascPochhammer_eval_add_real]; simp
  have hb2 : (ascPochhammer ℝ (2 * (m + 1))).eval b =
      (ascPochhammer ℝ 2).eval b * (ascPochhammer ℝ (2 * m)).eval (b + 2) := by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, ascPochhammer_eval_add_real]; simp
  have hc2 : (ascPochhammer ℝ (2 * (m + 1))).eval c =
      (ascPochhammer ℝ 2).eval c * (ascPochhammer ℝ (2 * m)).eval (c + 2) := by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, ascPochhammer_eval_add_real]; simp
  rw [realClausenUnitCoeff_def, realClausenUnitCoeff_def]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hden1 : (ascPochhammer ℝ (m + 1)).eval (c / 2) *
      (ascPochhammer ℝ (m + 1)).eval ((c + 1) / 2) ≠ 0 := by
    intro h0
    have hc_dup := ascPochhammer_two_mul c (m + 1)
    rw [mul_assoc, h0, mul_zero] at hc_dup
    exact hpc_m1 hc_dup
  have hden2 : (ascPochhammer ℝ m).eval ((c + 2) / 2) *
      (ascPochhammer ℝ m).eval (((c + 2) + 1) / 2) ≠ 0 := by
    intro h0
    have hc_dup := ascPochhammer_two_mul (c + 2) m
    rw [mul_assoc, h0, mul_zero] at hc_dup
    exact hpc_m hc_dup
  calc ((m + 1 : ℕ) : ℝ) *
        (((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (b / 2) *
            (ascPochhammer ℝ (m + 1)).eval ((b + 1) / 2)) /
          ((ascPochhammer ℝ (m + 1)).eval (c / 2) *
            (ascPochhammer ℝ (m + 1)).eval ((c + 1) / 2) * ((m + 1).factorial : ℝ)))
      = ((ascPochhammer ℝ (m + 1)).eval a / (m.factorial : ℝ)) *
          (((ascPochhammer ℝ (m + 1)).eval (b / 2) *
              (ascPochhammer ℝ (m + 1)).eval ((b + 1) / 2)) /
            ((ascPochhammer ℝ (m + 1)).eval (c / 2) *
              (ascPochhammer ℝ (m + 1)).eval ((c + 1) / 2))) := by
        rw [hfac]; field_simp [hm1_ne, hm_fac_ne, hden1]
    _ = ((a * (ascPochhammer ℝ m).eval (a + 1)) / (m.factorial : ℝ)) *
          (((ascPochhammer ℝ 2).eval b * (ascPochhammer ℝ (2 * m)).eval (b + 2)) /
            ((ascPochhammer ℝ 2).eval c * (ascPochhammer ℝ (2 * m)).eval (c + 2))) := by
        rw [hrat1, ha1, hb2, hc2]
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((ascPochhammer ℝ m).eval (a + 1) / (m.factorial : ℝ)) *
            ((ascPochhammer ℝ (2 * m)).eval (b + 2) / (ascPochhammer ℝ (2 * m)).eval (c + 2))) := by
        field_simp [hm_fac_ne, hpc_2, hpc_m]
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((ascPochhammer ℝ m).eval (a + 1) * (ascPochhammer ℝ m).eval ((b + 2) / 2) *
              (ascPochhammer ℝ m).eval (((b + 2) + 1) / 2)) /
            ((ascPochhammer ℝ m).eval ((c + 2) / 2) *
              (ascPochhammer ℝ m).eval (((c + 2) + 1) / 2) * (m.factorial : ℝ))) := by
        rw [← hrat2]; field_simp [hm_fac_ne, hden2]

private lemma realClausenUnitCoeff_shift_two {a b c : ℝ} (hc : 0 < c) (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 2) =
      ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b / (ascPochhammer ℝ 4).eval c) *
        realClausenUnitCoeff (a + 2) (b + 4) (c + 4) m := by
  have h1 := realClausenUnitCoeff_shift_one (a := a) (b := b) hc (m + 1)
  have h2 := realClausenUnitCoeff_shift_one (a := a + 1) (b := b + 2) (c := c + 2) (by linarith) m
  have ha2 : (ascPochhammer ℝ 2).eval a = a * (a + 1) := by
    rw [ascPochhammer_succ_eval]; simp
  have hb4 : (ascPochhammer ℝ 4).eval b =
      (ascPochhammer ℝ 2).eval b * (ascPochhammer ℝ 2).eval (b + 2) := by
    simpa using ascPochhammer_eval_add_real b 2 2
  have hc4 : (ascPochhammer ℝ 4).eval c =
      (ascPochhammer ℝ 2).eval c * (ascPochhammer ℝ 2).eval (c + 2) := by
    simpa using ascPochhammer_eval_add_real c 2 2
  have hc2_ne : (ascPochhammer ℝ 2).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc 2).ne'
  have hc22_ne : (ascPochhammer ℝ 2).eval (c + 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) 2).ne'
  calc ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 2)
      = ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * realClausenUnitCoeff a b c ((m + 1) + 1)) := by
        ring
    _ = ((m + 1 : ℕ) : ℝ) * ((a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          realClausenUnitCoeff (a + 1) (b + 2) (c + 2) (m + 1)) := by rw [h1]
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff (a + 1) (b + 2) (c + 2) (m + 1)) := by ring
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((a + 1) * (ascPochhammer ℝ 2).eval (b + 2) / (ascPochhammer ℝ 2).eval (c + 2)) *
            realClausenUnitCoeff (a + 1 + 1) (b + 2 + 2) (c + 2 + 2) m) := by rw [h2]
    _ = ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b / (ascPochhammer ℝ 4).eval c) *
          realClausenUnitCoeff (a + 2) (b + 4) (c + 4) m := by
        rw [ha2, hb4, hc4, show a + 1 + 1 = a + 2 by ring, show b + 2 + 2 = b + 4 by ring,
          show c + 2 + 2 = c + 4 by ring]
        field_simp [hc2_ne, hc22_ne]

private lemma realClausenUnitCoeff_shift_three {a b c : ℝ} (hc : 0 < c) (m : ℕ) :
    ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        realClausenUnitCoeff a b c (m + 3) =
      ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
        realClausenUnitCoeff (a + 3) (b + 6) (c + 6) m := by
  have h1 := realClausenUnitCoeff_shift_one (a := a) (b := b) hc (m + 2)
  have h2 := realClausenUnitCoeff_shift_two (a := a + 1) (b := b + 2) (c := c + 2) (by linarith) m
  have ha3 : (ascPochhammer ℝ 3).eval a = a * (ascPochhammer ℝ 2).eval (a + 1) := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, ascPochhammer_eval_add_real]; simp
  have hb6 : (ascPochhammer ℝ 6).eval b =
      (ascPochhammer ℝ 2).eval b * (ascPochhammer ℝ 4).eval (b + 2) := by
    simpa using ascPochhammer_eval_add_real b 2 4
  have hc6 : (ascPochhammer ℝ 6).eval c =
      (ascPochhammer ℝ 2).eval c * (ascPochhammer ℝ 4).eval (c + 2) := by
    simpa using ascPochhammer_eval_add_real c 2 4
  have hc2_ne : (ascPochhammer ℝ 2).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc 2).ne'
  have hc4_ne : (ascPochhammer ℝ 4).eval (c + 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) 4).ne'
  calc ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          realClausenUnitCoeff a b c (m + 3)
      = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (((m + 3 : ℕ) : ℝ) * realClausenUnitCoeff a b c ((m + 2) + 1)) := by ring
    _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ((a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
            realClausenUnitCoeff (a + 1) (b + 2) (c + 2) (m + 2)) := by rw [h1]
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
            realClausenUnitCoeff (a + 1) (b + 2) (c + 2) (m + 2)) := by ring
    _ = (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          (((ascPochhammer ℝ 2).eval (a + 1) * (ascPochhammer ℝ 4).eval (b + 2) /
              (ascPochhammer ℝ 4).eval (c + 2)) *
            realClausenUnitCoeff (a + 1 + 2) (b + 2 + 4) (c + 2 + 4) m) := by rw [h2]
    _ = ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
          realClausenUnitCoeff (a + 3) (b + 6) (c + 6) m := by
        rw [ha3, hb6, hc6, show a + 1 + 2 = a + 3 by ring, show b + 2 + 4 = b + 6 by ring,
          show c + 2 + 4 = c + 6 by ring]
        field_simp [hc2_ne, hc4_ne]

private lemma gamma_add_natCast_eq_ascPochhammer_mul {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0)
    (n : ℕ) : Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hx k), ih, ascPochhammer_succ_eval]
    ring

private lemma summable_realClausenUnitCoeff_pos {a b c : ℝ} (hc : 0 < c) (hcab : a + b < c) :
    Summable (realClausenUnitCoeff a b c) :=
  summable_realClausenUnitCoeff
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)

/-- Summability of `n ↦ (n + 1) * realClausenUnitCoeff a b c n` when `0 < a`, `0 < b`, and
`a + b + 1 < c`. -/
theorem summable_realClausenUnitCoeff_mul_succ {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 1 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 1)) =
        fun m : ℕ ↦ (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          realClausenUnitCoeff (a + 1) (b + 2) (c + 2) m :=
      funext (realClausenUnitCoeff_shift_one (by linarith))
    rw [hshift]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h0 : Summable (realClausenUnitCoeff a b c) :=
    summable_realClausenUnitCoeff_pos (by linarith) (by linarith)
  exact (h1.add h0).congr fun n ↦ by ring

/-- Weighted Clausen summation identity of weight `n + 1`. -/
theorem tsum_realClausenUnitCoeff_mul_succ {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 1 < c) :
    (∑' n : ℕ, ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ((a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) := by
  have hc_pos : 0 < c := by linarith
  have h1_sum : Summable (fun n : ℕ ↦ (n : ℝ) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 1]
    rw [show (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 1)) =
        fun m : ℕ ↦ (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          realClausenUnitCoeff (a + 1) (b + 2) (c + 2) m from
      funext (realClausenUnitCoeff_shift_one hc_pos)]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h0_sum : Summable (realClausenUnitCoeff a b c) :=
    summable_realClausenUnitCoeff_pos hc_pos (by linarith)
  have hsplit : (∑' n : ℕ, ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) =
      (∑' n : ℕ, (n : ℝ) * realClausenUnitCoeff a b c n) +
        ∑' n : ℕ, realClausenUnitCoeff a b c n := by
    rw [← h1_sum.tsum_add h0_sum]
    exact tsum_congr fun n ↦ by ring
  have h1_val : (∑' n : ℕ, (n : ℝ) * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ((a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
          realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1)) := by
    have hshift0 := h1_sum.tsum_eq_zero_add
    rw [hshift0]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [show (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * realClausenUnitCoeff a b c (m + 1)) =
        fun m : ℕ ↦ (a * (ascPochhammer ℝ 2).eval b / (ascPochhammer ℝ 2).eval c) *
          realClausenUnitCoeff (a + 1) (b + 2) (c + 2) m from
      funext (realClausenUnitCoeff_shift_one hc_pos),
      tsum_mul_left,
      tsum_realClausenUnitCoeff (a := a + 1) (b := b + 2) (c := c + 2)
        (by linarith) (by linarith) (by linarith) (by linarith)]
    have hGc2 : Real.Gamma (c + 2) = (ascPochhammer ℝ 2).eval c * Real.Gamma c :=
      gamma_add_natCast_eq_ascPochhammer_mul (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 2
    have hGca1 : Real.Gamma (c + 2 - (a + 1)) = (c - a) * Real.Gamma (c - a) := by
      rw [show c + 2 - (a + 1) = (c - a) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hGcb1 : Real.Gamma (c + 2 - (b + 2)) = Real.Gamma (c - b) := by congr 1; ring
    have hGcab1 : Real.Gamma (c - a - b) = (c - a - b - 1) * Real.Gamma (c - a - b - 1) := by
      calc Real.Gamma (c - a - b) = Real.Gamma ((c - a - b - 1) + 1) := by congr 1; ring
        _ = (c - a - b - 1) * Real.Gamma (c - a - b - 1) := Real.Gamma_add_one (by linarith)
    have hGcab1' : Real.Gamma (c + 2 - (a + 1) - (b + 2)) = Real.Gamma (c - a - b - 1) := by
      congr 1; ring
    have hca_eq : c + 2 - (a + 1) = c - a + 1 := by ring
    have hpc2_ne : (ascPochhammer ℝ 2).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc_pos 2).ne'
    have hca_ne : c - a ≠ 0 := by linarith
    have hcab1_ne : c - a - b - 1 ≠ 0 := by linarith
    have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hGc2, hGca1, hGcb1, hGcab1', hca_eq]
    rw [hGcab1]
    field_simp [hpc2_ne, hca_ne, hcab1_ne, hGca_ne, hGcb_ne]
  have h0_val := tsum_realClausenUnitCoeff (a := a) (b := b) (c := c) hc_pos
    (by linarith) (by linarith) (by linarith)
  rw [hsplit, h1_val, h0_val]
  ring

/-- Summability of `n ↦ (n + 1) ^ 2 * realClausenUnitCoeff a b c n` when `0 < a`, `0 < b`, and
`a + b + 2 < c`. -/
theorem summable_realClausenUnitCoeff_mul_succ_sq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 2 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c n) := by
  have hc_pos : 0 < c := by linarith
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 2]
    rw [show (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (m + 2)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
            (ascPochhammer ℝ 4).eval c) *
          realClausenUnitCoeff (a + 2) (b + 4) (c + 4) m from funext fun m ↦ by
      rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_two hc_pos m]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) :=
    summable_realClausenUnitCoeff_mul_succ ha hb (by linarith)
  have h0 : Summable (realClausenUnitCoeff a b c) :=
    summable_realClausenUnitCoeff_pos hc_pos (by linarith)
  exact (h2.add ((h1.mul_left 3).sub (h0.mul_left 2))).congr fun n ↦ by ring

/-- Weighted Clausen summation identity of weight `(n + 1) ^ 2`. -/
theorem tsum_realClausenUnitCoeff_mul_succ_sq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 2 < c) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
              ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
            realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1) +
          3 * (a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) := by
  have hc_pos : 0 < c := by linarith
  have h2_sum :
      Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 2]
    rw [show (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (m + 2)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
            (ascPochhammer ℝ 4).eval c) *
          realClausenUnitCoeff (a + 2) (b + 4) (c + 4) m from funext fun m ↦ by
      rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_two hc_pos m]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h1_sum := summable_realClausenUnitCoeff_mul_succ ha hb (by linarith : a + b + 1 < c)
  have h0_sum := summable_realClausenUnitCoeff_pos (a := a) (b := b) hc_pos (by linarith)
  have hsplit : (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c n) =
      (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * realClausenUnitCoeff a b c n) +
        (3 * (∑' n : ℕ, ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) -
        2 * (∑' n : ℕ, realClausenUnitCoeff a b c n)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (h1_sum.mul_left 3).tsum_sub (h0_sum.mul_left 2),
      ← h2_sum.tsum_add ((h1_sum.mul_left 3).sub (h0_sum.mul_left 2))]
    exact tsum_congr fun n ↦ by ring
  have h2_val : (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
            ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
          realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1)) := by
    have hshift2 : (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * realClausenUnitCoeff a b c n) =
        ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (m + 2) := by
      have s1 := h2_sum.tsum_eq_zero_add
      have h2_sum1 := h2_sum.comp_injective (add_left_injective 1)
      rw [s1, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      trans ∑' x : ℕ, ((x + 1 : ℕ) : ℝ) * (((x + 1 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (x + 1)
      · exact tsum_congr fun x ↦ by push_cast; rfl
      have h0' : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (0 + 1)) = 0 := by norm_num
      have hadd := h2_sum1.tsum_eq_zero_add
      dsimp [Function.comp_def] at hadd
      rw [hadd, h0', zero_add]
    rw [hshift2]
    rw [show (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
          realClausenUnitCoeff a b c (m + 2)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
            (ascPochhammer ℝ 4).eval c) *
          realClausenUnitCoeff (a + 2) (b + 4) (c + 4) m from funext fun m ↦ by
      rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_two hc_pos m,
      tsum_mul_left,
      tsum_realClausenUnitCoeff (a := a + 2) (b := b + 4) (c := c + 4)
        (by linarith) (by linarith) (by linarith) (by linarith)]
    have hGc4 : Real.Gamma (c + 4) = (ascPochhammer ℝ 4).eval c * Real.Gamma c :=
      gamma_add_natCast_eq_ascPochhammer_mul (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 4
    have hGca2 : Real.Gamma (c + 4 - (a + 2)) =
        (ascPochhammer ℝ 2).eval (c - a) * Real.Gamma (c - a) := by
      calc Real.Gamma (c + 4 - (a + 2)) = Real.Gamma ((c - a) + (2 : ℕ)) := by
            congr 1; push_cast; ring
        _ = (ascPochhammer ℝ 2).eval (c - a) * Real.Gamma (c - a) :=
            gamma_add_natCast_eq_ascPochhammer_mul
              (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 2
    have hGcb2 : Real.Gamma (c + 4 - (b + 4)) = Real.Gamma (c - b) := by congr 1; ring
    have hGcab2 : Real.Gamma (c - a - b) =
        (ascPochhammer ℝ 2).eval (c - a - b - 2) * Real.Gamma (c - a - b - 2) := by
      calc Real.Gamma (c - a - b) = Real.Gamma ((c - a - b - 2) + (2 : ℕ)) := by
            congr 1; push_cast; ring
        _ = (ascPochhammer ℝ 2).eval (c - a - b - 2) * Real.Gamma (c - a - b - 2) :=
            gamma_add_natCast_eq_ascPochhammer_mul
              (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 2
    have hGcab2' : Real.Gamma (c + 4 - (a + 2) - (b + 4)) = Real.Gamma (c - a - b - 2) := by
      congr 1; ring
    have hca2_eq : c + 4 - (a + 2) = c - a + 2 := by ring
    have hpc4_ne : (ascPochhammer ℝ 4).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc_pos 4).ne'
    have hca2_ne : (ascPochhammer ℝ 2).eval (c - a) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith : 0 < c - a) 2).ne'
    have hcab2_ne : (ascPochhammer ℝ 2).eval (c - a - b - 2) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith : 0 < c - a - b - 2) 2).ne'
    have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hGc4, hGca2, hGcb2, hGcab2', hca2_eq]
    rw [hGcab2]
    field_simp [hpc4_ne, hca2_ne, hcab2_ne, hGca_ne, hGcb_ne]
  have h1_val := tsum_realClausenUnitCoeff_mul_succ ha hb (by linarith : a + b + 1 < c)
  have h0_val := tsum_realClausenUnitCoeff (a := a) (b := b) (c := c) hc_pos
    (by linarith) (by linarith) (by linarith)
  rw [hsplit, h2_val, h1_val, h0_val]
  ring

/-- Summability of `n ↦ (n + 1) ^ 3 * realClausenUnitCoeff a b c n` when `0 < a`, `0 < b`, and
`a + b + 3 < c`. -/
theorem summable_realClausenUnitCoeff_mul_succ_cube {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 3 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * realClausenUnitCoeff a b c n) := by
  have hc_pos : 0 < c := by linarith
  have h3 : Summable (fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 3]
    rw [show (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) *
          (((m + 3 : ℕ) : ℝ) - 2) * realClausenUnitCoeff a b c (m + 3)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
            (ascPochhammer ℝ 6).eval c) *
          realClausenUnitCoeff (a + 3) (b + 6) (c + 6) m from funext fun m ↦ by
      rw [show ((m + 3 : ℕ) : ℝ) - 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
        show ((m + 3 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_three hc_pos m]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h2 := summable_realClausenUnitCoeff_mul_succ_sq ha hb (by linarith : a + b + 2 < c)
  have h1 := summable_realClausenUnitCoeff_mul_succ ha hb (by linarith : a + b + 1 < c)
  have h0 := summable_realClausenUnitCoeff_pos (a := a) (b := b) hc_pos (by linarith)
  exact ((h3.add (h2.mul_left 6)).sub ((h1.mul_left 11).sub (h0.mul_left 6))).congr fun n ↦ by ring

/-- Weighted Clausen summation identity of weight `(n + 1) ^ 3`. -/
theorem tsum_realClausenUnitCoeff_mul_succ_cube {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 3 < c) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
              ((ascPochhammer ℝ 3).eval (c - a) * (ascPochhammer ℝ 3).eval (c - a - b - 3))) *
            realGaussHypergeomCont (a + 3) (b + 6) (c - a + 3) (-1) +
          6 * ((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
              ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
            realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1) +
          7 * (a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) := by
  have hc_pos : 0 < c := by linarith
  have h3_sum : Summable (fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * realClausenUnitCoeff a b c n) := by
    rw [← summable_nat_add_iff 3]
    rw [show (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) *
          (((m + 3 : ℕ) : ℝ) - 2) * realClausenUnitCoeff a b c (m + 3)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
            (ascPochhammer ℝ 6).eval c) *
          realClausenUnitCoeff (a + 3) (b + 6) (c + 6) m from funext fun m ↦ by
      rw [show ((m + 3 : ℕ) : ℝ) - 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
        show ((m + 3 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_three hc_pos m]
    exact (summable_realClausenUnitCoeff_pos (by linarith) (by linarith)).mul_left _
  have h2_sum := summable_realClausenUnitCoeff_mul_succ_sq ha hb (by linarith : a + b + 2 < c)
  have h1_sum := summable_realClausenUnitCoeff_mul_succ ha hb (by linarith : a + b + 1 < c)
  have h0_sum := summable_realClausenUnitCoeff_pos (a := a) (b := b) hc_pos (by linarith)
  have hsplit : (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * realClausenUnitCoeff a b c n) =
      (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * realClausenUnitCoeff a b c n) +
        6 * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c n) -
        (11 * (∑' n : ℕ, ((n : ℝ) + 1) * realClausenUnitCoeff a b c n) -
        6 * (∑' n : ℕ, realClausenUnitCoeff a b c n)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (h1_sum.mul_left 11).tsum_sub (h0_sum.mul_left 6),
      ← h3_sum.tsum_add (h2_sum.mul_left 6),
      ← (h3_sum.add (h2_sum.mul_left 6)).tsum_sub ((h1_sum.mul_left 11).sub (h0_sum.mul_left 6))]
    exact tsum_congr fun n ↦ by ring
  have h3_val : (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
            ((ascPochhammer ℝ 3).eval (c - a) * (ascPochhammer ℝ 3).eval (c - a - b - 3))) *
          realGaussHypergeomCont (a + 3) (b + 6) (c - a + 3) (-1)) := by
    have hshift3 :
        (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * realClausenUnitCoeff a b c n) =
        ∑' m : ℕ, ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) *
          (((m + 3 : ℕ) : ℝ) - 2) * realClausenUnitCoeff a b c (m + 3) := by
      have s1 := h3_sum.tsum_eq_zero_add
      have h3_sum1 := h3_sum.comp_injective (add_left_injective 1)
      have h3_sum2 := h3_sum1.comp_injective (add_left_injective 1)
      rw [s1, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_add]
      trans ∑' x : ℕ, ((x + 1 : ℕ) : ℝ) * (((x + 1 : ℕ) : ℝ) - 1) * (((x + 1 : ℕ) : ℝ) - 2) *
          realClausenUnitCoeff a b c (x + 1)
      · exact tsum_congr fun x ↦ by push_cast; rfl
      have h1' : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) *
          realClausenUnitCoeff a b c (0 + 1)) = 0 := by norm_num
      have hs2 := h3_sum1.tsum_eq_zero_add
      dsimp [Function.comp_def] at hs2
      rw [hs2, h1', zero_add]
      trans ∑' x : ℕ, ((x + 1 + 1 : ℕ) : ℝ) * (((x + 1 + 1 : ℕ) : ℝ) - 1) *
          (((x + 1 + 1 : ℕ) : ℝ) - 2) * realClausenUnitCoeff a b c (x + 1 + 1)
      · exact tsum_congr fun x ↦ by push_cast; ring_nf
      have hs3 := h3_sum2.tsum_eq_zero_add
      dsimp [Function.comp_def] at hs3
      rw [hs3, sub_self, mul_zero, zero_mul, zero_add]
    rw [hshift3]
    rw [show (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) *
          (((m + 3 : ℕ) : ℝ) - 2) * realClausenUnitCoeff a b c (m + 3)) =
        fun m : ℕ ↦ ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
            (ascPochhammer ℝ 6).eval c) *
          realClausenUnitCoeff (a + 3) (b + 6) (c + 6) m from funext fun m ↦ by
      rw [show ((m + 3 : ℕ) : ℝ) - 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
        show ((m + 3 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      exact realClausenUnitCoeff_shift_three hc_pos m,
      tsum_mul_left,
      tsum_realClausenUnitCoeff (a := a + 3) (b := b + 6) (c := c + 6)
        (by linarith) (by linarith) (by linarith) (by linarith)]
    have hGc6 : Real.Gamma (c + 6) = (ascPochhammer ℝ 6).eval c * Real.Gamma c :=
      gamma_add_natCast_eq_ascPochhammer_mul (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 6
    have hGca3 : Real.Gamma (c + 6 - (a + 3)) =
        (ascPochhammer ℝ 3).eval (c - a) * Real.Gamma (c - a) := by
      calc Real.Gamma (c + 6 - (a + 3)) = Real.Gamma ((c - a) + (3 : ℕ)) := by
            congr 1; push_cast; ring
        _ = (ascPochhammer ℝ 3).eval (c - a) * Real.Gamma (c - a) :=
            gamma_add_natCast_eq_ascPochhammer_mul
              (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 3
    have hGcb3 : Real.Gamma (c + 6 - (b + 6)) = Real.Gamma (c - b) := by congr 1; ring
    have hGcab3 : Real.Gamma (c - a - b) =
        (ascPochhammer ℝ 3).eval (c - a - b - 3) * Real.Gamma (c - a - b - 3) := by
      calc Real.Gamma (c - a - b) = Real.Gamma ((c - a - b - 3) + (3 : ℕ)) := by
            congr 1; push_cast; ring
        _ = (ascPochhammer ℝ 3).eval (c - a - b - 3) * Real.Gamma (c - a - b - 3) :=
            gamma_add_natCast_eq_ascPochhammer_mul
              (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) 3
    have hGcab3' : Real.Gamma (c + 6 - (a + 3) - (b + 6)) = Real.Gamma (c - a - b - 3) := by
      congr 1; ring
    have hca3_eq : c + 6 - (a + 3) = c - a + 3 := by ring
    have hpc6_ne : (ascPochhammer ℝ 6).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc_pos 6).ne'
    have hca3_ne : (ascPochhammer ℝ 3).eval (c - a) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith : 0 < c - a) 3).ne'
    have hcab3_ne : (ascPochhammer ℝ 3).eval (c - a - b - 3) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith : 0 < c - a - b - 3) 3).ne'
    have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hGc6, hGca3, hGcb3, hGcab3', hca3_eq]
    rw [hGcab3]
    field_simp [hpc6_ne, hca3_ne, hcab3_ne, hGca_ne, hGcb_ne]
  have h2_val := tsum_realClausenUnitCoeff_mul_succ_sq ha hb (by linarith : a + b + 2 < c)
  have h1_val := tsum_realClausenUnitCoeff_mul_succ ha hb (by linarith : a + b + 1 < c)
  have h0_val := tsum_realClausenUnitCoeff (a := a) (b := b) (c := c) hc_pos
    (by linarith) (by linarith) (by linarith)
  rw [hsplit, h3_val, h2_val, h1_val, h0_val]
  ring

/-! ### 2. Reciprocal-Weight Clausen Summation Identity (Part (4)) -/

/-- Summability of `n ↦ realClausenUnitCoeff a b c n / (n + 1)` when `0 < c` and `a + b - 1 < c`. -/
theorem summable_realClausenUnitCoeff_div_succ {a b c : ℝ}
    (hc : 0 < c) (hcab : a + b - 1 < c) :
    Summable (fun n : ℕ ↦ realClausenUnitCoeff a b c n / ((n : ℝ) + 1)) := by
  have hC := summable_norm_clausenUnitCoeff_div_succ (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : c / 2 + n ≠ 0))
    (fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (c + 1) / 2 + n ≠ 0))
    (by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith)
  have hre := Complex.reCLM.summable hC.of_norm
  refine hre.congr fun n ↦ ?_
  dsimp
  have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [← ofReal_realClausenUnitCoeff a b c n, h1, ← Complex.ofReal_div]
  rfl

private lemma ascPochhammer_eval_add_complex (x : ℂ) (m k : ℕ) :
    (ascPochhammer ℂ (m + k)).eval x =
      (ascPochhammer ℂ m).eval x * (ascPochhammer ℂ k).eval (x + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

private lemma clausenUnitCoeff_div_succ_shift {a b w : ℂ}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    (hcw1 : ∀ k : ℕ, (w - 2) / 2 + k ≠ 0) (hcw2 : ∀ k : ℕ, (w - 1) / 2 + k ≠ 0)
    (n : ℕ) :
    clausenUnitCoeff a b w n / ((n : ℂ) + 1) =
      ((w - 1) * (w - 2) / ((a - 1) * (b - 1) * (b - 2))) *
        clausenUnitCoeff (a - 1) (b - 2) (w - 2) (n + 1) := by
  have hpc_w2 : (ascPochhammer ℂ (2 * (n + 1))).eval (w - 2) ≠ 0 := by
    rw [ascPochhammer_two_mul (w - 2) (n + 1)]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hcw1 k (by
        have hk' : (k : ℂ) = -((w - 2) / 2) := hk
        rw [hk']; ring)
    · rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hcw2 k (by
        have hk' : (k : ℂ) = -((w - 2 + 1) / 2) := hk
        rw [hk']; ring)
  have hpc_w : (ascPochhammer ℂ (2 * n)).eval w ≠ 0 := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, ascPochhammer_eval_add_complex] at hpc_w2
    have hadd : (w - 2) + ((2 : ℕ) : ℂ) = w := by push_cast; ring
    rw [hadd] at hpc_w2
    exact right_ne_zero_of_mul hpc_w2
  have hrat_w := clausen_pochhammer_ratio b w n hpc_w
  have hrat_w2 := clausen_pochhammer_ratio (b - 2) (w - 2) (n + 1) hpc_w2
  have ha_shift : (ascPochhammer ℂ (n + 1)).eval (a - 1) =
      (a - 1) * (ascPochhammer ℂ n).eval a := by
    rw [show n + 1 = 1 + n by omega, ascPochhammer_eval_add_complex]
    simp
  have hb_shift : (ascPochhammer ℂ (2 * (n + 1))).eval (b - 2) =
      (b - 2) * (b - 1) * (ascPochhammer ℂ (2 * n)).eval b := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, ascPochhammer_eval_add_complex,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show (b - 2) + ((2 : ℕ) : ℂ) = b by push_cast; ring]
    simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    ring
  have hw_shift : (ascPochhammer ℂ (2 * (n + 1))).eval (w - 2) =
      (w - 2) * (w - 1) * (ascPochhammer ℂ (2 * n)).eval w := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, ascPochhammer_eval_add_complex,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show (w - 2) + ((2 : ℕ) : ℂ) = w by push_cast; ring]
    simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    ring
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb2' : b - 2 ≠ 0 := sub_ne_zero.mpr hb2
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hw2' : w - 2 ≠ 0 := sub_ne_zero.mpr hw2
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn_fac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_succ : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [clausenUnitCoeff_def, clausenUnitCoeff_def]
  have hden_w : (ascPochhammer ℂ n).eval (w / 2) * (ascPochhammer ℂ n).eval ((w + 1) / 2) ≠ 0 := by
    intro h0
    have hw_dup := ascPochhammer_two_mul w n
    rw [mul_assoc, h0, mul_zero] at hw_dup
    exact hpc_w hw_dup
  have hden_w2 : (ascPochhammer ℂ (n + 1)).eval ((w - 2) / 2) *
      (ascPochhammer ℂ (n + 1)).eval ((w - 2 + 1) / 2) ≠ 0 := by
    intro h0
    have hw_dup := ascPochhammer_two_mul (w - 2) (n + 1)
    rw [mul_assoc, h0, mul_zero] at hw_dup
    exact hpc_w2 hw_dup
  calc ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b / 2) *
          (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
        ((ascPochhammer ℂ n).eval (w / 2) * (ascPochhammer ℂ n).eval ((w + 1) / 2) *
          (n.factorial : ℂ)) / ((n : ℂ) + 1)
      = ((ascPochhammer ℂ n).eval a / (((n : ℂ) + 1) * (n.factorial : ℂ))) *
          (((ascPochhammer ℂ n).eval (b / 2) * (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
            ((ascPochhammer ℂ n).eval (w / 2) * (ascPochhammer ℂ n).eval ((w + 1) / 2))) := by
        field_simp [hden_w, hn1_ne, hn_fac_ne]
    _ = ((ascPochhammer ℂ n).eval a / (((n : ℂ) + 1) * (n.factorial : ℂ))) *
          ((ascPochhammer ℂ (2 * n)).eval b / (ascPochhammer ℂ (2 * n)).eval w) := by
        rw [hrat_w]
    _ = ((w - 1) * (w - 2) / ((a - 1) * (b - 1) * (b - 2))) *
          (((ascPochhammer ℂ (n + 1)).eval (a - 1) / ((n + 1).factorial : ℂ)) *
            ((ascPochhammer ℂ (2 * (n + 1))).eval (b - 2) /
              (ascPochhammer ℂ (2 * (n + 1))).eval (w - 2))) := by
        rw [ha_shift, hb_shift, hw_shift, hfac_succ]
        field_simp [ha1', hb1', hb2', hw1', hw2', hn1_ne, hn_fac_ne, hpc_w]
    _ = ((w - 1) * (w - 2) / ((a - 1) * (b - 1) * (b - 2))) *
          (((ascPochhammer ℂ (n + 1)).eval (a - 1) *
              (ascPochhammer ℂ (n + 1)).eval ((b - 2) / 2) *
              (ascPochhammer ℂ (n + 1)).eval ((b - 2 + 1) / 2)) /
            ((ascPochhammer ℂ (n + 1)).eval ((w - 2) / 2) *
              (ascPochhammer ℂ (n + 1)).eval ((w - 2 + 1) / 2) * ((n + 1).factorial : ℂ))) := by
        rw [← hrat_w2]; field_simp [hden_w2, hn1_ne, hn_fac_ne]

private lemma ascPochhammer_eval_ge_real {z : ℂ} {σ : ℝ} (hσ : 0 < σ) (hre : σ ≤ z.re) (k : ℕ) :
    (ascPochhammer ℝ k).eval σ ≤ ‖(ascPochhammer ℂ k).eval z‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hm_le : σ + (m : ℝ) ≤ ‖z + (m : ℂ)‖ := by
      have hre' : σ + (m : ℝ) ≤ (z + (m : ℂ)).re := by
        rw [Complex.add_re, Complex.natCast_re]; linarith
      exact hre'.trans (Complex.re_le_norm _)
    exact mul_le_mul ih hm_le (by positivity) (norm_nonneg _)

private lemma inv_ascPochhammer_norm_le_and_deriv {k : ℕ} {w₀ : ℂ} {c_min δ : ℝ}
    (hc_pos : 0 < c_min) (hδ_pos : 0 < δ) (hdiff_pos : 0 < c_min - δ)
    (hre : ∀ w ∈ Metric.ball w₀ δ, c_min ≤ w.re) :
    ∀ w ∈ Metric.ball w₀ δ,
      ‖((ascPochhammer ℂ k).eval w)⁻¹‖ ≤ ((ascPochhammer ℝ k).eval (c_min - δ))⁻¹ := by
  intro w hw
  have hge_cmin : (ascPochhammer ℝ k).eval c_min ≤ ‖(ascPochhammer ℂ k).eval w‖ :=
    ascPochhammer_eval_ge_real hc_pos (hre w hw) k
  have hge_diff : (ascPochhammer ℝ k).eval (c_min - δ) ≤ (ascPochhammer ℝ k).eval c_min := by
    clear hge_cmin
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        ((ascPochhammer_eval_pos_of_pos hdiff_pos m).le.trans ih)
  rw [norm_inv]
  exact inv_anti₀ (ascPochhammer_eval_pos_of_pos hdiff_pos k) (hge_diff.trans hge_cmin)

private lemma add_natCast_ne_zero_of_re_pos' {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    s + (n : ℂ) ≠ 0 := fun h ↦ by
  have hre : s.re + (n : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma differentiableOn_tsum_clausenUnitCoeff_div_succ {a : ℝ} (ha : 0 < a) (b : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, clausenUnitCoeff a b w n / ((n : ℂ) + 1))
      {w : ℂ | max (a + 1) (a + b - 1) < w.re} := by
  intro w₀ hw₀
  have hw₀_re : max (a + 1) (a + b - 1) < w₀.re := hw₀
  set δ : ℝ := (w₀.re - max (a + 1) (a + b - 1)) / 4 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  set c_min : ℝ := w₀.re - δ with hc_min_def
  have hc_min_gt : max (a + 1) (a + b - 1) < c_min := by rw [hc_min_def, hδ_def]; linarith
  have hdiff_gt : max (a + 1) (a + b - 1) < c_min - δ := by rw [hc_min_def, hδ_def]; linarith
  have hre_ball : ∀ w ∈ Metric.ball w₀ δ, c_min ≤ w.re := fun w hw ↦ by
    have hlt := mem_ball_iff_norm.mp hw
    have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ :=
      (Complex.abs_re_le_norm (w - w₀)).trans_eq' (by simp)
    rw [abs_le] at h1
    linarith [h1.1]
  let F : ℕ → ℂ → ℂ := fun n w ↦ clausenUnitCoeff a b w n / ((n : ℂ) + 1)
  let M : ℕ → ℝ := fun n ↦
    ‖(ascPochhammer ℂ n).eval (a : ℂ) * (ascPochhammer ℂ n).eval ((b : ℂ) / 2) *
        (ascPochhammer ℂ n).eval (((b : ℂ) + 1) / 2)‖ *
      (4 : ℝ) ^ n / (n.factorial : ℝ) / ((n : ℝ) + 1) *
      ((ascPochhammer ℝ (2 * n)).eval (c_min - δ))⁻¹
  have hc_min_pos : 0 < c_min := by linarith [le_max_left (a + 1) (a + b - 1)]
  have hdiff_pos : 0 < c_min - δ := by linarith [le_max_left (a + 1) (a + b - 1)]
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball w₀ δ, ‖F n w‖ ≤ M n := fun n w hw ↦ by
    have hbd := inv_ascPochhammer_norm_le_and_deriv (k := 2 * n)
      hc_min_pos hδ_pos hdiff_pos hre_ball w hw
    have hdup : (ascPochhammer ℂ n).eval (w / 2) * (ascPochhammer ℂ n).eval ((w + 1) / 2) =
        (ascPochhammer ℂ (2 * n)).eval w / (4 : ℂ) ^ n := by
      rw [ascPochhammer_two_mul w n]
      have h4_ne : (4 : ℂ) ^ n ≠ 0 := by norm_num
      field_simp [h4_ne]
    dsimp only [F, M, clausenUnitCoeff_def]
    rw [norm_div, norm_div, hdup, norm_mul ((ascPochhammer ℂ (2 * n)).eval w / (4 : ℂ) ^ n),
      norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast,
      show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have hrew : ‖(ascPochhammer ℂ n).eval (a : ℂ) * (ascPochhammer ℂ n).eval ((b : ℂ) / 2) *
            (ascPochhammer ℂ n).eval (((b : ℂ) + 1) / 2)‖ /
          (‖(ascPochhammer ℂ (2 * n)).eval w‖ / (4 : ℝ) ^ n * (n.factorial : ℝ)) /
          ((n : ℝ) + 1) =
        (‖(ascPochhammer ℂ n).eval (a : ℂ) * (ascPochhammer ℂ n).eval ((b : ℂ) / 2) *
            (ascPochhammer ℂ n).eval (((b : ℂ) + 1) / 2)‖ *
          (4 : ℝ) ^ n / (n.factorial : ℝ) / ((n : ℝ) + 1)) *
          ‖((ascPochhammer ℂ (2 * n)).eval w)⁻¹‖ := by
      simp only [norm_inv, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hM_sum : Summable M := by
    have hsum_c : Summable (fun n : ℕ ↦
        ‖clausenUnitCoeff (a : ℂ) (b : ℂ) ((c_min - δ : ℝ) : ℂ) n / ((n : ℂ) + 1)‖) := by
      refine summable_norm_clausenUnitCoeff_div_succ ?_ ?_ ?_
      · exact add_natCast_ne_zero_of_re_pos' (by simp; linarith)
      · exact add_natCast_ne_zero_of_re_pos' (by simp; linarith)
      · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        linarith [le_max_right (a + 1) (a + b - 1), hdiff_gt]
    refine hsum_c.congr fun n ↦ ?_
    have hdup : (ascPochhammer ℂ n).eval (((c_min - δ : ℝ) : ℂ) / 2) *
          (ascPochhammer ℂ n).eval ((((c_min - δ : ℝ) : ℂ) + 1) / 2) =
        (((ascPochhammer ℝ (2 * n)).eval (c_min - δ) : ℝ) : ℂ) / (4 : ℂ) ^ n := by
      have hcast : (((ascPochhammer ℝ (2 * n)).eval (c_min - δ) : ℝ) : ℂ) =
          (ascPochhammer ℂ (2 * n)).eval ((c_min - δ : ℝ) : ℂ) := by
        clear hF_le hsum_c
        induction (2 * n) with
        | zero => simp
        | succ k ihk =>
          simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_natCast, ihk]
      rw [hcast, ascPochhammer_two_mul ((c_min - δ : ℝ) : ℂ) n]
      have h4_ne : (4 : ℂ) ^ n ≠ 0 := by norm_num
      field_simp [h4_ne]
    dsimp only [M, clausenUnitCoeff_def]
    rw [norm_div, norm_div, hdup,
      norm_mul ((((ascPochhammer ℝ (2 * n)).eval (c_min - δ) : ℝ) : ℂ) / (4 : ℂ) ^ n),
      norm_div, Complex.norm_real,
      Real.norm_of_nonneg (ascPochhammer_eval_pos_of_pos hdiff_pos (2 * n)).le,
      norm_pow, Complex.norm_ofNat, Complex.norm_natCast,
      show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball w₀ δ) := fun n w hw ↦ by
    have hdup : ∀ y : ℂ, (ascPochhammer ℂ n).eval (y / 2) *
          (ascPochhammer ℂ n).eval ((y + 1) / 2) =
        (ascPochhammer ℂ (2 * n)).eval y / (4 : ℂ) ^ n := fun y ↦ by
      rw [ascPochhammer_two_mul y n]
      have h4_ne : (4 : ℂ) ^ n ≠ 0 := by norm_num
      field_simp [h4_ne]
    have hinv_diff : DifferentiableAt ℂ (fun y : ℂ ↦ ((ascPochhammer ℂ (2 * n)).eval y)⁻¹) w := by
      have hdiff_p : Differentiable ℂ (fun y : ℂ ↦ (ascPochhammer ℂ (2 * n)).eval y) := by
        induction (2 * n) with
        | zero => simp
        | succ k ihk =>
          rw [show (fun y : ℂ ↦ (ascPochhammer ℂ (k + 1)).eval y) =
              fun y ↦ (ascPochhammer ℂ k).eval y * (y + k) from
            funext (ascPochhammer_succ_eval k)]
          exact ihk.mul (differentiable_id.add (differentiable_const _))
      refine (hdiff_p w).inv (norm_pos_iff.mp ((ascPochhammer_eval_pos_of_pos
        hc_min_pos (2 * n)).trans_le (ascPochhammer_eval_ge_real hc_min_pos (hre_ball w hw)
        (2 * n))))
    have heq : F n = fun y : ℂ ↦
        ((ascPochhammer ℂ n).eval (a : ℂ) * (ascPochhammer ℂ n).eval ((b : ℂ) / 2) *
            (ascPochhammer ℂ n).eval (((b : ℂ) + 1) / 2) *
          (4 : ℂ) ^ n / (n.factorial : ℂ) / ((n : ℂ) + 1)) *
          ((ascPochhammer ℂ (2 * n)).eval y)⁻¹ := by
      ext y
      dsimp only [F, clausenUnitCoeff_def]
      rw [hdup y]
      have h4_ne : (4 : ℂ) ^ n ≠ 0 := by norm_num
      have hn_fac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      by_cases hp : (ascPochhammer ℂ (2 * n)).eval y = 0
      · simp [hp]
      · field_simp [h4_ne, hn_fac_ne, hn1_ne, hp]
    rw [heq]
    exact (hinv_diff.const_mul _).differentiableWithinAt
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hM_sum hF_diff Metric.isOpen_ball
    hF_le
  exact (hdiff w₀ (Metric.mem_ball_self hδ_pos)).differentiableAt
    (Metric.ball_mem_nhds w₀ hδ_pos) |>.differentiableWithinAt

private lemma realClausenUnitCoeff_div_succ_eq_poleFree_complex {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    {w : ℂ} (hw : max (a + 1) (a + b - 1) < w.re) :
    (∑' n : ℕ, clausenUnitCoeff a b w n / ((n : ℂ) + 1)) =
      (((w - (a : ℂ) - 1) * Complex.Gamma w * Complex.Gamma (w - a - b + 1)) *
          (((a : ℂ) - 1) * ((b : ℂ) - 1) * ((b : ℂ) - 2) * Complex.Gamma (w - a))⁻¹ *
          (Complex.Gamma (w - b))⁻¹) *
        gaussHypergeomCont (a - 1) (b - 2) (w - a - 1) (-1) -
      (ascPochhammer ℂ 2).eval (w - 2) /
        (((a : ℂ) - 1) * (ascPochhammer ℂ 2).eval ((b : ℂ) - 2)) := by
  let W : Set ℂ := {z : ℂ | max (a + 1) (a + b - 1) < z.re}
  have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hW_conv : Convex ℝ W := by
    intro x hx y hy u v hu hv huv
    have hx' : max (a + 1) (a + b - 1) < x.re := hx
    have hy' : max (a + 1) (a + b - 1) < y.re := hy
    change max (a + 1) (a + b - 1) < (u • x + v • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simpa using hy'
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simpa using hx'
      · have h1 : u * max (a + 1) (a + b - 1) < u * x.re := mul_lt_mul_of_pos_left hx' hu_pos
        have h2 : v * max (a + 1) (a + b - 1) < v * y.re := mul_lt_mul_of_pos_left hy' hv_pos
        linarith [show (u + v) * max (a + 1) (a + b - 1) = max (a + 1) (a + b - 1) by
          rw [huv, one_mul]]
  have hW_pre : IsPreconnected W := hW_conv.isPreconnected
  let LHS : ℂ → ℂ := fun z ↦ ∑' n : ℕ, clausenUnitCoeff a b z n / ((n : ℂ) + 1)
  let RHS : ℂ → ℂ := fun z ↦
    (((z - (a : ℂ) - 1) * Complex.Gamma z * Complex.Gamma (z - a - b + 1)) *
        (((a : ℂ) - 1) * ((b : ℂ) - 1) * ((b : ℂ) - 2) * Complex.Gamma (z - a))⁻¹ *
        (Complex.Gamma (z - b))⁻¹) *
      gaussHypergeomCont (a - 1) (b - 2) (z - a - 1) (-1) -
    (ascPochhammer ℂ 2).eval (z - 2) /
      (((a : ℂ) - 1) * (ascPochhammer ℂ 2).eval ((b : ℂ) - 2))
  have hLHS_diff : DifferentiableOn ℂ LHS W :=
    differentiableOn_tsum_clausenUnitCoeff_div_succ ha b
  have hRHS_diff : DifferentiableOn ℂ RHS W := by
    intro z hz
    have hz_re : max (a + 1) (a + b - 1) < z.re := hz
    have hz_pos : 0 < z.re := by linarith [le_max_left (a + 1) (a + b - 1)]
    have hza_pos : 0 < (z - a).re := by
      rw [Complex.sub_re, Complex.ofReal_re]; linarith [le_max_left (a + 1) (a + b - 1)]
    have hzab_pos : 0 < (z - a - b + 1).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      linarith [le_max_right (a + 1) (a + b - 1)]
    have hza1_pos : 0 < (z - a - 1).re := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      linarith [le_max_left (a + 1) (a + b - 1)]
    have hre0 : ∀ {s : ℂ}, 0 < s.re → ∀ m : ℕ, s ≠ -(m : ℂ) := fun hs m hm ↦
      add_natCast_ne_zero_of_re_pos' hs m (by linear_combination hm)
    have hG_z : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z (hre0 hz_pos)
    have hG_zab : DifferentiableAt ℂ (fun y ↦ Complex.Gamma (y - a - b + 1)) z :=
      (Complex.differentiableAt_Gamma _ (hre0 hzab_pos)).comp z
        (((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _)).add
          (differentiableAt_const _))
    have hG_za : DifferentiableAt ℂ (fun y ↦ Complex.Gamma (y - a)) z :=
      (Complex.differentiableAt_Gamma _ (hre0 hza_pos)).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    have hG_za_ne : Complex.Gamma (z - a) ≠ 0 := Complex.Gamma_ne_zero (hre0 hza_pos)
    have hG_zb : DifferentiableAt ℂ (fun y ↦ (Complex.Gamma (y - b))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    have h2f1 :
        DifferentiableAt ℂ (fun y ↦ gaussHypergeomCont (a - 1) (b - 2) (y - a - 1) (-1)) z :=
      ((differentiableOn_gaussHypergeomCont_neg_one_param (a - 1) (b - 2) _
          hza1_pos).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hza1_pos)).comp z
        ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _))
    have hden_ne : (((a : ℂ) - 1) * ((b : ℂ) - 1) * ((b : ℂ) - 2) * Complex.Gamma (z - a)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast ha1))
        (sub_ne_zero.mpr (by exact_mod_cast hb1))) (sub_ne_zero.mpr (by exact_mod_cast hb2)))
        hG_za_ne
    have hnum_diff : DifferentiableAt ℂ (fun y ↦
        (y - (a : ℂ) - 1) * Complex.Gamma y * Complex.Gamma (y - a - b + 1)) z :=
      (((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _)).mul
        hG_z).mul hG_zab
    have hden_diff : DifferentiableAt ℂ (fun y ↦
        (((a : ℂ) - 1) * ((b : ℂ) - 1) * ((b : ℂ) - 2) * Complex.Gamma (y - a))) z :=
      ((differentiableAt_const _).mul hG_za)
    have hpoch2 : DifferentiableAt ℂ (fun y ↦ (ascPochhammer ℂ 2).eval (y - 2)) z := by
      have hp : (fun y : ℂ ↦ (ascPochhammer ℂ 2).eval (y - 2)) =
          fun y ↦ (y - 2) * (y - 1) := by
        ext y; rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
          Nat.cast_one]
        ring
      rw [hp]
      exact (differentiableAt_id.sub (differentiableAt_const _)).mul
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (((((hnum_diff.mul (hden_diff.inv hden_ne)).mul hG_zb).mul h2f1).sub
      (hpoch2.div_const _))).differentiableWithinAt
  have hLHS_ana : AnalyticOnNhd ℂ LHS W := hLHS_diff.analyticOnNhd hW_open
  have hRHS_ana : AnalyticOnNhd ℂ RHS W := hRHS_diff.analyticOnNhd hW_open
  set w₀_re : ℝ := max (a + b + 2) (max (a + 2) (b + 2)) + 1 with hw₀_re_def
  set w₀ : ℂ := (w₀_re : ℂ) with hw₀_def
  have hw₀_mem : w₀ ∈ W := by
    change max (a + 1) (a + b - 1) < w₀_re
    have h0 := le_max_left (a + b + 2) (max (a + 2) (b + 2))
    have h1 := (le_max_left (a + 2) (b + 2)).trans (le_max_right (a + b + 2) (max (a + 2) (b + 2)))
    rw [max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hw_big_open : IsOpen {z : ℂ | max (a + b + 2) (max (a + 2) (b + 2)) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hw₀_big : w₀ ∈ {z : ℂ | max (a + b + 2) (max (a + 2) (b + 2)) < z.re} := by
    change max (a + b + 2) (max (a + 2) (b + 2)) < w₀_re; linarith
  have hev : LHS =ᶠ[𝓝 w₀] RHS := by
    refine Filter.eventually_of_mem (hw_big_open.mem_nhds hw₀_big) fun z hz ↦ ?_
    have hz_re : max (a + b + 2) (max (a + 2) (b + 2)) < z.re := hz
    have hz_ab2 : a + b + 2 < z.re := lt_of_le_of_lt (le_max_left _ _) hz_re
    have hz_a2 : a + 2 < z.re :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz_re
    have hz_b2 : b + 2 < z.re :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz_re
    have hza2 : 0 < (z - (a : ℂ) - 2).re := by
      have : (z - (a : ℂ) - 2).re = z.re - a - 2 := by simp
      linarith
    have hzb2 : 0 < (z - (b : ℂ) - 2).re := by
      have : (z - (b : ℂ) - 2).re = z.re - b - 2 := by simp
      linarith
    have hz_re2 : 2 < z.re := by linarith
    have hz1 : z ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hz2 : z ≠ 2 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have ha1C : (a : ℂ) ≠ 1 := by exact_mod_cast ha1
    have hb1C : (b : ℂ) ≠ 1 := by exact_mod_cast hb1
    have hb2C : (b : ℂ) ≠ 2 := by exact_mod_cast hb2
    have hcz1 : ∀ k : ℕ, (z - 2) / 2 + k ≠ 0 := add_natCast_ne_zero_of_re_pos' (by
      simp; linarith)
    have hcz2 : ∀ k : ℕ, (z - 1) / 2 + k ≠ 0 := add_natCast_ne_zero_of_re_pos' (by
      simp; linarith)
    have hcz2' : ∀ k : ℕ, (z - 2 + 1) / 2 + k ≠ 0 := fun k ↦ by
      simpa [show z - 2 + 1 = z - 1 by ring] using hcz2 k
    have hcab1 : 0 < ((z - 2) - ((a : ℂ) - 1) - ((b : ℂ) - 2)).re := by
      have : ((z - 2) - ((a : ℂ) - 1) - ((b : ℂ) - 2)).re = z.re - a - b + 1 := by simp; ring
      linarith
    have hsum_shift : Summable (clausenUnitCoeff (a - 1) (b - 2) (z - 2)) :=
      summable_clausenUnitCoeff hcz1 hcz2' hcab1
    have hterm_eq : (fun n : ℕ ↦ clausenUnitCoeff a b z n / ((n : ℂ) + 1)) =
        fun n : ℕ ↦ ((z - 1) * (z - 2) / ((a - 1) * (b - 1) * (b - 2))) *
          clausenUnitCoeff (a - 1) (b - 2) (z - 2) (n + 1) :=
      funext (clausenUnitCoeff_div_succ_shift ha1C hb1C hb2C hz1 hz2 hcz1 hcz2)
    have hDJ := tsum_clausenUnitCoeff (a := (a : ℂ) - 1) (b := (b : ℂ) - 2) (c := z - 2)
      (by
        have hre : (z - 2 : ℂ).re = z.re - 2 := by simp
        linarith)
      (by
        have hre : (z - 2 - ((a : ℂ) - 1)).re = z.re - a - 1 := by simp; ring
        linarith)
      (by
        have hre : (z - 2 - ((b : ℂ) - 2)).re = z.re - b := by simp
        linarith)
      hcab1
    have h0_eq : clausenUnitCoeff ((a : ℂ) - 1) ((b : ℂ) - 2) (z - 2) 0 = 1 := by
      simp [clausenUnitCoeff_def]
    have hLHS_val : LHS z =
        ((z - 1) * (z - 2) / (((a : ℂ) - 1) * ((b : ℂ) - 1) * ((b : ℂ) - 2))) *
          (∑' n : ℕ, clausenUnitCoeff (a - 1) (b - 2) (z - 2) n - 1) := by
      dsimp only [LHS]
      have hs := hsum_shift.tsum_eq_zero_add
      rw [h0_eq] at hs
      rw [hterm_eq, tsum_mul_left, show ∑' n : ℕ, clausenUnitCoeff (a - 1) (b - 2) (z - 2) (n + 1) =
          (∑' n : ℕ, clausenUnitCoeff (a - 1) (b - 2) (z - 2) n) - 1 by
        rw [hs]; ring]
    rw [hLHS_val, hDJ]
    have hz1_ne0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz2_ne0 : z - 2 ≠ 0 := sub_ne_zero.mpr hz2
    have hGz : Complex.Gamma z = (z - 1) * (z - 2) * Complex.Gamma (z - 2) := by
      calc Complex.Gamma z = Complex.Gamma ((z - 1) + 1) := by congr 1; ring
        _ = (z - 1) * Complex.Gamma (z - 1) := Complex.Gamma_add_one _ hz1_ne0
        _ = (z - 1) * Complex.Gamma ((z - 2) + 1) := by congr 2; ring
        _ = (z - 1) * ((z - 2) * Complex.Gamma (z - 2)) := by
            rw [Complex.Gamma_add_one _ hz2_ne0]
        _ = (z - 1) * (z - 2) * Complex.Gamma (z - 2) := by ring
    have hza1_ne0 : z - (a : ℂ) - 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      have h2 : (z - (a : ℂ) - 1).re = z.re - a - 1 := by simp
      rw [Complex.zero_re, h2] at hre
      linarith
    have hGza : Complex.Gamma (z - a) = (z - a - 1) * Complex.Gamma (z - a - 1) := by
      calc Complex.Gamma (z - a) = Complex.Gamma ((z - a - 1) + 1) := by congr 1; ring
        _ = (z - a - 1) * Complex.Gamma (z - a - 1) :=
            Complex.Gamma_add_one (z - (a : ℂ) - 1) hza1_ne0
    have hGca_eq : z - 2 - ((a : ℂ) - 1) = z - (a : ℂ) - 1 := by ring
    have hGcb_eq : z - 2 - ((b : ℂ) - 2) = z - (b : ℂ) := by ring
    have hGcab_eq : z - 2 - ((a : ℂ) - 1) - ((b : ℂ) - 2) = z - (a : ℂ) - (b : ℂ) + 1 := by ring
    have ha1' : (a : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr ha1C
    have hb1' : (b : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hb1C
    have hb2' : (b : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr hb2C
    have hGza1_ne : Complex.Gamma (z - a - 1) ≠ 0 :=
      Complex.Gamma_ne_zero fun m hm ↦ by
        have h1 := congrArg Complex.re hm
        have h2 : (z - (a : ℂ) - 1).re = z.re - a - 1 := by simp
        have h3 : (-((m : ℕ) : ℂ)).re = -(m : ℝ) := by simp
        rw [h2, h3] at h1
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGza_ne : Complex.Gamma (z - a) ≠ 0 :=
      Complex.Gamma_ne_zero fun m hm ↦ by
        have h1 := congrArg Complex.re hm
        have h2 : (z - (a : ℂ)).re = z.re - a := by simp
        have h3 : (-((m : ℕ) : ℂ)).re = -(m : ℝ) := by simp
        rw [h2, h3] at h1
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGzb_ne : Complex.Gamma (z - b) ≠ 0 :=
      Complex.Gamma_ne_zero fun m hm ↦ by
        have h1 := congrArg Complex.re hm
        have h2 : (z - (b : ℂ)).re = z.re - b := by simp
        have h3 : (-((m : ℕ) : ℂ)).re = -(m : ℝ) := by simp
        rw [h2, h3] at h1
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpoch_z : (ascPochhammer ℂ 2).eval (z - 2) = (z - 2) * (z - 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
        Nat.cast_one]
      ring
    have hpoch_b : (ascPochhammer ℂ 2).eval ((b : ℂ) - 2) = ((b : ℂ) - 2) * ((b : ℂ) - 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
        Nat.cast_one]
      ring
    dsimp only [RHS]
    rw [hGcab_eq, hGca_eq, hGcb_eq]
    rw [hGz, hGza, hpoch_z, hpoch_b]
    field_simp [ha1', hb1', hb2', hGza1_ne, hGzb_ne, hza1_ne0]
  exact hLHS_ana.eqOn_of_preconnected_of_eventuallyEq hRHS_ana hW_pre hw₀_mem hev hw

/-- Pole-free reciprocal-weight Clausen summation identity valid for all `a, b > 0` with `a ≠ 1`,
`b ≠ 1, 2`, and `max (a + 1) (a + b - 1) < c` (including at `c = a + b`). -/
theorem tsum_realClausenUnitCoeff_div_succ_poleFree {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hc : max (a + 1) (a + b - 1) < c) :
    (∑' n : ℕ, realClausenUnitCoeff a b c n / ((n : ℝ) + 1)) =
      ((c - a - 1) * Real.Gamma c * Real.Gamma (c - a - b + 1)) /
          ((a - 1) * (b - 1) * (b - 2) * Real.Gamma (c - b) * Real.Gamma (c - a)) *
        realGaussHypergeomCont (a - 1) (b - 2) (c - a - 1) (-1) -
      (ascPochhammer ℝ 2).eval (c - 2) / ((a - 1) * (ascPochhammer ℝ 2).eval (b - 2)) := by
  have hC := realClausenUnitCoeff_div_succ_eq_poleFree_complex ha hb ha1 hb1 hb2 (w := (c : ℂ))
    (by simpa using hc)
  apply Complex.ofReal_injective
  have hL : ((∑' n : ℕ, realClausenUnitCoeff a b c n / ((n : ℝ) + 1) : ℝ) : ℂ) =
      ∑' n : ℕ, clausenUnitCoeff a b c n / ((n : ℂ) + 1) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [Complex.ofReal_div, ofReal_realClausenUnitCoeff, h1]
  rw [hL, hC]
  have h2f1 : ((realGaussHypergeomCont (a - 1) (b - 2) (c - a - 1) (-1) : ℝ) : ℂ) =
      gaussHypergeomCont ((a : ℂ) - 1) ((b : ℂ) - 2) ((c : ℂ) - (a : ℂ) - 1) (-1) := by
    simpa using ofReal_realGaussHypergeomCont_neg_one (a - 1) (b - 2) (c - a - 1)
  have hpoch_c : (((ascPochhammer ℝ 2).eval (c - 2) : ℝ) : ℂ) =
      (ascPochhammer ℂ 2).eval ((c : ℂ) - 2) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    simp
  have hpoch_b : (((ascPochhammer ℝ 2).eval (b - 2) : ℝ) : ℂ) =
      (ascPochhammer ℂ 2).eval ((b : ℂ) - 2) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    simp
  have hGc : Complex.Gamma (c : ℂ) = ((Real.Gamma c : ℝ) : ℂ) := by rw [← Complex.Gamma_ofReal c]
  have hGcab1 : Complex.Gamma ((c : ℂ) - a - b + 1) =
      ((Real.Gamma (c - a - b + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - a - b + 1)]; push_cast; rfl
  have hGca : Complex.Gamma ((c : ℂ) - a) = ((Real.Gamma (c - a) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - a)]; push_cast; rfl
  have hGcb : Complex.Gamma ((c : ℂ) - b) = ((Real.Gamma (c - b) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - b)]; push_cast; rfl
  push_cast
  rw [← h2f1, ← hpoch_c, ← hpoch_b, hGc, hGcab1, hGca, hGcb]
  have h1 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℂ,
      x1 * x2 * x3 * (x4 * x5 * x6 * x7)⁻¹ * x8⁻¹ * x9 - x10 / (x4 * x11) =
        x1 * x2 * x3 / (x4 * x5 * x6 * x8 * x7) * x9 - x10 / (x4 * x11) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    ring
  exact h1 _ _ _ _ _ _ _ _ _ _ _

/-- Reciprocal-weight Clausen summation identity when `c ≠ a + b`. -/
theorem tsum_realClausenUnitCoeff_div_succ {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hc : max (a + 1) (a + b - 1) < c) (hc_ne : c ≠ a + b) :
    (∑' n : ℕ, realClausenUnitCoeff a b c n / ((n : ℝ) + 1)) =
      ((c - a - 1) * (c - a - b) * Real.Gamma c * Real.Gamma (c - a - b)) /
          ((a - 1) * (b - 1) * (b - 2) * Real.Gamma (c - b) * Real.Gamma (c - a)) *
        realGaussHypergeomCont (a - 1) (b - 2) (c - a - 1) (-1) -
      (ascPochhammer ℝ 2).eval (c - 2) / ((a - 1) * (ascPochhammer ℝ 2).eval (b - 2)) := by
  rw [tsum_realClausenUnitCoeff_div_succ_poleFree ha hb ha1 hb1 hb2 hc]
  have hG : Real.Gamma (c - a - b + 1) = (c - a - b) * Real.Gamma (c - a - b) :=
    Real.Gamma_add_one (sub_ne_zero.mpr (fun h ↦ hc_ne (by linarith)))
  rw [hG]
  ring


end Papers.arxiv_2205_13389
