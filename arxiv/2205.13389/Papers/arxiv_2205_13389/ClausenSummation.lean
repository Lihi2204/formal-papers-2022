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

public import Papers.arxiv_2205_13389.ClausenHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Legendre Pochhammer Duplication and Driver–Johnston `${}_3F_2(1)` Summation

This module formalizes Legendre's duplication identity for rising Pochhammer symbols, absolute
convergence of unit-argument Clausen series, and the complex and real Driver–Johnston summation
formulas (`\eqref{inteq6}`) from Section 1 of K. Chandrasekran and D. J. Prabhakaran, *New Hohlov
Type Integral Operator involving Clausen's Hypergeometric Functions* (`arXiv:2205.13389`) in Lean
with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_13389.clausenUnitCoeff`, `Papers.arxiv_2205_13389.realClausenUnitCoeff`:
  the Clausen unit-argument summand
  `(a)_n (b / 2)_n ((b + 1) / 2)_n / ((c / 2)_n ((c + 1) / 2)_n n!)` over `ℂ` and `ℝ`.
- `Papers.arxiv_2205_13389.ascPochhammer_two_mul`,
  `Papers.arxiv_2205_13389.clausen_pochhammer_ratio`: Legendre duplication
  `(x)_{2n} = 4 ^ n * (x / 2)_n * ((x + 1) / 2)_n` and the resulting Pochhammer ratio identity.
- `Papers.arxiv_2205_13389.summable_norm_clausenUnitCoeff`,
  `Papers.arxiv_2205_13389.summable_norm_clausenUnitCoeff_div_succ`: absolute summability of
  `clausenUnitCoeff a b c` (for `0 < (c - a - b).re`) and `clausenUnitCoeff a b c n / (n + 1)`
  (for `0 < (c - a - b + 1).re`).
- `Papers.arxiv_2205_13389.clausenHypergeom_driver_johnston_of_re_pos`,
  `Papers.arxiv_2205_13389.clausenHypergeom_driver_johnston`,
  `Papers.arxiv_2205_13389.real_clausenHypergeom_driver_johnston`,
  `Papers.arxiv_2205_13389.tsum_clausenUnitCoeff`,
  `Papers.arxiv_2205_13389.tsum_realClausenUnitCoeff`: the Driver–Johnston summation formula
  `\eqref{inteq6}` evaluating `${}_3F_2(a, b / 2, (b + 1) / 2; c / 2, (c + 1) / 2; 1)` in terms of
  `gaussHypergeomCont a b (c - a) (-1)` and its analytic continuation in `b`.

## Source correspondence

In `main.tex` (Section 1, lines 216–221):
- Lines 216–221 (`\eqref{inteq6}`, Driver–Johnston summation):
  `clausenHypergeom_driver_johnston_of_re_pos`, `clausenHypergeom_driver_johnston`,
  `tsum_clausenUnitCoeff`, `real_clausenHypergeom_driver_johnston`, `tsum_realClausenUnitCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2205_13389

/-! ### 1. Legendre Duplication for Pochhammer Symbols and Unit-Argument Clausen Coefficients -/

/-- The unit-argument Clausen coefficient
`(a)_n (b / 2)_n ((b + 1) / 2)_n / ((c / 2)_n ((c + 1) / 2)_n n!)` over `ℂ`. -/
noncomputable def clausenUnitCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b / 2) *
      (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
    ((ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
      (n.factorial : ℂ))

theorem clausenUnitCoeff_def (a b c : ℂ) (n : ℕ) :
    clausenUnitCoeff a b c n =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b / 2) *
          (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
        ((ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
          (n.factorial : ℂ)) :=
  rfl

/-- The real unit-argument Clausen coefficient
`(a)_n (b / 2)_n ((b + 1) / 2)_n / ((c / 2)_n ((c + 1) / 2)_n n!)` over `ℝ`. -/
noncomputable def realClausenUnitCoeff (a b c : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval (b / 2) *
      (ascPochhammer ℝ n).eval ((b + 1) / 2)) /
    ((ascPochhammer ℝ n).eval (c / 2) * (ascPochhammer ℝ n).eval ((c + 1) / 2) *
      (n.factorial : ℝ))

theorem realClausenUnitCoeff_def (a b c : ℝ) (n : ℕ) :
    realClausenUnitCoeff a b c n =
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval (b / 2) *
          (ascPochhammer ℝ n).eval ((b + 1) / 2)) /
        ((ascPochhammer ℝ n).eval (c / 2) * (ascPochhammer ℝ n).eval ((c + 1) / 2) *
          (n.factorial : ℝ)) :=
  rfl

theorem ofReal_realClausenUnitCoeff (a b c : ℝ) (n : ℕ) :
    ((realClausenUnitCoeff a b c n : ℝ) : ℂ) = clausenUnitCoeff a b c n := by
  have hpoch : ∀ r : ℝ, ∀ k : ℕ,
      (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
    intro r k
    induction k with
    | zero => simp
    | succ m ih =>
      simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  simp only [realClausenUnitCoeff_def, clausenUnitCoeff_def]
  push_cast
  rw [hpoch a n, hpoch (b / 2) n, hpoch ((b + 1) / 2) n, hpoch (c / 2) n,
    hpoch ((c + 1) / 2) n]
  simp

theorem clausenHypergeom_one_eq_tsum (a b c : ℂ) :
    clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =
      ∑' n : ℕ, clausenUnitCoeff a b c n := by
  rw [clausenHypergeom_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [clausenUnitCoeff_def]

theorem realClausenHypergeom_one_eq_tsum (a b c : ℝ) :
    realClausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =
      ∑' n : ℕ, realClausenUnitCoeff a b c n := by
  apply Complex.ofReal_injective
  rw [ofReal_realClausenHypergeom]
  push_cast
  rw [clausenHypergeom_one_eq_tsum]
  have h1 : (∑' n : ℕ, clausenUnitCoeff (a : ℂ) (b : ℂ) (c : ℂ) n) =
      ∑' n : ℕ, ((realClausenUnitCoeff a b c n : ℝ) : ℂ) :=
    tsum_congr fun n ↦ (ofReal_realClausenUnitCoeff a b c n).symm
  rw [h1]

/-- Legendre duplication identity for ascending Pochhammer symbols over any field `K` of
characteristic zero: `(x)_{2n} = 4^n (x / 2)_n ((x + 1) / 2)_n`. -/
theorem ascPochhammer_two_mul {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    (ascPochhammer K (2 * n)).eval x =
      (4 : K) ^ n * (ascPochhammer K n).eval (x / 2) *
        (ascPochhammer K n).eval ((x + 1) / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

theorem clausen_pochhammer_ratio {K : Type*} [Field K] [CharZero K]
    (b c : K) (n : ℕ) (hc : (ascPochhammer K (2 * n)).eval c ≠ 0) :
    ((ascPochhammer K n).eval (b / 2) * (ascPochhammer K n).eval ((b + 1) / 2)) /
        ((ascPochhammer K n).eval (c / 2) * (ascPochhammer K n).eval ((c + 1) / 2)) =
      (ascPochhammer K (2 * n)).eval b / (ascPochhammer K (2 * n)).eval c := by
  have hb := ascPochhammer_two_mul b n
  have hc_dup := ascPochhammer_two_mul c n
  have hden : (ascPochhammer K n).eval (c / 2) * (ascPochhammer K n).eval ((c + 1) / 2) ≠ 0 := by
    intro h0
    rw [mul_assoc, h0, mul_zero] at hc_dup
    exact hc hc_dup
  rw [div_eq_div_iff hden hc]
  calc (ascPochhammer K n).eval (b / 2) * (ascPochhammer K n).eval ((b + 1) / 2) *
        (ascPochhammer K (2 * n)).eval c
      = ((ascPochhammer K n).eval (b / 2) * (ascPochhammer K n).eval ((b + 1) / 2)) *
          ((4 : K) ^ n * (ascPochhammer K n).eval (c / 2) *
            (ascPochhammer K n).eval ((c + 1) / 2)) := by rw [hc_dup]
    _ = ((4 : K) ^ n * (ascPochhammer K n).eval (b / 2) *
          (ascPochhammer K n).eval ((b + 1) / 2)) *
          ((ascPochhammer K n).eval (c / 2) * (ascPochhammer K n).eval ((c + 1) / 2)) := by ring
    _ = (ascPochhammer K (2 * n)).eval b *
          ((ascPochhammer K n).eval (c / 2) * (ascPochhammer K n).eval ((c + 1) / 2)) := by
        rw [hb]

theorem realClausenUnitCoeff_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (n : ℕ) : 0 ≤ realClausenUnitCoeff a b c n := by
  have hpoch_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (ascPochhammer ℝ n).eval x := fun x hx ↦ by
    clear ha hb hc a b c
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_pos : ∀ x : ℝ, 0 < x → 0 < (ascPochhammer ℝ n).eval x := by
    clear ha hb hc a b c hpoch_nn
    induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx
      rw [ascPochhammer_succ_eval]
      exact mul_pos (ih x hx) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [realClausenUnitCoeff_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (hpoch_nn a ha) (hpoch_nn (b / 2) (by linarith)))
      (hpoch_nn ((b + 1) / 2) (by linarith)))
    (mul_nonneg (mul_nonneg (hpoch_pos (c / 2) (by linarith)).le
      (hpoch_pos ((c + 1) / 2) (by linarith)).le) (Nat.cast_nonneg _))

theorem norm_clausenUnitCoeff_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ‖clausenUnitCoeff a b (c : ℂ) n‖ ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c n := by
  have hc1 : ∀ k : ℕ, 0 < c / 2 + k := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc2 : ∀ k : ℕ, 0 < (c + 1) / 2 + k := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos_real : ∀ (f : ℝ), (∀ k : ℕ, 0 < f + k) → (ascPochhammer ℝ n).eval f =
      ‖(ascPochhammer ℂ n).eval (f : ℂ)‖ := fun f hf ↦ by
    have heq : ‖(ascPochhammer ℂ n).eval (f : ℂ)‖ = |(ascPochhammer ℝ n).eval f| := by
      clear hc1 hc2 hc a b c
      induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, abs_mul, ih,
          show (f : ℂ) + (k : ℂ) = ((f + k : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < (ascPochhammer ℝ n).eval f := by
      clear hc1 hc2 hc a b c heq
      induction n with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (hf k)
    rw [heq, abs_of_pos hpos]
  have hb2 : ‖b / 2‖ = ‖b‖ / 2 := by simp
  have hb1 : ‖(b + 1) / 2‖ ≤ (‖b‖ + 1) / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le b 1).trans (by simp)) (by norm_num)
  have hpoch_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := fun {x y} hx hxy ↦ by
    clear hc1 hc2 hc a b c hpos_real hb2 hb1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hx_nn : 0 ≤ (ascPochhammer ℝ k).eval x := by
        clear hxy ih y; induction k with
        | zero => simp
        | succ m ihm =>
          rw [ascPochhammer_succ_eval]
          exact mul_nonneg ihm (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (hx_nn.trans ih)
  have hden1 : (ascPochhammer ℝ n).eval (c / 2) = ‖(ascPochhammer ℂ n).eval ((c : ℂ) / 2)‖ := by
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hpos_real (c / 2) hc1
  have hden2 : (ascPochhammer ℝ n).eval ((c + 1) / 2) =
      ‖(ascPochhammer ℂ n).eval (((c : ℂ) + 1) / 2)‖ := by
    simpa [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] using
      hpos_real ((c + 1) / 2) hc2
  simp only [clausenUnitCoeff_def, realClausenUnitCoeff_def, norm_div, norm_mul]
  rw [Complex.norm_natCast, ← hden1, ← hden2]
  have h1 := norm_ascPochhammer_eval_le a n
  have h2 := hb2 ▸ norm_ascPochhammer_eval_le (b / 2) n
  have h3 := (norm_ascPochhammer_eval_le ((b + 1) / 2) n).trans (hpoch_mono (norm_nonneg _) hb1)
  have hc1_pos : 0 < (ascPochhammer ℝ n).eval (c / 2) := by
    clear hden1 hden2 h1 h2 h3 hb1 hb2 hpoch_mono hpos_real
    induction n with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (hc1 k)
  have hc2_pos : 0 < (ascPochhammer ℝ n).eval ((c + 1) / 2) := by
    clear hden1 hden2 h1 h2 h3 hb1 hb2 hpoch_mono hc1_pos hpos_real
    induction n with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (hc2 k)
  have hfac_nn : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) h3 (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2)))
    (mul_nonneg (mul_nonneg hc1_pos.le hc2_pos.le) hfac_nn)

/-! ### 2. Asymptotics and Absolute Summability of `clausenUnitCoeff` -/

private lemma add_natCast_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    s + (n : ℂ) ≠ 0 := fun h ↦ by
  have hre : s.re + (n : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ne_neg_natCast_of_re_pos {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    s ≠ -(k : ℂ) := fun h ↦ add_natCast_ne_zero_of_re_pos hs k (by linear_combination h)

private lemma isEquivalent_pochhammer_div_pochhammer {u v : ℂ}
    (hu : ∀ k : ℕ, u ≠ -k) (hv : ∀ k : ℕ, v + k ≠ 0) :
    (fun n : ℕ ↦ (ascPochhammer ℂ n).eval u / (ascPochhammer ℂ n).eval v) ~[atTop]
      fun n : ℕ ↦ (Complex.Gamma v / Complex.Gamma u) * (n : ℂ) ^ (u - v) := by
  have hv' : ∀ k : ℕ, v ≠ -k := fun k hk ↦ hv k (by linear_combination hk)
  have hGu := Complex.Gamma_ne_zero hu
  have hGv := Complex.Gamma_ne_zero hv'
  have hquot := (Asymptotics.IsEquivalent.refl
      (u := fun _ : ℕ ↦ Complex.Gamma v / Complex.Gamma u)).mul
    ((Complex.isEquivalent_Gamma_natCast_add_one_add (u - 1)).div
      (Complex.isEquivalent_Gamma_natCast_add_one_add (v - 1)))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGvn_ne : Complex.Gamma (v + n) ≠ 0 :=
      Complex.Gamma_ne_zero fun k hk ↦ hv (n + k) (by push_cast; linear_combination hk)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show (n : ℂ) + 1 + (u - 1) = u + n by ring,
      show (n : ℂ) + 1 + (v - 1) = v + n by ring,
      ← Complex.Gamma_add_nat_div_Gamma_eq u hu,
      ← Complex.Gamma_add_nat_div_Gamma_eq v hv']
    field_simp [hGu, hGv, hGvn_ne]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    rw [show (n : ℂ) ^ (u - 1) * (n.factorial : ℂ) /
          ((n : ℂ) ^ (v - 1) * (n.factorial : ℂ)) =
        (n : ℂ) ^ (u - 1) / (n : ℂ) ^ (v - 1) by field_simp [hfac],
      ← cpow_sub _ _ hn_ne]
    congr 1; ring

private lemma isEquivalent_clausenUnitCoeff {a b c : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb1 : ∀ k : ℕ, b / 2 ≠ -k) (hb2 : ∀ k : ℕ, (b + 1) / 2 ≠ -k)
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0) :
    (fun n : ℕ ↦ clausenUnitCoeff a b c n) ~[atTop]
      fun n : ℕ ↦ ((Complex.Gamma 1 / Complex.Gamma a) *
        (Complex.Gamma (c / 2) / Complex.Gamma (b / 2)) *
        (Complex.Gamma ((c + 1) / 2) / Complex.Gamma ((b + 1) / 2))) *
        (n : ℂ) ^ (a + b - c - 1) := by
  let C0 : ℂ := (Complex.Gamma 1 / Complex.Gamma a) *
    (Complex.Gamma (c / 2) / Complex.Gamma (b / 2)) *
    (Complex.Gamma ((c + 1) / 2) / Complex.Gamma ((b + 1) / 2))
  have heq := (((isEquivalent_pochhammer_div_pochhammer ha
    (add_natCast_ne_zero_of_re_pos (s := 1) (by simp))).mul
    (isEquivalent_pochhammer_div_pochhammer hb1 hc₁)).mul
    (isEquivalent_pochhammer_div_pochhammer hb2 hc₂)).congr_left (Eventually.of_forall fun n ↦ by
      change (ascPochhammer ℂ n).eval a / (ascPochhammer ℂ n).eval 1 *
            ((ascPochhammer ℂ n).eval (b / 2) / (ascPochhammer ℂ n).eval (c / 2)) *
            ((ascPochhammer ℂ n).eval ((b + 1) / 2) / (ascPochhammer ℂ n).eval ((c + 1) / 2)) =
          clausenUnitCoeff a b c n
      rw [ascPochhammer_eval_one, clausenUnitCoeff_def]
      ring)
  refine heq.congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Pi.mul_apply]
  calc (Complex.Gamma 1 / Complex.Gamma a * (n : ℂ) ^ (a - 1)) *
        (Complex.Gamma (c / 2) / Complex.Gamma (b / 2) * (n : ℂ) ^ (b / 2 - c / 2)) *
        (Complex.Gamma ((c + 1) / 2) / Complex.Gamma ((b + 1) / 2) *
          (n : ℂ) ^ ((b + 1) / 2 - (c + 1) / 2))
      = C0 * ((n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b / 2 - c / 2) *
          (n : ℂ) ^ ((b + 1) / 2 - (c + 1) / 2)) := by ring
    _ = C0 * (n : ℂ) ^ (a + b - c - 1) := by
        rw [← cpow_add _ _ hn_ne, ← cpow_add _ _ hn_ne]
        congr 2; ring

/-- Absolute summability of `clausenUnitCoeff a b c` whenever `c / 2` and `(c + 1) / 2` avoid
nonpositive integers and `0 < (c - a - b).re`. -/
theorem summable_norm_clausenUnitCoeff {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (hcab : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ‖clausenUnitCoeff a b c n‖) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ (∃ k : ℕ, b / 2 = -k) ∨ (∃ k : ℕ, (b + 1) / 2 = -k)
  · have hzero : ∃ K : ℕ, ∀ n, K < n → clausenUnitCoeff a b c n = 0 := by
      rcases hab with ⟨k, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, hk, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, hk, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
    obtain ⟨K, hK⟩ := hzero
    refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [Finset.mem_range, not_lt] at hn; omega), norm_zero]
  push Not at hab
  rcases hab with ⟨ha, hb1, hb2⟩
  let C0 : ℂ := (Complex.Gamma 1 / Complex.Gamma a) *
    (Complex.Gamma (c / 2) / Complex.Gamma (b / 2)) *
    (Complex.Gamma ((c + 1) / 2) / Complex.Gamma ((b + 1) / 2))
  have heq_simp := isEquivalent_clausenUnitCoeff ha hb1 hb2 hc₁ hc₂
  have hexp : (a + b - c - 1).re < -1 := by
    simp only [sub_re, add_re, one_re] at hcab ⊢; linarith
  have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left ‖C0‖
  refine summable_of_isBigO_nat hsum (heq_simp.isBigO.norm_left.trans ?_)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [one_mul, norm_mul, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _))]

theorem summable_clausenUnitCoeff {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (hcab : 0 < (c - a - b).re) :
    Summable (clausenUnitCoeff a b c) :=
  (summable_norm_clausenUnitCoeff hc₁ hc₂ hcab).of_norm

theorem summable_realClausenUnitCoeff {a b c : ℝ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (hcab : 0 < c - a - b) :
    Summable (realClausenUnitCoeff a b c) := by
  have hC := summable_clausenUnitCoeff (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (fun n ↦ by exact_mod_cast hc₁ n)
    (fun n ↦ by exact_mod_cast hc₂ n)
    (by simpa using hcab)
  have hre := Complex.reCLM.summable hC
  exact hre.congr fun n ↦ by
    dsimp; rw [← ofReal_realClausenUnitCoeff a b c n]; rfl

theorem summable_norm_clausenUnitCoeff_div_succ {a b c : ℂ}
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (hcab1 : 0 < (c - a - b + 1).re) :
    Summable (fun n : ℕ ↦ ‖clausenUnitCoeff a b c n / ((n : ℂ) + 1)‖) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ (∃ k : ℕ, b / 2 = -k) ∨ (∃ k : ℕ, (b + 1) / 2 = -k)
  · have hzero : ∃ K : ℕ, ∀ n, K < n → clausenUnitCoeff a b c n / ((n : ℂ) + 1) = 0 := by
      rcases hab with ⟨k, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, hk, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
      · refine ⟨k, fun n hkn ↦ ?_⟩
        simp [clausenUnitCoeff_def, hk, ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn]
    obtain ⟨K, hK⟩ := hzero
    refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [Finset.mem_range, not_lt] at hn; omega), norm_zero]
  push Not at hab
  rcases hab with ⟨ha, hb1, hb2⟩
  let C0 : ℂ := (Complex.Gamma 1 / Complex.Gamma a) *
    (Complex.Gamma (c / 2) / Complex.Gamma (b / 2)) *
    (Complex.Gamma ((c + 1) / 2) / Complex.Gamma ((b + 1) / 2))
  have heq := isEquivalent_clausenUnitCoeff ha hb1 hb2 hc₁ hc₂
  have h1 : (fun n : ℕ ↦ ((n : ℂ) + 1)) ~[atTop] fun n : ℕ ↦ (n : ℂ) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [norm_inv, Complex.norm_natCast] using h
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℂ) + (n : ℂ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [Pi.div_apply]; field_simp [hn']
  have heq_div := (heq.div h1).congr_right (by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [Pi.div_apply]
    have hsub : (n : ℂ) ^ (a + b - c - 1) / (n : ℂ) = (n : ℂ) ^ (a + b - c - 2) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hn']
      congr 1; ring
    rw [mul_div_assoc, hsub])
  have hexp : (a + b - c - 2).re < -1 := by
    simp only [sub_re, add_re, one_re] at hcab1 ⊢
    change a.re + b.re - c.re - (2 : ℝ) < -1
    linarith
  have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left ‖C0‖
  have hbo : (fun n : ℕ ↦ ‖clausenUnitCoeff a b c n / ((n : ℂ) + 1)‖) =O[atTop]
      fun n : ℕ ↦ ‖C0 * (n : ℂ) ^ (a + b - c - 2)‖ := by
    have h := heq_div.isBigO.norm_left
    have h' : (fun n : ℕ ↦ ‖clausenUnitCoeff a b c n / ((n : ℂ) + 1)‖) =O[atTop]
        fun n : ℕ ↦ C0 * (n : ℂ) ^ (a + b - c - 2) := by
      simpa [Pi.div_apply, C0] using h
    exact h'.norm_right
  refine summable_of_isBigO_nat hsum (hbo.trans ?_)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcp_norm : ‖(n : ℂ) ^ (a + b - c - 2)‖ = (n : ℝ) ^ (a + b - c - 2).re := by
    rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos]
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), norm_mul, hcp_norm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _))]

/-! ### 3. Driver–Johnston Unit-Argument Summation Formula -/

private lemma betaIntegral_eq_gamma_div_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.betaIntegral u v = Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
  have huv : 0 < (u + v).re := by rw [Complex.add_re]; linarith
  have hG : Complex.Gamma (u + v) ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos huv)
  exact (eq_div_iff hG).mpr
    (by rw [mul_comm]; exact (Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv).symm)

private lemma betaIntegral_add_two_mul_left {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (n : ℕ) :
    Complex.betaIntegral (b + 2 * (n : ℂ)) (c - b) =
      (ascPochhammer ℂ (2 * n)).eval b / (ascPochhammer ℂ (2 * n)).eval c *
        Complex.betaIntegral b (c - b) := by
  have h := Complex.betaIntegral_add_nat_left hb hcb (2 * n)
  simpa [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma clausenHypergeom_of_real_lt_one_eq_betaIntegral {a b c : ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) (x : ℂ) =
      (Complex.betaIntegral b (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
            (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a) := by
  have hc_re : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := Complex.sub_re c b
    linarith
  have hc1_ne : ∀ n : ℕ, c / 2 + n ≠ 0 :=
    add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
  have hc2_ne : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0 :=
    add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := add_natCast_ne_zero_of_re_pos hc_re
  have hB_ne : Complex.betaIntegral b (c - b) ≠ 0 := by
    rw [betaIntegral_eq_gamma_div_of_re_pos hb hcb, show b + (c - b) = c by ring]
    exact div_ne_zero
      (mul_ne_zero (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hb))
        (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hcb)))
      (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hc_re))
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n) *
      ((t : ℂ) ^ (b + 2 * (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦ by
    have hbn : 0 < (b + (2 * n : ℕ)).re := by
      rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
    have hbi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hbn hcb)
    exact (hbi.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo).const_mul _
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hcb⟩
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    have hx_norm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
    have hC : Summable (fun n : ℕ ↦
        ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n‖) := by
      have h := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a)
        hx_norm).summable.norm
      refine h.congr fun n ↦ ?_
      have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
      have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [show (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) = Ring.multichoose a n from
        (div_eq_iff hn).mpr (by rw [← hmc, mul_comm])]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hC.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)))
    have hnorm_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖F n t‖ ≤ ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n‖ *
          (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) := fun t ht ↦ by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h2re : ((2 : ℂ) * (n : ℂ)).re = 2 * (n : ℝ) := by norm_num
      have hre_all : (b + 2 * (n : ℂ) - 1).re = b.re + 2 * (n : ℝ) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, h2re]
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        Complex.norm_cpow_eq_rpow_re_of_pos h1t, hre_all, Complex.sub_re]
      have ht_pow : t ^ (b.re + 2 * (n : ℝ) - 1) ≤ t ^ (b.re - 1) := by
        rw [show b.re + 2 * (n : ℝ) - 1 = (b.re - 1) + (2 * n : ℕ) by push_cast; ring,
          Real.rpow_add ht.1, Real.rpow_natCast]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2.le)
      have h1t_nn : 0 ≤ (1 - t) ^ ((c - b).re - 1) := Real.rpow_nonneg h1t.le _
      have hcb_re : c.re - b.re - 1 = (c - b).re - 1 := by simp
      rw [hcb_re, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ht_pow h1t_nn)
          (norm_nonneg ((x : ℂ) ^ n)))
        (norm_nonneg ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ)))
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n‖ *
              (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1)) :=
          setIntegral_mono_on (hF_int n).norm (hreal_int.const_mul _) measurableSet_Ioo hnorm_le
      _ = ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n‖ *
            ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) :=
          integral_const_mul _ _
  have htsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n t) =
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
          (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a) := fun t ht ↦ by
    have htz : ‖(t : ℂ) ^ 2 * (x : ℂ)‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_real, Real.norm_of_nonneg hx0]
      exact (mul_le_of_le_one_left hx0 (pow_le_one₀ ht.1.le ht.2.le)).trans_lt hx1
    have hbin : HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) *
          ((t : ℂ) ^ 2 * (x : ℂ)) ^ n) ((1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a)) := by
      have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) htz
      rw [one_div, ← Complex.cpow_neg] at h
      refine h.congr_fun fun n ↦ ?_
      have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
      have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [show (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) = Ring.multichoose a n from
        (div_eq_iff hn).mpr (by rw [← hmc, mul_comm])]
    have hs := hbin.mul_left ((t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1))
    refine (hs.congr_fun fun n ↦ ?_).tsum_eq
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hcpow : (t : ℂ) ^ (b - 1) * ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ (b + 2 * (n : ℂ) - 1) := by
      rw [← pow_mul, ← cpow_natCast (t : ℂ) (2 * n), ← cpow_add _ _ ht_ne]
      congr 1; push_cast; ring
    dsimp only [F]
    rw [mul_pow, ← hcpow]; ring
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
          (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo hpointwise
  rw [hint_eq] at htsum_int
  have hscaled := htsum_int.mul_left (Complex.betaIntegral b (c - b))⁻¹
  have hclausen_sum := hasSum_clausenHypergeom (a₁ := a) (a₂ := b / 2) (a₃ := (b + 1) / 2)
    hc1_ne hc2_ne (by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1)
  refine hclausen_sum.unique (hscaled.congr_fun fun n ↦ ?_)
  have hFn_int : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
      ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n) *
        Complex.betaIntegral (b + 2 * (n : ℂ)) (c - b) := by
    dsimp only [F]
    rw [integral_const_mul]; congr 1
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  have hpc : (ascPochhammer ℂ (2 * n)).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    exact hc_ne k (by linear_combination hk)
  have hratio := clausen_pochhammer_ratio b c n hpc
  rw [hFn_int, betaIntegral_add_two_mul_left hb hcb n]
  calc (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b / 2) *
          (ascPochhammer ℂ n).eval ((b + 1) / 2) /
        ((ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
          (n.factorial : ℂ)) * (x : ℂ) ^ n
      = ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n) *
          (((ascPochhammer ℂ n).eval (b / 2) * (ascPochhammer ℂ n).eval ((b + 1) / 2)) /
            ((ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2))) := by
        ring
    _ = ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n) *
          ((ascPochhammer ℂ (2 * n)).eval b / (ascPochhammer ℂ (2 * n)).eval c) := by
        rw [hratio]
    _ = (Complex.betaIntegral b (c - b))⁻¹ *
          ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * (x : ℂ) ^ n *
            ((ascPochhammer ℂ (2 * n)).eval b / (ascPochhammer ℂ (2 * n)).eval c *
              Complex.betaIntegral b (c - b))) := by
        field_simp [hB_ne]

/-- **Driver–Johnston unit-argument `${}_3F_2(1)` summation** in the Euler-integral regime
`0 < b.re`, `0 < (c - b).re`, and `0 < (c - a - b).re`. -/
theorem clausenHypergeom_driver_johnston_of_re_pos {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        gaussHypergeomCont a b (c - a) (-1) := by
  have hc_re : 0 < c.re := by linarith [Complex.sub_re c b]
  have hca_re : 0 < (c - a).re := by linarith [Complex.sub_re (c - a) b]
  have hc1_ne : ∀ n : ℕ, c / 2 + n ≠ 0 :=
    add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
  have hc2_ne : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0 :=
    add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖clausenUnitCoeff a b c n‖) :=
    summable_norm_clausenUnitCoeff hc1_ne hc2_ne hcab
  have hLHS_lim : Tendsto
      (fun x : ℝ ↦ clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) (x : ℂ))
      (𝓝[<] (1 : ℝ))
      (𝓝 (clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1)) := by
    rw [clausenHypergeom_one_eq_tsum]
    have hev : (fun x : ℝ ↦
          clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) (x : ℂ)) =ᶠ[𝓝[<] 1]
        fun x : ℝ ↦ ∑' n : ℕ, clausenUnitCoeff a b c n * (x : ℂ) ^ n := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x _
      rw [clausenHypergeom_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      simp [clausenUnitCoeff_def]
    refine (tendsto_tsum_of_dominated_convergence hsum_norm
      (fun n ↦ ?_) ?_).congr' hev.symm
    · have hcont : ContinuousAt (fun x : ℝ ↦ clausenUnitCoeff a b c n * (x : ℂ) ^ n) 1 :=
        continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt).pow n)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  let G : ℝ → ℝ → ℂ := fun x t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a)
  let g : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (-a)
  set C_maj : ℝ := max 1 ((2 : ℝ) ^ (-a.re))
  set exp_right : ℝ := min ((c - b).re - 1) ((c - a - b).re - 1)
  have hexp_right : 0 < exp_right + 1 := by
    have h1 : 0 < ((c - b).re - 1) + 1 := by linarith
    have h2 : 0 < ((c - a - b).re - 1) + 1 := by linarith
    rcases le_total ((c - b).re - 1) ((c - a - b).re - 1) with h | h
    · change 0 < min ((c - b).re - 1) ((c - a - b).re - 1) + 1
      rw [min_eq_left h]; exact h1
    · change 0 < min ((c - b).re - 1) ((c - a - b).re - 1) + 1
      rw [min_eq_right h]; exact h2
  let bound : ℝ → ℝ := fun t ↦ C_maj * (t ^ (b.re - 1) * (1 - t) ^ exp_right)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hexp_right⟩
    exact (h.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioo).const_mul C_maj
  have hG_meas : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (G x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a)) (Set.uIcc 0 1) := by
      refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
      have hnorm : ‖-((t : ℂ) ^ 2 * (x : ℂ))‖ < 1 := by
        rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1,
          Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        exact (mul_le_of_le_one_left hx.1.le (pow_le_one₀ ht.1 ht.2)).trans_lt hx.2
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
    have hint := ((Complex.betaIntegral_convergent hb hcb).mul_continuousOn hcont)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
    exact (hint.congr_fun (fun t _ ↦ by dsimp only [G]; push_cast; rfl)
      measurableSet_Ioo).aestronglyMeasurable
  have hG_bound : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖G x t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_le1 : 1 - t ≤ 1 := by linarith [ht.1]
    have htx_pos : 0 < 1 - t ^ 2 * x := by nlinarith [ht.1, ht.2, hx.1, hx.2, sq_nonneg t]
    have htx_le1 : 1 - t ^ 2 * x ≤ 1 := by nlinarith [ht.1, ht.2, hx.1, hx.2, sq_nonneg t]
    have htx_ge : 1 - t ≤ 1 - t ^ 2 * x := by
      have h1 : t ^ 2 * x ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) hx.2.le
      have h2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
      linarith
    have hpow_le : (1 - t ^ 2 * x) ^ (-a.re) ≤
        C_maj * (1 - t) ^ (exp_right - ((c - b).re - 1)) := by
      rcases le_or_gt (-a.re) 0 with hle | hgt
      · have h1 : (1 - t ^ 2 * x) ^ (-a.re) ≤ (1 - t) ^ (-a.re) :=
          Real.rpow_le_rpow_of_nonpos h1t htx_ge hle
        have h2 : (1 - t) ^ (-a.re) ≤ (1 - t) ^ (exp_right - ((c - b).re - 1)) := by
          refine Real.rpow_le_rpow_of_exponent_ge h1t h1t_le1 ?_
          have hle2 : exp_right ≤ (c - a - b).re - 1 := min_le_right _ _
          have hsub : (c - a - b).re = (c - b).re - a.re := by
            simp only [Complex.sub_re]; ring
          linarith
        exact h1.trans (h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg h1t.le _)
          (le_max_left _ _)))
      · have h1 : (1 - t ^ 2 * x) ^ (-a.re) ≤ 1 := Real.rpow_le_one htx_pos.le htx_le1 hgt.le
        have h2 : (1 : ℝ) ≤ (1 - t) ^ (exp_right - ((c - b).re - 1)) := by
          refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t h1t_le1 ?_
          linarith [min_le_left ((c - b).re - 1) ((c - a - b).re - 1)]
        exact (h1.trans h2).trans (le_mul_of_one_le_left (Real.rpow_nonneg h1t.le _)
          (le_max_left _ _))
    dsimp only [G, bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      Complex.norm_cpow_eq_rpow_re_of_pos h1t,
      show (1 : ℂ) - (t : ℂ) ^ 2 * (x : ℂ) = ((1 - t ^ 2 * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos htx_pos]
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
    have hnn_prod : 0 ≤ t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _)
    calc t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) * (1 - t ^ 2 * x) ^ (-a.re)
        ≤ t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) *
            (C_maj * (1 - t) ^ (exp_right - ((c - b).re - 1))) :=
          mul_le_mul_of_nonneg_left hpow_le hnn_prod
      _ = C_maj * (t ^ (b.re - 1) *
            ((1 - t) ^ ((c - b).re - 1) * (1 - t) ^ (exp_right - ((c - b).re - 1)))) := by ring
      _ = C_maj * (t ^ (b.re - 1) * (1 - t) ^ exp_right) := by
          rw [← Real.rpow_add h1t, add_sub_cancel]
  have hG_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun x : ℝ ↦ G x t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - (t : ℂ) ^ 2 * (x : ℂ)) ^ (-a)) (1 : ℝ) :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by
        rw [show (1 : ℂ) - (t : ℂ) ^ 2 * ((1 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
        nlinarith [ht.1, ht.2]))
    have hval : (1 - (t : ℂ) ^ 2 * ((1 : ℝ) : ℂ)) ^ (-a) = ((1 - t ^ 2 : ℝ) : ℂ) ^ (-a) := by
      congr 1; push_cast; ring
    exact tendsto_const_nhds.mul (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hRHS_lim := (tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound
    hbound_int hG_lim).const_mul (Complex.betaIntegral b (c - b))⁻¹
  have hev_RHS : (fun x : ℝ ↦
        clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) (x : ℂ)) =ᶠ[𝓝[<] 1]
      fun x : ℝ ↦ (Complex.betaIntegral b (c - b))⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1, G x t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact clausenHypergeom_of_real_lt_one_eq_betaIntegral hx.1.le hx.2 hb hcb
  have hlim_eq := tendsto_nhds_unique (hLHS_lim.congr' hev_RHS) hRHS_lim
  rw [hlim_eq]
  have hg_eq : (∫ t in Set.Ioo (0 : ℝ) 1, g t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * ((1 + t : ℝ) : ℂ) ^ (-a) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hsplit : ((1 - t ^ 2 : ℝ) : ℂ) ^ (-a) =
        ((1 - t : ℝ) : ℂ) ^ (-a) * ((1 + t : ℝ) : ℂ) ^ (-a) := by
      rw [show (1 - t ^ 2 : ℝ) = (1 - t) * (1 + t) by ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg h1t.le h1pt.le]
    have h1t_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t.ne'
    dsimp only [g]
    rw [hsplit]
    calc (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
          (((1 - t : ℝ) : ℂ) ^ (-a) * ((1 + t : ℝ) : ℂ) ^ (-a))
        = (t : ℂ) ^ (b - 1) * (((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
            ((1 - t : ℝ) : ℂ) ^ (-a)) * ((1 + t : ℝ) : ℂ) ^ (-a) := by ring
      _ = (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) *
            ((1 + t : ℝ) : ℂ) ^ (-a) := by
          rw [← Complex.cpow_add _ _ h1t_ne]; congr 3; ring
  have h2f1 := gaussHypergeomCont_neg_one_eq_gamma_mul_betaIntegral (a := a) (b := b) (c := c - a)
    hb (by simpa [sub_sub] using hcab)
  have hGca_ne : Complex.Gamma (c - a) ≠ 0 :=
    Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hca_re)
  have hGb_ne : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hb)
  have hGcab_ne : Complex.Gamma (c - a - b) ≠ 0 :=
    Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hcab)
  have hGcb_ne : Complex.Gamma (c - b) ≠ 0 :=
    Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hcb)
  have hGc_ne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hc_re)
  have hint_val : (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - b - 1) * ((1 + t : ℝ) : ℂ) ^ (-a)) =
      Complex.Gamma b * Complex.Gamma (c - a - b) / Complex.Gamma (c - a) *
        gaussHypergeomCont a b (c - a) (-1) := by
    rw [show c - a - b - 1 = (c - a) - b - 1 by ring, h2f1]
    field_simp [hGca_ne, hGb_ne, hGcab_ne]
  rw [hg_eq, hint_val, betaIntegral_eq_gamma_div_of_re_pos hb hcb, show b + (c - b) = c by ring,
    inv_div]
  field_simp [hGca_ne, hGb_ne, hGcab_ne, hGcb_ne, hGc_ne]

private lemma ascPochhammer_eval_add {K : Type*} [CommRing K] (x : K) (m k : ℕ) :
    (ascPochhammer K (m + k)).eval x =
      (ascPochhammer K m).eval x * (ascPochhammer K k).eval (x + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

private lemma differentiableOn_tsum_clausenUnitCoeff_second (a c : ℂ)
    (hc₁ : ∀ n : ℕ, c / 2 + n ≠ 0) (hc₂ : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0)
    (p : ℕ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, clausenUnitCoeff a w c n / ((n : ℂ) + 1) ^ p)
      {w : ℂ | w.re < (c - a).re + p} := by
  let U : Set ℂ := {w : ℂ | w.re < (c - a).re + p}
  intro z₀ hz₀
  set M_lim : ℝ := (c - a).re + p
  have hz₀_re : z₀.re < M_lim := hz₀
  set δ : ℝ := (M_lim - z₀.re) / 3 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  set B₀ : ℝ := z₀.re + δ with hB₀_def
  set I₀ : ℝ := |z₀.im| + δ with hI₀_def
  have hB₀_lt : B₀ + δ < M_lim := by rw [hB₀_def, hδ_def]; linarith
  have hball_box : ∀ w ∈ Metric.ball z₀ δ, w.re ≤ B₀ ∧ |w.im| ≤ I₀ := fun w hw ↦ by
    have hlt := mem_ball_iff_norm.mp hw
    have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ :=
      (Complex.abs_re_le_norm (w - z₀)).trans_eq' (by simp)
    have h2 : |w.im - z₀.im| ≤ ‖w - z₀‖ :=
      (Complex.abs_im_le_norm (w - z₀)).trans_eq' (by simp)
    rw [abs_le] at h1 h2
    exact ⟨by linarith, abs_le.mpr ⟨by linarith [neg_abs_le z₀.im],
      by linarith [le_abs_self z₀.im]⟩⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ,
      (1 + 2 * δ ≤ B₀ + (2 * N₀ : ℝ)) ∧ (I₀ ^ 2 ≤ 2 * δ * (B₀ + (2 * N₀ : ℝ))) := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (1 + 2 * δ - B₀) (I₀ ^ 2 / (2 * δ) - B₀))
    refine ⟨K₀, ?_, ?_⟩
    · have hK1 : 1 + 2 * δ - B₀ < (K₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₀
      have hK_nn : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
      linarith
    · have hK2 : I₀ ^ 2 / (2 * δ) - B₀ < (K₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK₀
      have hK_nn : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
      have h2δ : 0 < 2 * δ := by positivity
      have hmul : I₀ ^ 2 < 2 * δ * (B₀ + (K₀ : ℝ)) := by
        have h1 : I₀ ^ 2 / (2 * δ) < B₀ + (K₀ : ℝ) := by linarith
        exact (div_lt_iff₀ h2δ).mp h1 |>.trans_eq (mul_comm _ _)
      nlinarith
  have hstep_le : ∀ w ∈ Metric.ball z₀ δ, ∀ k ≥ 2 * N₀,
      ‖w + (k : ℂ)‖ ≤ (B₀ + δ) + (k : ℝ) := fun w hw k hk ↦ by
    have hbox := hball_box w hw
    have hk_ge : (2 * N₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hBk : 0 ≤ B₀ + (k : ℝ) := by linarith [hN₀.1]
    have hI2 : w.im ^ 2 ≤ 2 * δ * (B₀ + (k : ℝ)) := by
      have him2 : w.im ^ 2 ≤ I₀ ^ 2 := by nlinarith [abs_le.mp hbox.2, hI₀_def]
      nlinarith [hN₀.2]
    have hre2 : (w.re + (k : ℝ)) ^ 2 ≤ (B₀ + (k : ℝ)) ^ 2 := by
      have hlt := mem_ball_iff_norm.mp hw
      have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ :=
        (Complex.abs_re_le_norm (w - z₀)).trans_eq' (by simp)
      have hlow : z₀.re - δ ≤ w.re := by linarith [abs_le.mp h1]
      have hk_ge' : (2 * N₀ : ℝ) ≤ k := by exact_mod_cast hk
      have hnonneg_sum : 0 ≤ w.re + (k : ℝ) := by
        have h1 : 1 + 2 * δ ≤ z₀.re + δ + (2 * N₀ : ℝ) := by simpa [hB₀_def] using hN₀.1
        linarith
      nlinarith [hbox.1]
    have hsq : ‖w + (k : ℂ)‖ ^ 2 ≤ ((B₀ + δ) + (k : ℝ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, add_zero]
      nlinarith
    nlinarith [norm_nonneg (w + (k : ℂ)), hδ_pos]
  let B₁ : ℝ := B₀ + δ + (2 * N₀ : ℝ)
  have hB₁_pos : 0 < B₁ := by linarith [hN₀.1]
  let R_box : ℝ := ‖z₀‖ + δ
  have hR_box_nn : 0 ≤ R_box := by positivity
  let C_pre : ℝ := (ascPochhammer ℝ (2 * N₀)).eval R_box
  have hC_pre_nn : 0 ≤ C_pre := by
    dsimp only [C_pre]; clear hstep_le hball_box hN₀
    induction (2 * N₀) with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpre_bound : ∀ w ∈ Metric.ball z₀ δ,
      ‖(ascPochhammer ℂ (2 * N₀)).eval w‖ ≤ C_pre := fun w hw ↦ by
    have hw_le : ‖w‖ ≤ R_box := (norm_le_norm_add_norm_sub' w z₀).trans
      (by rw [add_comm]; linarith [mem_ball_iff_norm.mp hw])
    refine (norm_ascPochhammer_eval_le w (2 * N₀)).trans ?_
    change (ascPochhammer ℝ (2 * N₀)).eval ‖w‖ ≤ (ascPochhammer ℝ (2 * N₀)).eval R_box
    clear hstep_le hball_box hN₀ hw
    induction (2 * N₀) with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hnn : 0 ≤ (ascPochhammer ℝ k).eval ‖w‖ := by
        clear ih hw_le; induction k with
        | zero => simp
        | succ m ihm => rw [ascPochhammer_succ_eval]; exact mul_nonneg ihm (by positivity)
      exact mul_le_mul ih (by linarith) (by positivity) (hnn.trans ih)
  have htail_bound : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z₀ δ →
      ‖(ascPochhammer ℂ (2 * m)).eval (w + ((2 * N₀ : ℕ) : ℂ))‖ ≤
        (ascPochhammer ℝ (2 * m)).eval B₁ := fun m w hw ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        norm_mul, norm_mul]
      have h1 : ‖w + ((2 * N₀ : ℕ) : ℂ) + (2 * m : ℕ)‖ ≤ B₁ + (2 * m : ℕ) := by
        rw [add_assoc, ← Nat.cast_add]
        simpa [B₁, add_assoc] using hstep_le w hw (2 * N₀ + 2 * m) (by omega)
      have h2 : ‖w + ((2 * N₀ : ℕ) : ℂ) + ((2 * m + 1 : ℕ) : ℂ)‖ ≤
          B₁ + ((2 * m + 1 : ℕ) : ℝ) := by
        rw [add_assoc, ← Nat.cast_add]
        simpa [B₁, add_assoc] using hstep_le w hw (2 * N₀ + (2 * m + 1)) (by omega)
      have hnn1 : 0 ≤ (ascPochhammer ℝ (2 * m)).eval B₁ := by
        clear ih h1 h2; induction (2 * m) with
        | zero => simp
        | succ k ihk =>
          rw [ascPochhammer_succ_eval]
          exact mul_nonneg ihk (by linarith [hB₁_pos, Nat.cast_nonneg (α := ℝ) k])
      have hb1_nn : 0 ≤ B₁ + (2 * m : ℕ) := by positivity
      exact mul_le_mul (mul_le_mul ih h1 (norm_nonneg _) hnn1) h2 (norm_nonneg _)
        (mul_nonneg hnn1 hb1_nn)
  let F : ℕ → ℂ → ℂ := fun n w ↦ clausenUnitCoeff a w c n / ((n : ℂ) + 1) ^ p
  let M : ℕ → ℝ := fun n ↦
    if n < N₀ then
      (‖(ascPochhammer ℂ n).eval a‖ * (ascPochhammer ℝ (2 * n)).eval R_box) /
        ((4 : ℝ) ^ n * ‖(ascPochhammer ℂ n).eval (c / 2) *
          (ascPochhammer ℂ n).eval ((c + 1) / 2) * (n.factorial : ℂ)‖ * ((n : ℝ) + 1) ^ p)
    else
      C_pre * (‖(ascPochhammer ℂ n).eval a‖ * (ascPochhammer ℝ (2 * (n - N₀))).eval B₁) /
        ((4 : ℝ) ^ n * ‖(ascPochhammer ℂ n).eval (c / 2) *
          (ascPochhammer ℂ n).eval ((c + 1) / 2) * (n.factorial : ℂ)‖ * ((n : ℝ) + 1) ^ p)
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball z₀ δ → ‖F n w‖ ≤ M n := fun n w hw ↦ by
    have hn_den : ‖(n : ℂ) + 1‖ ^ p = ((n : ℝ) + 1) ^ p := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hnum_eq : ‖(ascPochhammer ℂ n).eval (w / 2)‖ *
          ‖(ascPochhammer ℂ n).eval ((w + 1) / 2)‖ =
        ‖(ascPochhammer ℂ (2 * n)).eval w‖ / (4 : ℝ) ^ n := by
      have hdup := ascPochhammer_two_mul w n
      rw [hdup, norm_mul, norm_mul, norm_pow]
      have h4_norm : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
      rw [h4_norm]
      field_simp [pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)]
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    dsimp only [F, M, clausenUnitCoeff_def]
    rw [norm_div, norm_pow, hn_den, norm_div, norm_mul, norm_mul, mul_assoc, hnum_eq]
    split_ifs with hn
    · have hw_le : ‖w‖ ≤ R_box := (norm_le_norm_add_norm_sub' w z₀).trans
        (by rw [add_comm]; linarith [mem_ball_iff_norm.mp hw])
      have h2n_le : ‖(ascPochhammer ℂ (2 * n)).eval w‖ ≤ (ascPochhammer ℝ (2 * n)).eval R_box := by
        refine (norm_ascPochhammer_eval_le w (2 * n)).trans ?_
        clear hstep_le hball_box hN₀ hw hn hpre_bound htail_bound
        induction (2 * n) with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
          have hnn : 0 ≤ (ascPochhammer ℝ k).eval ‖w‖ := by
            clear ih hw_le; induction k with
            | zero => simp
            | succ m ihm =>
              rw [ascPochhammer_succ_eval]; exact mul_nonneg ihm (by positivity)
          exact mul_le_mul ih (by linarith) (by positivity) (hnn.trans ih)
      let D := ‖(ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
          (n.factorial : ℂ)‖
      have hdiv_eq : ‖(ascPochhammer ℂ n).eval a‖ * (‖(ascPochhammer ℂ (2 * n)).eval w‖ /
            (4 : ℝ) ^ n) / D / ((n : ℝ) + 1) ^ p =
          ‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ (2 * n)).eval w‖ /
            ((4 : ℝ) ^ n * D * ((n : ℝ) + 1) ^ p) := by ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2n_le (norm_nonneg _))
        (by positivity)
    · have h2n_eq : 2 * n = 2 * N₀ + 2 * (n - N₀) := by omega
      have hsplit : (ascPochhammer ℂ (2 * n)).eval w =
          (ascPochhammer ℂ (2 * N₀)).eval w *
            (ascPochhammer ℂ (2 * (n - N₀))).eval (w + ((2 * N₀ : ℕ) : ℂ)) := by
        rw [h2n_eq, ascPochhammer_eval_add]
      have h2n_le : ‖(ascPochhammer ℂ (2 * n)).eval w‖ ≤
          C_pre * (ascPochhammer ℝ (2 * (n - N₀))).eval B₁ := by
        rw [hsplit, norm_mul]
        exact mul_le_mul (hpre_bound w hw) (htail_bound (n - N₀) w hw) (norm_nonneg _) hC_pre_nn
      let D := ‖(ascPochhammer ℂ n).eval (c / 2) * (ascPochhammer ℂ n).eval ((c + 1) / 2) *
          (n.factorial : ℂ)‖
      have hdiv_eq : ‖(ascPochhammer ℂ n).eval a‖ * (‖(ascPochhammer ℂ (2 * n)).eval w‖ /
            (4 : ℝ) ^ n) / D / ((n : ℝ) + 1) ^ p =
          ‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ (2 * n)).eval w‖ /
            ((4 : ℝ) ^ n * D * ((n : ℝ) + 1) ^ p) := by ring
      rw [hdiv_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖(ascPochhammer ℂ n).eval a‖ * ‖(ascPochhammer ℂ (2 * n)).eval w‖
          ≤ ‖(ascPochhammer ℂ n).eval a‖ * (C_pre * (ascPochhammer ℝ (2 * (n - N₀))).eval B₁) :=
            mul_le_mul_of_nonneg_left h2n_le (norm_nonneg _)
        _ = C_pre * (‖(ascPochhammer ℂ n).eval a‖ *
              (ascPochhammer ℝ (2 * (n - N₀))).eval B₁) := by ring
  have hM_sum : Summable M := by
    rw [← summable_nat_add_iff N₀]
    have hpoch_real_cast : ∀ (r : ℝ) (k : ℕ),
        (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
      intro r k; induction k with
      | zero => simp
      | succ j ihj =>
        simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_natCast, ihj]
    have hc1_N : ∀ m : ℕ, (c / 2 + (N₀ : ℂ)) + m ≠ 0 := fun m ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hc₁ (N₀ + m)
    have hc2_N : ∀ m : ℕ, ((c + 1) / 2 + (N₀ : ℂ)) + m ≠ 0 := fun m ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hc₂ (N₀ + m)
    have hfac_eq : ∀ m : ℕ, ((m + N₀).factorial : ℂ) =
        (N₀.factorial : ℂ) * (ascPochhammer ℂ m).eval ((N₀ : ℂ) + 1) := fun m ↦ by
      rw [add_comm m N₀]
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Nat.factorial_succ, ascPochhammer_succ_eval, Nat.cast_mul, ihk]
        push_cast; ring
    let C_fac : ℂ := ((ascPochhammer ℂ N₀).eval a / ((N₀.factorial : ℂ) * (4 : ℂ) ^ N₀ *
        (ascPochhammer ℂ N₀).eval (c / 2) * (ascPochhammer ℂ N₀).eval ((c + 1) / 2)))
    let g_term : ℕ → ℂ := fun m ↦ C_fac *
      (((ascPochhammer ℂ m).eval (a + N₀) / (ascPochhammer ℂ m).eval ((N₀ : ℂ) + 1)) *
        ((ascPochhammer ℂ m).eval ((B₁ : ℂ) / 2) /
          (ascPochhammer ℂ m).eval (c / 2 + (N₀ : ℂ))) *
        ((ascPochhammer ℂ m).eval (((B₁ + 1) / 2 : ℝ) : ℂ) /
          (ascPochhammer ℂ m).eval ((c + 1) / 2 + (N₀ : ℂ)))) /
      ((m + N₀ : ℂ) + 1) ^ p
    have hM_eq : (fun m : ℕ ↦ M (m + N₀)) = fun m : ℕ ↦ C_pre * ‖g_term m‖ := by
      ext m
      have hm_lt : ¬(m + N₀ < N₀) := by omega
      have hB_nn : 0 ≤ (ascPochhammer ℝ (2 * m)).eval B₁ := by
        clear hstep_le hball_box hN₀ hF_le
        induction (2 * m) with
        | zero => simp
        | succ k ihk => rw [ascPochhammer_succ_eval]; exact mul_nonneg ihk (by positivity)
      have ha_split : (ascPochhammer ℂ (m + N₀)).eval a =
          (ascPochhammer ℂ N₀).eval a * (ascPochhammer ℂ m).eval (a + N₀) := by
        rw [add_comm m N₀, ascPochhammer_eval_add]
      have hc1_split : (ascPochhammer ℂ (m + N₀)).eval (c / 2) =
          (ascPochhammer ℂ N₀).eval (c / 2) * (ascPochhammer ℂ m).eval (c / 2 + N₀) := by
        rw [add_comm m N₀, ascPochhammer_eval_add]
      have hc2_split : (ascPochhammer ℂ (m + N₀)).eval ((c + 1) / 2) =
          (ascPochhammer ℂ N₀).eval ((c + 1) / 2) *
            (ascPochhammer ℂ m).eval ((c + 1) / 2 + N₀) := by
        rw [add_comm m N₀, ascPochhammer_eval_add]
      have hB_dup : (((ascPochhammer ℝ (2 * m)).eval B₁ : ℝ) : ℂ) =
          (4 : ℂ) ^ m * (ascPochhammer ℂ m).eval ((B₁ : ℂ) / 2) *
            (ascPochhammer ℂ m).eval (((B₁ + 1) / 2 : ℝ) : ℂ) := by
        rw [ascPochhammer_two_mul B₁ m]
        push_cast
        rw [hpoch_real_cast (B₁ / 2) m, hpoch_real_cast ((B₁ + 1) / 2) m]
        push_cast; rfl
      dsimp only [M]
      simp only [hm_lt, ↓reduceIte, Nat.add_sub_cancel]
      have hB_norm : (ascPochhammer ℝ (2 * m)).eval B₁ =
          ‖(((ascPochhammer ℝ (2 * m)).eval B₁ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hB_nn]
      have hn_den : (((m + N₀ : ℕ) : ℝ) + 1) ^ p = ‖(((m + N₀ : ℕ) : ℂ) + 1) ^ p‖ := by
        rw [norm_pow, show ((m + N₀ : ℕ) : ℂ) + 1 = ((((m + N₀ : ℕ) : ℝ) + 1 : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h4_norm : (4 : ℝ) ^ (m + N₀) = ‖(4 : ℂ) ^ (m + N₀)‖ := by
        rw [norm_pow, Complex.norm_ofNat]
      dsimp only [g_term, C_fac]
      rw [hB_norm, hB_dup, hn_den, h4_norm, Nat.cast_add, ha_split, hc1_split, hc2_split,
        hfac_eq m]
      simp only [norm_mul, norm_div]
      rw [mul_div_assoc]
      congr 1
      have h4m_ne : ‖(4 : ℂ) ^ m‖ ≠ 0 := by norm_num
      rw [pow_add, norm_mul]
      have hfactor : ∀ aN am b1 b2 fN c1N c1m c2N c2m m1 p_n f4N : ℝ,
          aN * am * (‖(4 : ℂ) ^ m‖ * b1 * b2) /
              (‖(4 : ℂ) ^ m‖ * f4N * (c1N * c1m * (c2N * c2m) * (fN * m1)) * p_n) =
            aN / (fN * f4N * c1N * c2N) * (am / m1 * (b1 / c1m) * (b2 / c2m)) / p_n := by
        intro aN am b1 b2 fN c1N c1m c2N c2m m1 p_n f4N
        rw [show aN * am * (‖(4 : ℂ) ^ m‖ * b1 * b2) =
              ‖(4 : ℂ) ^ m‖ * (aN * am * b1 * b2) by ring,
          show ‖(4 : ℂ) ^ m‖ * f4N * (c1N * c1m * (c2N * c2m) * (fN * m1)) * p_n =
              ‖(4 : ℂ) ^ m‖ * (f4N * c1N * c1m * c2N * c2m * fN * m1 * p_n) by ring,
          mul_div_mul_left _ _ h4m_ne]
        ring
      exact hfactor _ _ _ _ _ _ _ _ _ _ _ _
    rw [hM_eq]
    refine Summable.mul_left C_pre ?_
    by_cases ha_neg : ∃ k : ℕ, a + (N₀ : ℂ) = -k
    · obtain ⟨k, hk⟩ := ha_neg
      refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun m hm ↦ ?_
      have hkm : k < m := by rw [Finset.mem_range, not_lt] at hm; omega
      have h0 : (ascPochhammer ℂ m).eval (a + (N₀ : ℂ)) = 0 := by
        rw [hk]; exact ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkm
      simp [g_term, h0]
    · push Not at ha_neg
      have hB_pos1 : ∀ k : ℕ, (B₁ : ℂ) / 2 ≠ -k :=
        ne_neg_natCast_of_re_pos (by simp [hB₁_pos])
      have hB_pos2 : ∀ k : ℕ, (((B₁ + 1) / 2 : ℝ) : ℂ) ≠ -k :=
        ne_neg_natCast_of_re_pos (by simp; linarith)
      have hN1_pos : ∀ m : ℕ, ((N₀ : ℂ) + 1) + m ≠ 0 :=
        add_natCast_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) N₀])
      let C_tot : ℂ := C_fac *
        ((Complex.Gamma ((N₀ : ℂ) + 1) / Complex.Gamma (a + N₀)) *
          (Complex.Gamma (c / 2 + N₀) / Complex.Gamma ((B₁ : ℂ) / 2)) *
          (Complex.Gamma ((c + 1) / 2 + N₀) / Complex.Gamma (((B₁ + 1) / 2 : ℝ) : ℂ)))
      have heq1 := isEquivalent_pochhammer_div_pochhammer ha_neg hN1_pos
      have heq2 := isEquivalent_pochhammer_div_pochhammer hB_pos1 hc1_N
      have heq3 := isEquivalent_pochhammer_div_pochhammer hB_pos2 hc2_N
      have heq_num := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ C_fac)).mul
        ((heq1.mul heq2).mul heq3)
      have hden_p : (fun m : ℕ ↦ ((m + N₀ : ℂ) + 1) ^ p) ~[atTop] fun m : ℕ ↦ (m : ℂ) ^ p := by
        refine Asymptotics.isEquivalent_of_tendsto_one ?_
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℂ) + ((N₀ : ℂ) + 1) / (m : ℂ)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun m : ℕ ↦ (m : ℂ)⁻¹) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have h : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
            simpa [norm_inv, Complex.norm_natCast] using h
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        have hpow : Tendsto (fun m : ℕ ↦ ((1 : ℂ) + ((N₀ : ℂ) + 1) / (m : ℂ)) ^ p)
            atTop (𝓝 1) := by
          simpa using h1.pow p
        refine hpow.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with m hm
        have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        simp only [Pi.div_apply, ← div_pow]
        congr 1; field_simp [hm']; ring
      have heq_all := (heq_num.div hden_p).congr_right (by
        filter_upwards [eventually_ne_atTop 0] with m hm
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        simp only [Pi.div_apply, Pi.mul_apply]
        have hpow_eq : (m : ℂ) ^ ((a + N₀) - ((N₀ : ℂ) + 1)) *
              (m : ℂ) ^ ((B₁ / 2 : ℂ) - (c / 2 + N₀)) *
              (m : ℂ) ^ ((((B₁ + 1) / 2 : ℝ) : ℂ) - ((c + 1) / 2 + N₀)) / (m : ℂ) ^ p =
            (m : ℂ) ^ (a + ((B₀ + δ : ℝ) : ℂ) - c - 1 - p) := by
          rw [← cpow_add _ _ hm_ne, ← cpow_add _ _ hm_ne, ← cpow_natCast (m : ℂ) p,
            ← cpow_sub _ _ hm_ne]
          congr 1
          simp only [B₁]; push_cast; ring
        calc C_fac *
              ((Complex.Gamma ((N₀ : ℂ) + 1) / Complex.Gamma (a + N₀) *
                  (m : ℂ) ^ (a + N₀ - ((N₀ : ℂ) + 1))) *
                (Complex.Gamma (c / 2 + N₀) / Complex.Gamma ((B₁ : ℂ) / 2) *
                  (m : ℂ) ^ ((B₁ / 2 : ℂ) - (c / 2 + N₀))) *
                (Complex.Gamma ((c + 1) / 2 + N₀) / Complex.Gamma (((B₁ + 1) / 2 : ℝ) : ℂ) *
                  (m : ℂ) ^ ((((B₁ + 1) / 2 : ℝ) : ℂ) - ((c + 1) / 2 + N₀)))) /
              (m : ℂ) ^ p
            = C_tot * ((m : ℂ) ^ ((a + N₀) - ((N₀ : ℂ) + 1)) *
                (m : ℂ) ^ ((B₁ / 2 : ℂ) - (c / 2 + N₀)) *
                (m : ℂ) ^ ((((B₁ + 1) / 2 : ℝ) : ℂ) - ((c + 1) / 2 + N₀)) /
                (m : ℂ) ^ p) := by dsimp only [C_tot]; ring
          _ = C_tot * (m : ℂ) ^ (a + ((B₀ + δ : ℝ) : ℂ) - c - 1 - p) := by rw [hpow_eq])
      have hexp : (a + ((B₀ + δ : ℝ) : ℂ) - c - 1 - p).re < -1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
          Complex.natCast_re] at hB₀_lt ⊢
        have : (c - a).re = c.re - a.re := Complex.sub_re c a
        linarith [hB₀_lt]
      have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left ‖C_tot‖
      have heq_g : g_term = (fun x : ℕ ↦ C_fac *
          ((ascPochhammer ℂ x).eval (a + N₀) / (ascPochhammer ℂ x).eval ((N₀ : ℂ) + 1) *
            ((ascPochhammer ℂ x).eval ((B₁ : ℂ) / 2) /
              (ascPochhammer ℂ x).eval (c / 2 + N₀)) *
            ((ascPochhammer ℂ x).eval (((B₁ + 1) / 2 : ℝ) : ℂ) /
              (ascPochhammer ℂ x).eval ((c + 1) / 2 + N₀))) /
          ((x + N₀ : ℂ) + 1) ^ p) := rfl
      refine summable_of_isBigO_nat hsum (heq_g ▸ heq_all.isBigO.norm_left.trans ?_)
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ne_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [one_mul, norm_mul, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hm_pos,
        Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hm_pos.le _))]
  have hdiff_poch : ∀ (k : ℕ), Differentiable ℂ (fun y : ℂ ↦ (ascPochhammer ℂ k).eval y) :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [show (fun y : ℂ ↦ (ascPochhammer ℂ (j + 1)).eval y) =
            fun y ↦ (ascPochhammer ℂ j).eval y * (y + j) from
          funext (ascPochhammer_succ_eval j)]
        exact ihj.mul (differentiable_id.add (differentiable_const _))
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball z₀ δ) := fun n w _ ↦ by
    have h1 := DifferentiableAt.comp (g := fun y ↦ (ascPochhammer ℂ n).eval y)
      (f := fun y : ℂ ↦ y / 2) w (hdiff_poch n _) (differentiableAt_id.div_const 2)
    have h2 := DifferentiableAt.comp (g := fun y ↦ (ascPochhammer ℂ n).eval y)
      (f := fun y : ℂ ↦ (y + 1) / 2) w (hdiff_poch n _)
      ((differentiableAt_id.add (differentiableAt_const 1)).div_const 2)
    dsimp only [F, clausenUnitCoeff_def]
    exact (((((differentiableAt_const _).mul h1).mul h2).div_const _).div_const
      _).differentiableWithinAt
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hM_sum hF_diff Metric.isOpen_ball
    hF_le
  exact (hdiff z₀ (Metric.mem_ball_self hδ_pos)).differentiableAt
    (Metric.ball_mem_nhds z₀ hδ_pos) |>.differentiableWithinAt

/-- **Driver–Johnston unit-argument `${}_3F_2(1)` summation** extended by analytic continuation in
`b` to all `a, b, c : ℂ` with `0 < c.re`, `0 < (c - a).re`, `0 < (c - b).re`, and
`0 < (c - a - b).re`. -/
theorem clausenHypergeom_driver_johnston {a b c : ℂ}
    (hc : 0 < c.re) (hca : 0 < (c - a).re) (hcb : 0 < (c - b).re)
    (hcab : 0 < (c - a - b).re) :
    clausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        gaussHypergeomCont a b (c - a) (-1) := by
  by_cases hb_pos : 0 < b.re
  · exact clausenHypergeom_driver_johnston_of_re_pos hb_pos hcb hcab
  · set M0 : ℝ := min c.re (c - a).re with hM0_def
    have hM0_pos : 0 < M0 := lt_min hc hca
    let U : Set ℂ := {w : ℂ | w.re < M0}
    have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    have hU_conv : Convex ℝ U := by
      intro x hx y hy u v hu hv huv
      have hx' : x.re < M0 := hx
      have hy' : y.re < M0 := hy
      change (u • x + v • y).re < M0
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hy'
      · rcases eq_or_lt_of_le hv with rfl | hv_pos
        · have hu1 : u = 1 := by linarith
          subst hu1; simpa using hx'
        · have h1 : u * x.re < u * M0 := mul_lt_mul_of_pos_left hx' hu_pos
          have h2 : v * y.re < v * M0 := mul_lt_mul_of_pos_left hy' hv_pos
          nlinarith
    have hU_pre : IsPreconnected U := hU_conv.isPreconnected
    have hb_mem : b ∈ U := by
      change b.re < min c.re (c - a).re
      rw [lt_min_iff]
      exact ⟨by linarith [Complex.sub_re c b], by linarith [Complex.sub_re (c - a) b]⟩
    set w0 : ℂ := ((M0 / 2 : ℝ) : ℂ)
    have hw0_mem : w0 ∈ U := by change M0 / 2 < M0; linarith
    have hw0_pos : 0 < w0.re := by change 0 < M0 / 2; linarith
    have hc1_ne : ∀ n : ℕ, c / 2 + n ≠ 0 :=
      add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
    have hc2_ne : ∀ n : ℕ, (c + 1) / 2 + n ≠ 0 :=
      add_natCast_ne_zero_of_re_pos (by rw [Complex.div_re]; norm_num; linarith)
    let f : ℂ → ℂ := fun w ↦
      clausenHypergeom a (w / 2) ((w + 1) / 2) (c / 2) ((c + 1) / 2) 1
    let g : ℂ → ℂ := fun w ↦
      (Complex.Gamma c * Complex.Gamma (c - a - w) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - w))) *
        gaussHypergeomCont a w (c - a) (-1)
    have hf_diff : DifferentiableOn ℂ f U := by
      have h := (differentiableOn_tsum_clausenUnitCoeff_second a c hc1_ne hc2_ne 0).mono
        (fun w (hw : w ∈ U) ↦ by
          have hw' : w.re < M0 := hw
          change w.re < (c - a).re + ((0 : ℕ) : ℝ)
          linarith [lt_of_lt_of_le hw' (min_le_right _ _)])
      refine h.congr fun w _ ↦ ?_
      dsimp only [f]
      rw [clausenHypergeom_one_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      simp
    have hg_diff : DifferentiableOn ℂ g U := by
      intro w hw
      have hw' : w.re < M0 := hw
      have hw_lt_c : 0 < (c - w).re := by
        rw [Complex.sub_re]; linarith [lt_of_lt_of_le hw' (min_le_left _ _)]
      have hw_lt_ca : 0 < (c - a - w).re := by
        rw [Complex.sub_re]; linarith [lt_of_lt_of_le hw' (min_le_right _ _)]
      have hG1 : DifferentiableAt ℂ (fun y ↦ Complex.Gamma (c - a - y)) w :=
        (Complex.differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hw_lt_ca)).comp w
          ((differentiableAt_const _).sub differentiableAt_id)
      have hG2 : DifferentiableAt ℂ (fun y ↦ Complex.Gamma (c - y)) w :=
        (Complex.differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hw_lt_c)).comp w
          ((differentiableAt_const _).sub differentiableAt_id)
      have hG2_ne : Complex.Gamma (c - w) ≠ 0 :=
        Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hw_lt_c)
      have h2f1 : DifferentiableAt ℂ (fun y ↦ gaussHypergeomCont a y (c - a) (-1)) w :=
        differentiable_gaussHypergeomCont_neg_one_second_param a hca w
      exact (((((differentiableAt_const _).mul hG1).div
        ((differentiableAt_const _).mul hG2)
        (mul_ne_zero (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hca)) hG2_ne)).mul
        h2f1)).differentiableWithinAt
    have hf_ana : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
    have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
    have hev : f =ᶠ[𝓝 w0] g := by
      have hw_pos_open : IsOpen {w : ℂ | 0 < w.re ∧ w.re < M0} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      refine Filter.eventually_of_mem (hw_pos_open.mem_nhds ⟨hw0_pos, hw0_mem⟩) fun w hw ↦ ?_
      exact clausenHypergeom_driver_johnston_of_re_pos hw.1
        (by rw [Complex.sub_re]; linarith [lt_of_lt_of_le hw.2 (min_le_left _ _)])
        (by rw [Complex.sub_re]; linarith [lt_of_lt_of_le hw.2 (min_le_right _ _)])
    exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_pre hw0_mem hev hb_mem

theorem tsum_clausenUnitCoeff {a b c : ℂ}
    (hc : 0 < c.re) (hca : 0 < (c - a).re) (hcb : 0 < (c - b).re)
    (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, clausenUnitCoeff a b c n) =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        gaussHypergeomCont a b (c - a) (-1) := by
  rw [← clausenHypergeom_one_eq_tsum]
  exact clausenHypergeom_driver_johnston hc hca hcb hcab

/-- **Real Driver–Johnston unit-argument `${}_3F_2(1)` summation**:
for `a, b, c : ℝ` with `0 < c`, `a < c`, `b < c`, and `a + b < c`,
`realClausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =`
`(Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))) * realGaussHypergeomCont a b (c - a) (-1)`. -/
theorem real_clausenHypergeom_driver_johnston {a b c : ℝ}
    (hc : 0 < c) (hca : a < c) (hcb : b < c) (hcab : a + b < c) :
    realClausenHypergeom a (b / 2) ((b + 1) / 2) (c / 2) ((c + 1) / 2) 1 =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        realGaussHypergeomCont a b (c - a) (-1) := by
  have hC := clausenHypergeom_driver_johnston (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hc) (by simpa using sub_pos.mpr hca) (by simpa using sub_pos.mpr hcb)
    (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
  apply Complex.ofReal_injective
  rw [ofReal_realClausenHypergeom]
  have h2f1 : ((realGaussHypergeomCont a b (c - a) (-1) : ℝ) : ℂ) =
      gaussHypergeomCont (a : ℂ) (b : ℂ) ((c : ℂ) - (a : ℂ)) (-1) := by
    simpa using ofReal_realGaussHypergeomCont_neg_one a b (c - a)
  have h1 : Complex.Gamma (c : ℂ) = ((Real.Gamma c : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal c]
  have h2 : Complex.Gamma ((c : ℂ) - (a : ℂ) - (b : ℂ)) =
      ((Real.Gamma (c - a - b) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - a - b)]; push_cast; rfl
  have h3 : Complex.Gamma ((c : ℂ) - (a : ℂ)) = ((Real.Gamma (c - a) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - a)]; push_cast; rfl
  have h4 : Complex.Gamma ((c : ℂ) - (b : ℂ)) = ((Real.Gamma (c - b) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal (c - b)]; push_cast; rfl
  push_cast
  rw [hC, ← h2f1, h1, h2, h3, h4]

theorem tsum_realClausenUnitCoeff {a b c : ℝ}
    (hc : 0 < c) (hca : a < c) (hcb : b < c) (hcab : a + b < c) :
    (∑' n : ℕ, realClausenUnitCoeff a b c n) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        realGaussHypergeomCont a b (c - a) (-1) := by
  rw [← realClausenHypergeom_one_eq_tsum]
  exact real_clausenHypergeom_driver_johnston hc hca hcb hcab

end Papers.arxiv_2205_13389
