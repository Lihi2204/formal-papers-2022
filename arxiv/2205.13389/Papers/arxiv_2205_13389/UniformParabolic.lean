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

public import Papers.arxiv_2205_13389.Subclasses
public import Papers.arxiv_2205_13389.ClausenOperator

import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
import PaperLib.Analysis.UnivalentFunctions.Starlike

/-!
# Uniformly Convex and Parabolic Starlike Conditions for the Clausen–Hohlov Operator

This module formalizes the admissibility and mapping theorems for Goodman's uniformly convex class
$\mathcal{UCV}$ (`IsUniformlyConvex`) and Rønning's parabolic starlike class $\mathcal{S}_p$
(`IsParabolicStarlike`) from Sections 4 and 5 of K. Chandrasekran and D. J. Prabhakaran, *New
Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions* (`arXiv:2205.13389`).

All results in Section 4 (`isUniformlyConvex_clausenKernel`,
`isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning`), Theorem 5.1
(`isParabolicStarlike_clausenKernel`), the repaired Theorem 5.2
(`isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning`), both counterexamples to the
printed statement of Theorem 5.2 (`exists_counterexample_theorem_5_2_sign`,
`exists_counterexample_theorem_5_2_range`), and their joint non-vacuity witnesses are proved under
standard Lean axioms. Theorem 5.4 (`isParabolicStarlike_clausenHohlovOp_of_isSchlicht`) and its
joint non-vacuity witness additionally depend on the allowlisted `PaperLib` megatheorem
`Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` (Bieberbach–de Branges).

## Main declarations

- `Papers.arxiv_2205_13389.isUniformlyConvex_clausenKernel`: sufficient hypergeometric condition
  for `clausenKernel a b c` to belong to `IsUniformlyConvex`.
- `Papers.arxiv_2205_13389.isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning`:
  sufficient hypergeometric condition for `clausenHohlovOp a b c` to map
  `IsRotatedBoundedTurning β` into `IsUniformlyConvex`.
- `Papers.arxiv_2205_13389.isParabolicStarlike_clausenKernel`: sufficient hypergeometric
  condition for `clausenKernel a b c` to belong to `IsParabolicStarlike`.
- `Papers.arxiv_2205_13389.isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning`:
  repaired sufficient hypergeometric condition for `clausenHohlovOp a b c` to map
  `IsRotatedBoundedTurning β` into `IsParabolicStarlike`.
- `Papers.arxiv_2205_13389.exists_counterexample_theorem_5_2_sign`,
  `Papers.arxiv_2205_13389.exists_counterexample_theorem_5_2_range`: concrete counterexamples
  demonstrating the printed sign error and missing convergence bound in Theorem 5.2.
- `Papers.arxiv_2205_13389.isParabolicStarlike_clausenHohlovOp_of_isSchlicht`: sufficient
  hypergeometric condition for `clausenHohlovOp a b c` to map `Complex.IsSchlicht` into
  `IsParabolicStarlike`.
- `Papers.arxiv_2205_13389.exists_witness_isUniformlyConvex_clausenKernel`,
  `Papers.arxiv_2205_13389.exists_witness_isUniformlyConvex_clausenHohlovOp`,
  `Papers.arxiv_2205_13389.exists_witness_isParabolicStarlike_clausenKernel`,
  `Papers.arxiv_2205_13389.exists_witness_isParabolicStarlike_op_rotated`,
  `Papers.arxiv_2205_13389.exists_witness_isParabolicStarlike_op_schlicht`:
  concrete joint non-vacuity witnesses at `(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` and `β = 0`.

## Source correspondence

In `main.tex` (Sections 4–5, lines 562–683):
- Lines 563–568 (Theorem 4.1, `\eqref{ch3thm7eq10}`):
  `isUniformlyConvex_clausenKernel`.
- Lines 598–604 (Theorem 4.3, `\eqref{ch3thm8eq1}`):
  `isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning`.
- Lines 627–632 (Theorem 5.1, `\eqref{ch3thm4eq1}`):
  `isParabolicStarlike_clausenKernel`.
- Lines 636–643 (Theorem 5.2, `\eqref{ch3thm5eq1}`):
  `isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` (repaired),
  `exists_counterexample_theorem_5_2_sign`, `exists_counterexample_theorem_5_2_range`.
- Lines 672–680 (Theorem 5.4, `\eqref{ch3thm6eq1}`):
  `isParabolicStarlike_clausenHohlovOp_of_isSchlicht`.

## Formalization Notes

In `main.tex`, Theorem 5.2 (`\label{ch3thm5eq0}`, lines 636–643)
contains two errors:
1. The stated inequality `\eqref{ch3thm5eq1}` (line 639) prints a `+` sign before the
   `${}_2F_1(|a| - 1, |b| - 2; c - |a| - 1; -1)` term, whereas the paper's own derivation (lines
   661 and 667) produces a `-` sign; disproved at `(a, b, c, β) = (19 / 20, 10, 12, 0)` and
   `f(z) = z + (1 / 2) z ^ 2` by `exists_counterexample_theorem_5_2_sign`.
2. The parameter range `c > max{|a| + 1, |a| + |b| - 1}` (line 636) omits the convergence
   condition `c > |a| + |b|` needed for the unit-argument `${}_3F_2(1)` series; disproved even
   with the corrected `-` sign at `(a, b, c, β) = (2, 6, 15 / 2, 0)` and
   `f(z) = z + (1 / 2) z ^ 2` by `exists_counterexample_theorem_5_2_range`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2205_13389

/-! ### Private Weighted Tail Summation Helpers -/

private lemma clausen_den_ne_zero_of_pos {c : ℝ} (hc : 0 < c) :
    (∀ n : ℕ, (c : ℂ) / 2 + n ≠ 0) ∧ ∀ n : ℕ, ((c : ℂ) + 1) / 2 + n ≠ 0 :=
  ⟨fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : c / 2 + n ≠ 0),
   fun n ↦ by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (c + 1) / 2 + n ≠ 0)⟩

private lemma summable_realClausenUnitCoeff_of_pos {a b c : ℝ} (hc : 0 < c) (hcab : a + b < c) :
    Summable (realClausenUnitCoeff a b c) :=
  summable_realClausenUnitCoeff
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)

private lemma realClausenUnitCoeff_zero (a b c : ℝ) : realClausenUnitCoeff a b c 0 = 1 := by
  simp [realClausenUnitCoeff_def]

private lemma summable_tail_mul_two_mul_sub_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 2 < c) :
    Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * realClausenUnitCoeff a b c (n + 1)) := by
  have hs2 := summable_realClausenUnitCoeff_mul_succ_sq ha hb hc
  have hs1 := summable_realClausenUnitCoeff_mul_succ ha hb (by linarith)
  have hfull : Summable (fun m : ℕ ↦
      (((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1)) * realClausenUnitCoeff a b c m) :=
    ((hs2.mul_left 2).sub hs1).congr fun m ↦ by ring
  exact (hfull.comp_injective Nat.succ_injective).congr fun n ↦ by
    dsimp [Function.comp_def]
    push_cast
    ring

private lemma tsum_tail_mul_two_mul_sub_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 2 < c) :
    (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ((2 * (ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
              ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
            realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1) +
          5 * (a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) - 1 := by
  have hs2 := summable_realClausenUnitCoeff_mul_succ_sq ha hb hc
  have hs1 := summable_realClausenUnitCoeff_mul_succ ha hb (by linarith)
  let f : ℕ → ℝ := fun m ↦
    (((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1)) * realClausenUnitCoeff a b c m
  have hf_sum : Summable f := ((hs2.mul_left 2).sub hs1).congr fun m ↦ by dsimp [f]; ring
  have hshift : (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
      realClausenUnitCoeff a b c (n + 1)) = (∑' m : ℕ, f m) - 1 := by
    have h0 : f 0 = 1 := by simp [f, realClausenUnitCoeff_zero]; norm_num
    have hsplit := hf_sum.tsum_eq_zero_add
    rw [h0] at hsplit
    have hcongr : (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
        realClausenUnitCoeff a b c (n + 1)) = ∑' n : ℕ, f (n + 1) :=
      tsum_congr fun n ↦ by dsimp [f]; push_cast; ring
    linarith
  have hfull : (∑' m : ℕ, f m) =
      2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c m) -
        ∑' m : ℕ, ((m : ℝ) + 1) * realClausenUnitCoeff a b c m := by
    rw [← tsum_mul_left, ← (hs2.mul_left 2).tsum_sub hs1]
    exact tsum_congr fun m ↦ by dsimp [f]; ring
  rw [hshift, hfull, tsum_realClausenUnitCoeff_mul_succ_sq ha hb hc,
    tsum_realClausenUnitCoeff_mul_succ ha hb (by linarith)]
  ring

private lemma summable_tail_two_mul_sub_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 1 < c) :
    Summable (fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff a b c (n + 1)) := by
  have hs1 := summable_realClausenUnitCoeff_mul_succ ha hb hc
  have hs0 := summable_realClausenUnitCoeff_of_pos (a := a) (b := b) (by linarith) (by linarith)
  have hfull : Summable (fun m : ℕ ↦
      (2 * ((m : ℝ) + 1) - 1) * realClausenUnitCoeff a b c m) :=
    ((hs1.mul_left 2).sub hs0).congr fun m ↦ by ring
  exact (hfull.comp_injective Nat.succ_injective).congr fun n ↦ by
    dsimp [Function.comp_def]
    push_cast
    ring

private lemma tsum_tail_two_mul_sub_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 1 < c) :
    (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ((2 * a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) - 1 := by
  have hs1 := summable_realClausenUnitCoeff_mul_succ ha hb hc
  have hs0 := summable_realClausenUnitCoeff_of_pos (a := a) (b := b) (by linarith) (by linarith)
  let f : ℕ → ℝ := fun m ↦ (2 * ((m : ℝ) + 1) - 1) * realClausenUnitCoeff a b c m
  have hf_sum : Summable f := ((hs1.mul_left 2).sub hs0).congr fun m ↦ by dsimp [f]; ring
  have hshift : (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff a b c (n + 1)) =
      (∑' m : ℕ, f m) - 1 := by
    have h0 : f 0 = 1 := by simp [f, realClausenUnitCoeff_zero]; norm_num
    have hsplit := hf_sum.tsum_eq_zero_add
    rw [h0] at hsplit
    have hcongr : (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff a b c (n + 1)) =
        ∑' n : ℕ, f (n + 1) := tsum_congr fun n ↦ by dsimp [f]; push_cast; ring
    linarith
  have hfull : (∑' m : ℕ, f m) =
      2 * (∑' m : ℕ, ((m : ℝ) + 1) * realClausenUnitCoeff a b c m) -
        ∑' m : ℕ, realClausenUnitCoeff a b c m := by
    rw [← tsum_mul_left, ← (hs1.mul_left 2).tsum_sub hs0]
    exact tsum_congr fun m ↦ by dsimp [f]; ring
  rw [hshift, hfull, tsum_realClausenUnitCoeff_mul_succ ha hb hc,
    tsum_realClausenUnitCoeff (by linarith) (by linarith) (by linarith) (by linarith)]
  ring

private lemma summable_tail_two_sub_inv_succ {a b c : ℝ} (hc : 0 < c) (hcab : a + b < c) :
    Summable (fun n : ℕ ↦
      ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff a b c (n + 1)) := by
  have hs0 := summable_realClausenUnitCoeff_of_pos hc hcab
  have hsd := summable_realClausenUnitCoeff_div_succ hc (by linarith : a + b - 1 < c)
  have hfull : Summable (fun m : ℕ ↦
      2 * realClausenUnitCoeff a b c m - realClausenUnitCoeff a b c m / ((m : ℝ) + 1)) :=
    (hs0.mul_left 2).sub hsd
  exact (hfull.comp_injective Nat.succ_injective).congr fun n ↦ by
    dsimp [Function.comp_def]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    field_simp [hn2]

private lemma tsum_tail_two_sub_inv_succ {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hc : max (a + 1) (a + b) < c) :
    (∑' n : ℕ, ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (2 * realGaussHypergeomCont a b (c - a) (-1) -
          ((c - a - 1) * (c - a - b) / ((a - 1) * (b - 1) * (b - 2))) *
            realGaussHypergeomCont (a - 1) (b - 2) (c - a - 1) (-1)) +
        (c - 1) * (c - 2) / ((a - 1) * (b - 1) * (b - 2)) - 1 := by
  have hca1 : a + 1 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hcab : a + b < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc_pos : 0 < c := by linarith
  have hs0 := summable_realClausenUnitCoeff_of_pos hc_pos hcab
  have hsd := summable_realClausenUnitCoeff_div_succ hc_pos (by linarith : a + b - 1 < c)
  let f : ℕ → ℝ := fun m ↦
    2 * realClausenUnitCoeff a b c m - realClausenUnitCoeff a b c m / ((m : ℝ) + 1)
  have hf_sum : Summable f := (hs0.mul_left 2).sub hsd
  have hshift : (∑' n : ℕ, ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
      realClausenUnitCoeff a b c (n + 1)) = (∑' m : ℕ, f m) - 1 := by
    have h0 : f 0 = 1 := by simp [f, realClausenUnitCoeff_zero]; norm_num
    have hsplit := hf_sum.tsum_eq_zero_add
    rw [h0] at hsplit
    have hcongr : (∑' n : ℕ, ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
        realClausenUnitCoeff a b c (n + 1)) = ∑' n : ℕ, f (n + 1) :=
      tsum_congr fun n ↦ by
        dsimp [f]
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
        field_simp [hn2]
    linarith
  have hfull : (∑' m : ℕ, f m) =
      2 * (∑' m : ℕ, realClausenUnitCoeff a b c m) -
        ∑' m : ℕ, realClausenUnitCoeff a b c m / ((m : ℝ) + 1) := by
    rw [← tsum_mul_left, ← (hs0.mul_left 2).tsum_sub hsd]
  have hmax : max (a + 1) (a + b - 1) < c := max_lt hca1 (by linarith)
  have hpoch_c : (ascPochhammer ℝ 2).eval (c - 2) = (c - 1) * (c - 2) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
    ring
  have hpoch_b : (ascPochhammer ℝ 2).eval (b - 2) = (b - 1) * (b - 2) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
    ring
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb2' : b - 2 ≠ 0 := sub_ne_zero.mpr hb2
  have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hshift, hfull, tsum_realClausenUnitCoeff hc_pos (by linarith) (by linarith) hcab,
    tsum_realClausenUnitCoeff_div_succ ha hb ha1 hb1 hb2 hmax (by linarith), hpoch_c, hpoch_b]
  field_simp [ha1', hb1', hb2', hGca_ne, hGcb_ne]
  ring

/-! ### Uniform Convexity Criteria -/

/-- Sufficient hypergeometric inequality for the Clausen kernel `clausenKernel a b c` to be
uniformly convex (`IsUniformlyConvex`). -/
theorem isUniformlyConvex_clausenKernel {a b : ℂ} {c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 2 < c)
    (hcond : (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * (ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          5 * (‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2) :
    IsUniformlyConvex (clausenKernel a b (c : ℂ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hc₁, hc₂⟩ := clausen_den_ne_zero_of_pos hc_pos
  have hmaj_sum := summable_tail_mul_two_mul_sub_one ha_pos hb_pos hc
  have hterm_le : ∀ n : ℕ,
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖ ≤
        ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
    intro n
    rw [taylorCoeffZero_clausenKernel_succ hc₁ hc₂ (n + 1)]
    have hw : (0 : ℝ) ≤ (n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul_of_nonneg_left (norm_clausenUnitCoeff_le a b hc_pos (n + 1)) hw
  have hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
      ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg
      (mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (norm_nonneg _))
      hterm_le hmaj_sum
  refine isUniformlyConvex_of_tsum_le (isNormalizedAnalytic_clausenKernel_of_pos a b hc_pos) hsum ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hterm_le hsum hmaj_sum
    _ ≤ 1 := by rw [tsum_tail_mul_two_mul_sub_one ha_pos hb_pos hc]; linarith

/-- Sufficient hypergeometric inequality for the Clausen–Hohlov operator `clausenHohlovOp a b c`
to map the rotated bounded-turning class `IsRotatedBoundedTurning β` into `IsUniformlyConvex`. -/
theorem isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning
    {a b : ℂ} {c β : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 1 < c) (hβ : β < 1)
    (hcond : (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤
        1 / (2 * (1 - β)) + 1)
    {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    IsUniformlyConvex (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hmaj_sum := (summable_tail_two_mul_sub_one ha_pos hb_pos hc).mul_left (2 * (1 - β))
  have hterm_le : ∀ n : ℕ,
      ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        (2 * (1 - β)) * ((2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hf_bd : ‖Complex.taylorCoeffZero f (n + 2)‖ ≤ 2 * (1 - β) / ((n + 2 : ℕ) : ℝ) :=
      hf.norm_taylorCoeffZero_le (by omega)
    have hnn_cl : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg (norm_nonneg a) (norm_nonneg b) hc_pos (n + 1)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hw : (0 : ℝ) ≤ (n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
            ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖
        ≤ ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
            (realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hcoeff.trans (mul_le_mul_of_nonneg_left hf_bd hnn_cl)) hw
      _ = (2 * (1 - β)) * ((2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
          push_cast
          field_simp [hn2_ne]
  have hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
      ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg
      (mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (norm_nonneg _))
      hterm_le hmaj_sum
  refine isUniformlyConvex_of_tsum_le
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (1 - β)) *
          ((2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) :=
        Summable.tsum_le_tsum hterm_le hsum hmaj_sum
    _ = (2 * (1 - β)) *
          ∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        tsum_mul_left
    _ ≤ (2 * (1 - β)) * (1 / (2 * (1 - β))) := by
        rw [tsum_tail_two_mul_sub_one ha_pos hb_pos hc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 := by
        have h21β : 2 * (1 - β) ≠ 0 := by positivity
        field_simp [h21β]

/-! ### Parabolic Starlikeness Criteria -/

/-- Sufficient hypergeometric inequality for the Clausen kernel `clausenKernel a b c` to be
parabolically starlike (`IsParabolicStarlike`). -/
theorem isParabolicStarlike_clausenKernel {a b : ℂ} {c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hcond : (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2) :
    IsParabolicStarlike (clausenKernel a b (c : ℂ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hc₁, hc₂⟩ := clausen_den_ne_zero_of_pos hc_pos
  have hmaj_sum := summable_tail_two_mul_sub_one ha_pos hb_pos hc
  have hterm_le : ∀ n : ℕ,
      (2 * (n + 2 : ℝ) - 1) * ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖ ≤
        (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
    intro n
    rw [taylorCoeffZero_clausenKernel_succ hc₁ hc₂ (n + 1)]
    exact mul_le_mul_of_nonneg_left (norm_clausenUnitCoeff_le a b hc_pos (n + 1))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsum : Summable (fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) *
      ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hterm_le hmaj_sum
  refine isParabolicStarlike_of_tsum_le (isNormalizedAnalytic_clausenKernel_of_pos a b hc_pos)
    hsum ?_
  calc (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hterm_le hsum hmaj_sum
    _ ≤ 1 := by rw [tsum_tail_two_mul_sub_one ha_pos hb_pos hc]; linarith

/-- Sufficient hypergeometric inequality for the Clausen–Hohlov operator `clausenHohlovOp a b c`
to map `IsRotatedBoundedTurning β` into `IsParabolicStarlike`, with the convergent parameter range
`max (‖a‖ + 1) (‖a‖ + ‖b‖) < c` and minus sign before the shifted Gauss hypergeometric term. -/
theorem isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning
    {a b : ℂ} {c β : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : ‖a‖ ≠ 1) (hb1 : ‖b‖ ≠ 1) (hb2 : ‖b‖ ≠ 2)
    (hc : max (‖a‖ + 1) (‖a‖ + ‖b‖) < c) (hβ : β < 1)
    (hcond : (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (2 * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) -
          ((c - ‖a‖ - 1) * (c - ‖a‖ - ‖b‖) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1)) +
        (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)) ≤
        1 / (2 * (1 - β)) + 1)
    {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hca1 : ‖a‖ + 1 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hcab : ‖a‖ + ‖b‖ < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc_pos : 0 < c := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hmaj_sum := (summable_tail_two_sub_inv_succ hc_pos hcab).mul_left (2 * (1 - β))
  have hterm_le : ∀ n : ℕ,
      (2 * (n + 2 : ℝ) - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        (2 * (1 - β)) * (((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hf_bd : ‖Complex.taylorCoeffZero f (n + 2)‖ ≤ 2 * (1 - β) / ((n + 2 : ℕ) : ℝ) :=
      hf.norm_taylorCoeffZero_le (by omega)
    have hnn_cl : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg (norm_nonneg a) (norm_nonneg b) hc_pos (n + 1)
    calc (2 * (n + 2 : ℝ) - 1) *
            ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖
        ≤ (2 * (n + 2 : ℝ) - 1) *
            (realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hcoeff.trans (mul_le_mul_of_nonneg_left hf_bd hnn_cl))
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = (2 * (1 - β)) * (((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
            realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
          push_cast; ring
  have hsum : Summable (fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) *
      ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hterm_le hmaj_sum
  refine isParabolicStarlike_of_tsum_le
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum ?_
  calc (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (1 - β)) * (((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) :=
        Summable.tsum_le_tsum hterm_le hsum hmaj_sum
    _ = (2 * (1 - β)) * ∑' n : ℕ, ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        tsum_mul_left
    _ ≤ (2 * (1 - β)) * (1 / (2 * (1 - β))) := by
        rw [tsum_tail_two_sub_inv_succ ha_pos hb_pos ha1 hb1 hb2 hc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 := by
        have h21β : 2 * (1 - β) ≠ 0 := by positivity
        field_simp [h21β]

/-! ### Counterexamples for the Sign Error and Parameter Range -/

private lemma realGaussHypergeomCont_two_six_eleven_halves_ge :
    (2 / 11 : ℝ) ≤ realGaussHypergeomCont 2 6 (11 / 2) (-1) := by
  rw [realGaussHypergeomCont_neg_one, show (11 / 2 : ℝ) - 6 = -1 / 2 by norm_num]
  have hpow2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hpow2, ordinaryHypergeometric_eq_tsum]
  let u : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (-1 / 2) *
      ((ascPochhammer ℝ n).eval (11 / 2))⁻¹) * (1 / 2 : ℝ) ^ n
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : -u 1 = 1 / 11 := by
    simp only [u, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  have hu_step : ∀ k : ℕ, -u (k + 2) =
      (-u (k + 1)) * (((k : ℝ) + 3) * ((k : ℝ) + 1 / 2) /
        (((k : ℝ) + 13 / 2) * ((k : ℝ) + 2)) * (1 / 2)) := by
    intro k
    dsimp only [u]
    rw [ascPochhammer_succ_eval (k + 1) (2 : ℝ),
      ascPochhammer_succ_eval (k + 1) (-1 / 2 : ℝ),
      ascPochhammer_succ_eval (k + 1) (11 / 2 : ℝ),
      Nat.factorial_succ (k + 1), Nat.cast_mul, mul_inv, mul_inv, pow_succ]
    push_cast
    have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 13 / 2 ≠ 0 := by positivity
    have h3 : (11 / 2 : ℝ) + ((k : ℝ) + 1) = (k : ℝ) + 13 / 2 := by ring
    rw [h3]
    field_simp [h1, h2]
    ring
  have hneg_bounds : ∀ k : ℕ, 0 ≤ -u (k + 1) ∧ -u (k + 1) ≤ (1 / 11 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [hu1]
      norm_num
    | succ m ih =>
      have hrat_pos : 0 ≤ ((m : ℝ) + 3) * ((m : ℝ) + 1 / 2) /
          (((m : ℝ) + 13 / 2) * ((m : ℝ) + 2)) := by positivity
      have hrat_le : ((m : ℝ) + 3) * ((m : ℝ) + 1 / 2) /
          (((m : ℝ) + 13 / 2) * ((m : ℝ) + 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hu_step m]
      refine ⟨mul_nonneg ih.1 (by positivity), ?_⟩
      calc (-u (m + 1)) * (((m : ℝ) + 3) * ((m : ℝ) + 1 / 2) /
              (((m : ℝ) + 13 / 2) * ((m : ℝ) + 2)) * (1 / 2))
          ≤ ((1 / 11 : ℝ) * (1 / 2 : ℝ) ^ m) * (1 * (1 / 2)) :=
            mul_le_mul ih.2 (mul_le_mul_of_nonneg_right hrat_le (by norm_num)) (by positivity)
              (by positivity)
        _ = (1 / 11 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun k : ℕ ↦ (1 / 11 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left (1 / 11 : ℝ)
  have hneg_sum : Summable (fun k : ℕ ↦ -u (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ (hneg_bounds k).1) (fun k ↦ (hneg_bounds k).2) hgeom
  have hneg_tsum : (∑' k : ℕ, -u (k + 1)) ≤ 2 / 11 := by
    calc (∑' k : ℕ, -u (k + 1))
        ≤ ∑' k : ℕ, (1 / 11 : ℝ) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum (fun k ↦ (hneg_bounds k).2) hneg_sum hgeom
      _ = (1 / 11 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = 2 / 11 := by rw [tsum_geometric_two]; norm_num
  have hu_shift_sum : Summable (fun k : ℕ ↦ u (k + 1)) := by
    simpa using hneg_sum.neg
  have hu_sum : Summable u := (summable_nat_add_iff 1).mp hu_shift_sum
  have htsum_eq : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2 *
        (ascPochhammer ℝ n).eval (-1 / 2) * ((ascPochhammer ℝ n).eval (11 / 2))⁻¹) •
      (1 / 2 : ℝ) ^ n) = ∑' n : ℕ, u n :=
    tsum_congr fun n ↦ by simp [u, smul_eq_mul]
  have hu_split : (∑' n : ℕ, u n) = 1 - ∑' k : ℕ, -u (k + 1) := by
    rw [hu_sum.tsum_eq_zero_add, hu0, tsum_neg]
    ring
  dsimp only
  rw [htsum_eq, hu_split]
  linarith

/-- Counterexample showing that reversing the minus sign to a plus sign before the shifted Gauss
hypergeometric term in the reciprocal-weight parabolic starlikeness condition fails even inside the
convergent range `max (‖a‖ + 1) (‖a‖ + ‖b‖) < c`. -/
theorem exists_counterexample_theorem_5_2_sign :
    ∃ (a b : ℂ) (c β : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ 0 < c ∧ ‖a‖ ≠ 1 ∧ ‖b‖ ≠ 1 ∧ ‖b‖ ≠ 2 ∧
      max (‖a‖ + 1) (‖a‖ + ‖b‖) < c ∧ 0 ≤ β ∧ β < 1 ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (2 * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) +
          ((c - ‖a‖ - 1) * (c - ‖a‖ - ‖b‖) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1)) +
        (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)) ≤
        1 / (2 * (1 - β)) + 1 ∧
      IsRotatedBoundedTurning β f ∧
      ¬ IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  let a : ℂ := ((19 / 20 : ℝ) : ℂ)
  let b : ℂ := ((10 : ℝ) : ℂ)
  let c : ℝ := 12
  let β : ℝ := 0
  let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
  have ha_norm : ‖a‖ = 19 / 20 := by simp [a]
  have hb_norm : ‖b‖ = 10 := by simp [b]
  refine ⟨a, b, c, β, f, ?_, ?_, by norm_num [c], ?_, ?_, ?_, ?_, le_rfl, zero_lt_one, ?_,
    isRotatedBoundedTurning_zero_add_half_sq, ?_⟩
  · intro h0; have := congrArg norm h0; rw [ha_norm, norm_zero] at this; norm_num at this
  · intro h0; have := congrArg norm h0; rw [hb_norm, norm_zero] at this; norm_num at this
  · rw [ha_norm]; norm_num
  · rw [hb_norm]; norm_num
  · rw [hb_norm]; norm_num
  · rw [ha_norm, hb_norm]; norm_num [c]
  · rw [ha_norm, hb_norm]
    dsimp only [c, β]
    have hF0 : realGaussHypergeomCont (19 / 20) 10 (12 - 19 / 20) (-1) ≤ 1 :=
      realGaussHypergeomCont_neg_one_le_one_of_nonneg (by norm_num) (by norm_num) (by norm_num)
    have hFm1 : 1 ≤ realGaussHypergeomCont (19 / 20 - 1) (10 - 2) (12 - 19 / 20 - 1) (-1) :=
      one_le_realGaussHypergeomCont_neg_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
    have hG_pos : 0 < Real.Gamma 12 * Real.Gamma (12 - 19 / 20 - 10) /
        (Real.Gamma (12 - 19 / 20) * Real.Gamma (12 - 10)) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)))
        (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)))
    have hbrack : 2 * realGaussHypergeomCont (19 / 20) 10 (12 - 19 / 20) (-1) +
        (12 - 19 / 20 - 1) * (12 - 19 / 20 - 10) / ((19 / 20 - 1) * (10 - 1) * (10 - 2)) *
          realGaussHypergeomCont (19 / 20 - 1) (10 - 2) (12 - 19 / 20 - 1) (-1) ≤ 0 := by
      have hcoef : (12 - 19 / 20 - 1) * (12 - 19 / 20 - 10) /
          ((19 / 20 - 1) * (10 - 1) * (10 - 2)) = -(469 / 160 : ℝ) := by norm_num
      rw [hcoef]
      linarith
    have hprod_le : Real.Gamma 12 * Real.Gamma (12 - 19 / 20 - 10) /
        (Real.Gamma (12 - 19 / 20) * Real.Gamma (12 - 10)) *
        (2 * realGaussHypergeomCont (19 / 20) 10 (12 - 19 / 20) (-1) +
          (12 - 19 / 20 - 1) * (12 - 19 / 20 - 10) / ((19 / 20 - 1) * (10 - 1) * (10 - 2)) *
            realGaussHypergeomCont (19 / 20 - 1) (10 - 2) (12 - 19 / 20 - 1) (-1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hG_pos.le hbrack
    have hrat : (12 - 1) * (12 - 2) / ((19 / 20 - 1) * (10 - 1) * (10 - 2)) ≤ 0 := by norm_num
    linarith
  · intro hpar
    obtain ⟨hc₁, hc₂⟩ := clausen_den_ne_zero_of_pos (by norm_num : (0 : ℝ) < c)
    have hquad := hpar.congr (eqOn_clausenHohlovOp_quadratic (a := a) (b := b) hc₁ hc₂ (1 / 2))
    have hbd := norm_le_one_div_three_of_isParabolicStarlike_quadratic hquad
    have hA2 : clausenUnitCoeff a b (c : ℂ) 1 * (1 / 2 : ℂ) = ((209 / 624 : ℝ) : ℂ) := by
      simp only [clausenUnitCoeff_def, ascPochhammer_succ_eval, ascPochhammer_zero,
        Polynomial.eval_one, a, b, c]
      push_cast
      norm_num
    rw [hA2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 209 / 624)] at hbd
    norm_num at hbd

/-- Counterexample showing that omitting the convergence hypothesis `‖a‖ + ‖b‖ < c` in the
reciprocal-weight parabolic starlikeness condition causes the conclusion to fail even when the
corrected minus sign is used. -/
theorem exists_counterexample_theorem_5_2_range :
    ∃ (a b : ℂ) (c β : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ 0 < c ∧ ‖a‖ ≠ 1 ∧ ‖b‖ ≠ 1 ∧ ‖b‖ ≠ 2 ∧
      max (‖a‖ + 1) (‖a‖ + ‖b‖ - 1) < c ∧ 0 ≤ β ∧ β < 1 ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (2 * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) -
          ((c - ‖a‖ - 1) * (c - ‖a‖ - ‖b‖) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1)) +
        (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)) ≤
        1 / (2 * (1 - β)) + 1 ∧
      IsRotatedBoundedTurning β f ∧
      ¬ IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  let a : ℂ := ((2 : ℝ) : ℂ)
  let b : ℂ := ((6 : ℝ) : ℂ)
  let c : ℝ := 15 / 2
  let β : ℝ := 0
  let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
  have ha_norm : ‖a‖ = 2 := by simp [a]
  have hb_norm : ‖b‖ = 6 := by simp [b]
  refine ⟨a, b, c, β, f, ?_, ?_, by norm_num [c], ?_, ?_, ?_, ?_, le_rfl, zero_lt_one, ?_,
    isRotatedBoundedTurning_zero_add_half_sq, ?_⟩
  · intro h0; have := congrArg norm h0; rw [ha_norm, norm_zero] at this; norm_num at this
  · intro h0; have := congrArg norm h0; rw [hb_norm, norm_zero] at this; norm_num at this
  · rw [ha_norm]; norm_num
  · rw [hb_norm]; norm_num
  · rw [hb_norm]; norm_num
  · rw [ha_norm, hb_norm]; norm_num [c]
  · rw [ha_norm, hb_norm]
    dsimp only [c, β]
    have hG15 : Real.Gamma (15 / 2 : ℝ) = (143 / 4 : ℝ) * Real.Gamma (11 / 2 : ℝ) := by
      have h1 := Real.Gamma_add_one (s := (13 / 2 : ℝ)) (by norm_num)
      have h2 := Real.Gamma_add_one (s := (11 / 2 : ℝ)) (by norm_num)
      rw [show (13 / 2 : ℝ) + 1 = 15 / 2 by norm_num] at h1
      rw [show (11 / 2 : ℝ) + 1 = 13 / 2 by norm_num] at h2
      rw [h1, h2]; ring
    have hG3 : Real.Gamma (3 / 2 : ℝ) = -(1 / 4 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) := by
      have h1 := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
      have h2 := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h2
      rw [h1, h2]; ring
    have hG11_ne : Real.Gamma (11 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGneg_ne : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := by
      intro h0
      have h2 := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, h0, mul_zero] at h2
      exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne' h2
    have hGamma_ratio : Real.Gamma (15 / 2 : ℝ) * Real.Gamma (15 / 2 - 2 - 6) /
        (Real.Gamma (15 / 2 - 2) * Real.Gamma (15 / 2 - 6)) = -143 := by
      rw [show (15 / 2 : ℝ) - 2 - 6 = -(1 / 2 : ℝ) by norm_num,
        show (15 / 2 : ℝ) - 2 = 11 / 2 by norm_num,
        show (15 / 2 : ℝ) - 6 = 3 / 2 by norm_num, hG15, hG3]
      field_simp [hG11_ne, hGneg_ne]
    have hF0 : (2 / 11 : ℝ) ≤ realGaussHypergeomCont 2 6 (15 / 2 - 2) (-1) := by
      rw [show (15 / 2 : ℝ) - 2 = 11 / 2 by norm_num]
      exact realGaussHypergeomCont_two_six_eleven_halves_ge
    have hFm1 : 0 < realGaussHypergeomCont (2 - 1) (6 - 2) (15 / 2 - 2 - 1) (-1) :=
      realGaussHypergeomCont_neg_one_pos (2 - 1) (by norm_num) (by norm_num)
    have hbrack : (4 / 11 : ℝ) ≤ 2 * realGaussHypergeomCont 2 6 (15 / 2 - 2) (-1) -
        (15 / 2 - 2 - 1) * (15 / 2 - 2 - 6) / ((2 - 1) * (6 - 1) * (6 - 2)) *
          realGaussHypergeomCont (2 - 1) (6 - 2) (15 / 2 - 2 - 1) (-1) := by
      have hcoef : (15 / 2 - 2 - 1) * (15 / 2 - 2 - 6) / ((2 - 1) * (6 - 1) * (6 - 2)) =
          -(9 / 80 : ℝ) := by norm_num
      rw [hcoef]
      linarith
    rw [hGamma_ratio]
    have hrat : ((15 / 2 : ℝ) - 1) * (15 / 2 - 2) / ((2 - 1) * (6 - 1) * (6 - 2)) = 143 / 80 := by
      norm_num
    rw [hrat]
    linarith
  · intro hpar
    obtain ⟨hc₁, hc₂⟩ := clausen_den_ne_zero_of_pos (by norm_num : (0 : ℝ) < c)
    have hquad := hpar.congr (eqOn_clausenHohlovOp_quadratic (a := a) (b := b) hc₁ hc₂ (1 / 2))
    have hbd := norm_le_one_div_three_of_isParabolicStarlike_quadratic hquad
    have hA2 : clausenUnitCoeff a b (c : ℂ) 1 * (1 / 2 : ℂ) = ((56 / 85 : ℝ) : ℂ) := by
      simp only [clausenUnitCoeff_def, ascPochhammer_succ_eval, ascPochhammer_zero,
        Polynomial.eval_one, a, b, c]
      push_cast
      norm_num
    rw [hA2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 56 / 85)] at hbd
    norm_num at hbd

/-- Sufficient hypergeometric inequality for the Clausen–Hohlov operator `clausenHohlovOp a b c`
to map the schlicht class `Complex.IsSchlicht` into `IsParabolicStarlike`. -/
theorem isParabolicStarlike_clausenHohlovOp_of_isSchlicht {a b : ℂ} {c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 2 < c)
    (hcond : (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * (ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          5 * (‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2)
    {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  have hmaj_sum := summable_tail_mul_two_mul_sub_one ha_pos hb_pos hc
  have hterm_le : ∀ n : ℕ,
      (2 * (n + 2 : ℝ) - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hf_bd : ‖Complex.taylorCoeffZero f (n + 2)‖ ≤ ((n + 2 : ℕ) : ℝ) := by
      rw [Complex.taylorCoeffZero_def]
      exact Complex.norm_iteratedDeriv_zero_div_factorial_le hf (n + 2)
    have hnn_cl : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg (norm_nonneg a) (norm_nonneg b) hc_pos (n + 1)
    calc (2 * (n + 2 : ℝ) - 1) *
            ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖
        ≤ (2 * (n + 2 : ℝ) - 1) * (realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * ((n + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (hcoeff.trans (mul_le_mul_of_nonneg_left hf_bd hnn_cl))
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
          push_cast; ring
  have hsum : Summable (fun n : ℕ ↦ (2 * (n + 2 : ℝ) - 1) *
      ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hterm_le hmaj_sum
  refine isParabolicStarlike_of_tsum_le
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum ?_
  calc (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hterm_le hsum hmaj_sum
    _ ≤ 1 := by rw [tsum_tail_mul_two_mul_sub_one ha_pos hb_pos hc]; linarith

/-! ### Joint Non-Vacuity Witnesses -/

private lemma summable_witness_cube :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 3 *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) := by
  have hs := (summable_realClausenUnitCoeff_mul_succ_cube
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 10 : ℝ) + 1 / 2 + 3 < 13 / 2)).comp_injective Nat.succ_injective
  exact hs.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring

private lemma witness_hcond_ucv_kernel :
    (Real.Gamma (13 / 2) * Real.Gamma (13 / 2 - 1 / 10 - 1 / 2) /
        (Real.Gamma (13 / 2 - 1 / 10) * Real.Gamma (13 / 2 - 1 / 2))) *
      ((2 * (ascPochhammer ℝ 2).eval (1 / 10) * (ascPochhammer ℝ 4).eval (1 / 2) /
            ((ascPochhammer ℝ 2).eval (13 / 2 - 1 / 10) *
              (ascPochhammer ℝ 2).eval (13 / 2 - 1 / 10 - 1 / 2 - 2))) *
          realGaussHypergeomCont (1 / 10 + 2) (1 / 2 + 4) (13 / 2 - 1 / 10 + 2) (-1) +
        5 * ((1 / 10) * (ascPochhammer ℝ 2).eval (1 / 2) /
            ((13 / 2 - 1 / 10) * (13 / 2 - 1 / 10 - 1 / 2 - 1))) *
          realGaussHypergeomCont (1 / 10 + 1) (1 / 2 + 2) (13 / 2 - 1 / 10 + 1) (-1) +
        realGaussHypergeomCont (1 / 10) (1 / 2) (13 / 2 - 1 / 10) (-1)) ≤ 3 / 2 := by
  have hts := tsum_tail_mul_two_mul_sub_one (a := (1 / 10 : ℝ)) (b := (1 / 2 : ℝ))
    (c := (13 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hle : (∑' n : ℕ, ((n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1)) *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) ≤ 1 / 2 := by
    refine (Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_tail_mul_two_mul_sub_one (by norm_num) (by norm_num) (by norm_num))
      summable_witness_cube).trans tsum_mul_cube_realClausenUnitCoeff_witness_le
    have hnn := realClausenUnitCoeff_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 13 / 2) (n + 1)
    have hwt : (n + 2 : ℝ) * (2 * (n + 2 : ℝ) - 1) ≤ ((n : ℝ) + 2) ^ 3 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hwt hnn
  linarith

private lemma witness_hcond_ucv_op :
    (Real.Gamma (13 / 2) * Real.Gamma (13 / 2 - 1 / 10 - 1 / 2) /
        (Real.Gamma (13 / 2 - 1 / 10) * Real.Gamma (13 / 2 - 1 / 2))) *
      ((2 * (1 / 10) * (ascPochhammer ℝ 2).eval (1 / 2) /
            ((13 / 2 - 1 / 10) * (13 / 2 - 1 / 10 - 1 / 2 - 1))) *
          realGaussHypergeomCont (1 / 10 + 1) (1 / 2 + 2) (13 / 2 - 1 / 10 + 1) (-1) +
        realGaussHypergeomCont (1 / 10) (1 / 2) (13 / 2 - 1 / 10) (-1)) ≤ 3 / 2 := by
  have hts := tsum_tail_two_mul_sub_one (a := (1 / 10 : ℝ)) (b := (1 / 2 : ℝ))
    (c := (13 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hle : (∑' n : ℕ, (2 * (n + 2 : ℝ) - 1) *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) ≤ 1 / 2 := by
    refine (Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_tail_two_mul_sub_one (by norm_num) (by norm_num) (by norm_num))
      summable_witness_cube).trans tsum_mul_cube_realClausenUnitCoeff_witness_le
    have hnn := realClausenUnitCoeff_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 13 / 2) (n + 1)
    have hwt : 2 * (n + 2 : ℝ) - 1 ≤ ((n : ℝ) + 2) ^ 3 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [sq_nonneg ((n : ℝ) + 2)]
    exact mul_le_mul_of_nonneg_right hwt hnn
  linarith

private lemma witness_hcond_sp_op :
    (Real.Gamma (13 / 2) * Real.Gamma (13 / 2 - 1 / 10 - 1 / 2) /
        (Real.Gamma (13 / 2 - 1 / 10) * Real.Gamma (13 / 2 - 1 / 2))) *
      (2 * realGaussHypergeomCont (1 / 10) (1 / 2) (13 / 2 - 1 / 10) (-1) -
        ((13 / 2 - 1 / 10 - 1) * (13 / 2 - 1 / 10 - 1 / 2) /
            ((1 / 10 - 1) * (1 / 2 - 1) * (1 / 2 - 2))) *
          realGaussHypergeomCont (1 / 10 - 1) (1 / 2 - 2) (13 / 2 - 1 / 10 - 1) (-1)) +
      (13 / 2 - 1) * (13 / 2 - 2) / ((1 / 10 - 1) * (1 / 2 - 1) * (1 / 2 - 2)) ≤ 3 / 2 := by
  have hts := tsum_tail_two_sub_inv_succ (a := (1 / 10 : ℝ)) (b := (1 / 2 : ℝ))
    (c := (13 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hle : (∑' n : ℕ, ((2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ)) *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) ≤ 1 / 2 := by
    refine (Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_tail_two_sub_inv_succ (by norm_num) (by norm_num))
      summable_witness_cube).trans tsum_mul_cube_realClausenUnitCoeff_witness_le
    have hnn := realClausenUnitCoeff_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 13 / 2) (n + 1)
    have hwt : (2 * (n + 2 : ℝ) - 1) / (n + 2 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hsq : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have hcube : (8 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hwt hnn
  linarith

private lemma quad_half_ne_id : (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2) ≠ id := by
  intro h
  have h1 := congrFun h 1
  simp only [id_eq] at h1
  norm_num at h1

private lemma koebeFun_ne_id : Complex.koebeFun ≠ id := by
  intro h
  have h1 := congrFun h (1 / 2 : ℂ)
  rw [Complex.koebeFun_apply, id_eq] at h1
  norm_num at h1

private lemma clausenKernel_witness_ne_id :
    clausenKernel ((1 / 10 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((13 / 2 : ℝ) : ℂ) ≠ id := by
  intro h
  obtain ⟨hc₁, hc₂⟩ := clausen_den_ne_zero_of_pos (by norm_num : (0 : ℝ) < 13 / 2)
  have h2 := congrArg (fun g ↦ Complex.taylorCoeffZero g 2) h
  rw [taylorCoeffZero_clausenKernel_succ hc₁ hc₂ 1] at h2
  have hid2 : Complex.taylorCoeffZero (id : ℂ → ℂ) 2 = 0 := by
    have hfun : (fun z : ℂ ↦ z + (0 : ℂ) * z ^ 2) = id := by ext z; simp
    rw [← hfun]
    exact taylorCoeffZero_quadratic_two 0
  rw [hid2] at h2
  simp only [clausenUnitCoeff_def, ascPochhammer_succ_eval, ascPochhammer_zero,
    Polynomial.eval_one] at h2
  push_cast at h2
  norm_num at h2

private lemma witness_params_props :
    ((1 / 10 : ℝ) : ℂ) ≠ 0 ∧ ((1 / 2 : ℝ) : ℂ) ≠ 0 ∧
      ‖((1 / 10 : ℝ) : ℂ)‖ = 1 / 10 ∧ ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
  refine ⟨?_, ?_, by simp, by simp⟩ <;> exact Complex.ofReal_ne_zero.mpr (by norm_num)

private lemma witness_ucv_kernel_hcond :
    ‖((1 / 10 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ)‖ + 2 < (13 / 2 : ℝ) ∧
    (Real.Gamma (13 / 2) *
        Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖) /
        (Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
          Real.Gamma (13 / 2 - ‖((1 / 2 : ℝ) : ℂ)‖))) *
      ((2 * (ascPochhammer ℝ 2).eval ‖((1 / 10 : ℝ) : ℂ)‖ *
            (ascPochhammer ℝ 4).eval ‖((1 / 2 : ℝ) : ℂ)‖ /
            ((ascPochhammer ℝ 2).eval (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
              (ascPochhammer ℝ 2).eval
                (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖ - 2))) *
          realGaussHypergeomCont (‖((1 / 10 : ℝ) : ℂ)‖ + 2) (‖((1 / 2 : ℝ) : ℂ)‖ + 4)
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ + 2) (-1) +
        5 * (‖((1 / 10 : ℝ) : ℂ)‖ * (ascPochhammer ℝ 2).eval ‖((1 / 2 : ℝ) : ℂ)‖ /
            ((13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
              (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖ - 1))) *
          realGaussHypergeomCont (‖((1 / 10 : ℝ) : ℂ)‖ + 1) (‖((1 / 2 : ℝ) : ℂ)‖ + 2)
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ + 1) (-1) +
        realGaussHypergeomCont ‖((1 / 10 : ℝ) : ℂ)‖ ‖((1 / 2 : ℝ) : ℂ)‖
          (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) (-1)) ≤ 2 := by
  obtain ⟨_, _, ha_norm, hb_norm⟩ := witness_params_props
  rw [ha_norm, hb_norm]
  exact ⟨by norm_num, witness_hcond_ucv_kernel.trans (by norm_num)⟩

/-- Joint non-vacuity witness for `isUniformlyConvex_clausenKernel`: all hypotheses hold at
`(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` for a non-identity Clausen kernel, yielding
`IsUniformlyConvex`. -/
theorem exists_witness_isUniformlyConvex_clausenKernel :
    ∃ (a b : ℂ) (c : ℝ),
      a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ + ‖b‖ + 2 < c ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * (ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          5 * (‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 ∧
      clausenKernel a b (c : ℂ) ≠ id ∧
      IsUniformlyConvex (clausenKernel a b (c : ℂ)) := by
  obtain ⟨ha, hb, _, _⟩ := witness_params_props
  obtain ⟨hc, hcond⟩ := witness_ucv_kernel_hcond
  exact ⟨((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 13 / 2, ha, hb, hc, hcond,
    clausenKernel_witness_ne_id, isUniformlyConvex_clausenKernel ha hb hc hcond⟩

/-- Joint non-vacuity witness for `isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning`:
all hypotheses hold at `(a, b, c, β) = (1 / 10, 1 / 2, 13 / 2, 0)` on the non-identity extremal
quadratic `z ↦ z + (1 / 2) * z ^ 2`, yielding `IsUniformlyConvex`. -/
theorem exists_witness_isUniformlyConvex_clausenHohlovOp :
    ∃ (a b : ℂ) (c β : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ + ‖b‖ + 1 < c ∧ 0 ≤ β ∧ β < 1 ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤
        1 / (2 * (1 - β)) + 1 ∧
      IsRotatedBoundedTurning β f ∧ f ≠ id ∧
      IsUniformlyConvex (clausenHohlovOp a b (c : ℂ) f) := by
  obtain ⟨ha, hb, ha_norm, hb_norm⟩ := witness_params_props
  have hc : ‖((1 / 10 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ)‖ + 1 < (13 / 2 : ℝ) := by
    rw [ha_norm, hb_norm]; norm_num
  have hcond : (Real.Gamma (13 / 2) *
        Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖) /
        (Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
          Real.Gamma (13 / 2 - ‖((1 / 2 : ℝ) : ℂ)‖))) *
      ((2 * ‖((1 / 10 : ℝ) : ℂ)‖ * (ascPochhammer ℝ 2).eval ‖((1 / 2 : ℝ) : ℂ)‖ /
            ((13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
              (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖ - 1))) *
          realGaussHypergeomCont (‖((1 / 10 : ℝ) : ℂ)‖ + 1) (‖((1 / 2 : ℝ) : ℂ)‖ + 2)
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ + 1) (-1) +
        realGaussHypergeomCont ‖((1 / 10 : ℝ) : ℂ)‖ ‖((1 / 2 : ℝ) : ℂ)‖
          (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) (-1)) ≤ 1 / (2 * (1 - (0 : ℝ))) + 1 := by
    rw [ha_norm, hb_norm]
    exact witness_hcond_ucv_op.trans (by norm_num)
  exact ⟨((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 13 / 2, 0,
    fun z ↦ z + (1 / 2 : ℂ) * z ^ 2, ha, hb, hc, le_rfl, zero_lt_one, hcond,
    isRotatedBoundedTurning_zero_add_half_sq, quad_half_ne_id,
    isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning ha hb hc zero_lt_one hcond
      isRotatedBoundedTurning_zero_add_half_sq⟩

/-- Joint non-vacuity witness for `isParabolicStarlike_clausenKernel`: all hypotheses hold at
`(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` for a non-identity Clausen kernel, yielding
`IsParabolicStarlike`. -/
theorem exists_witness_isParabolicStarlike_clausenKernel :
    ∃ (a b : ℂ) (c : ℝ),
      a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ + ‖b‖ + 1 < c ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 ∧
      clausenKernel a b (c : ℂ) ≠ id ∧
      IsParabolicStarlike (clausenKernel a b (c : ℂ)) := by
  obtain ⟨ha, hb, ha_norm, hb_norm⟩ := witness_params_props
  have hc : ‖((1 / 10 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ)‖ + 1 < (13 / 2 : ℝ) := by
    rw [ha_norm, hb_norm]; norm_num
  have hcond : (Real.Gamma (13 / 2) *
        Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖) /
        (Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
          Real.Gamma (13 / 2 - ‖((1 / 2 : ℝ) : ℂ)‖))) *
      ((2 * ‖((1 / 10 : ℝ) : ℂ)‖ * (ascPochhammer ℝ 2).eval ‖((1 / 2 : ℝ) : ℂ)‖ /
            ((13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
              (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖ - 1))) *
          realGaussHypergeomCont (‖((1 / 10 : ℝ) : ℂ)‖ + 1) (‖((1 / 2 : ℝ) : ℂ)‖ + 2)
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ + 1) (-1) +
        realGaussHypergeomCont ‖((1 / 10 : ℝ) : ℂ)‖ ‖((1 / 2 : ℝ) : ℂ)‖
          (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) (-1)) ≤ 2 := by
    rw [ha_norm, hb_norm]
    exact witness_hcond_ucv_op.trans (by norm_num)
  exact ⟨((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 13 / 2, ha, hb, hc, hcond,
    clausenKernel_witness_ne_id, isParabolicStarlike_clausenKernel ha hb hc hcond⟩

/-- Joint non-vacuity witness for
`isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning`: all hypotheses hold at
`(a, b, c, β) = (1 / 10, 1 / 2, 13 / 2, 0)` on the non-identity extremal quadratic
`z ↦ z + (1 / 2) * z ^ 2`, yielding `IsParabolicStarlike`. -/
theorem exists_witness_isParabolicStarlike_op_rotated :
    ∃ (a b : ℂ) (c β : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ ≠ 1 ∧ ‖b‖ ≠ 1 ∧ ‖b‖ ≠ 2 ∧
      max (‖a‖ + 1) (‖a‖ + ‖b‖) < c ∧ 0 ≤ β ∧ β < 1 ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (2 * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) -
          ((c - ‖a‖ - 1) * (c - ‖a‖ - ‖b‖) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1)) +
        (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)) ≤
        1 / (2 * (1 - β)) + 1 ∧
      IsRotatedBoundedTurning β f ∧ f ≠ id ∧
      IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  obtain ⟨ha, hb, ha_norm, hb_norm⟩ := witness_params_props
  have ha1 : ‖((1 / 10 : ℝ) : ℂ)‖ ≠ 1 := by rw [ha_norm]; norm_num
  have hb1 : ‖((1 / 2 : ℝ) : ℂ)‖ ≠ 1 := by rw [hb_norm]; norm_num
  have hb2 : ‖((1 / 2 : ℝ) : ℂ)‖ ≠ 2 := by rw [hb_norm]; norm_num
  have hc : max (‖((1 / 10 : ℝ) : ℂ)‖ + 1) (‖((1 / 10 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ)‖) <
      (13 / 2 : ℝ) := by rw [ha_norm, hb_norm]; norm_num
  have hcond : (Real.Gamma (13 / 2) *
        Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖) /
        (Real.Gamma (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) *
          Real.Gamma (13 / 2 - ‖((1 / 2 : ℝ) : ℂ)‖))) *
      (2 * realGaussHypergeomCont ‖((1 / 10 : ℝ) : ℂ)‖ ‖((1 / 2 : ℝ) : ℂ)‖
          (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖) (-1) -
        ((13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - 1) *
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ)‖) /
            ((‖((1 / 10 : ℝ) : ℂ)‖ - 1) * (‖((1 / 2 : ℝ) : ℂ)‖ - 1) *
              (‖((1 / 2 : ℝ) : ℂ)‖ - 2))) *
          realGaussHypergeomCont (‖((1 / 10 : ℝ) : ℂ)‖ - 1) (‖((1 / 2 : ℝ) : ℂ)‖ - 2)
            (13 / 2 - ‖((1 / 10 : ℝ) : ℂ)‖ - 1) (-1)) +
      (13 / 2 - 1) * (13 / 2 - 2) /
        ((‖((1 / 10 : ℝ) : ℂ)‖ - 1) * (‖((1 / 2 : ℝ) : ℂ)‖ - 1) *
          (‖((1 / 2 : ℝ) : ℂ)‖ - 2)) ≤ 1 / (2 * (1 - (0 : ℝ))) + 1 := by
    rw [ha_norm, hb_norm]
    exact witness_hcond_sp_op.trans (by norm_num)
  exact ⟨((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 13 / 2, 0,
    fun z ↦ z + (1 / 2 : ℂ) * z ^ 2, ha, hb, ha1, hb1, hb2, hc, le_rfl, zero_lt_one, hcond,
    isRotatedBoundedTurning_zero_add_half_sq, quad_half_ne_id,
    isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning ha hb ha1 hb1 hb2 hc
      zero_lt_one hcond isRotatedBoundedTurning_zero_add_half_sq⟩

/-- Joint non-vacuity witness for `isParabolicStarlike_clausenHohlovOp_of_isSchlicht`: all
hypotheses hold at `(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` on the Koebe function `Complex.koebeFun`,
yielding `IsParabolicStarlike`. -/
theorem exists_witness_isParabolicStarlike_op_schlicht :
    ∃ (a b : ℂ) (c : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ + ‖b‖ + 2 < c ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((2 * (ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          5 * (‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 ∧
      Complex.IsSchlicht f ∧ f ≠ id ∧
      IsParabolicStarlike (clausenHohlovOp a b (c : ℂ) f) := by
  obtain ⟨ha, hb, _, _⟩ := witness_params_props
  obtain ⟨hc, hcond⟩ := witness_ucv_kernel_hcond
  have hkoebe : Complex.IsSchlicht Complex.koebeFun :=
    Complex.isStarlikeOfOrder_zero_koebeFun.isSchlicht le_rfl
  exact ⟨((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 13 / 2, Complex.koebeFun, ha, hb, hc, hcond,
    hkoebe, koebeFun_ne_id,
    isParabolicStarlike_clausenHohlovOp_of_isSchlicht ha hb hc hcond hkoebe⟩

end Papers.arxiv_2205_13389
