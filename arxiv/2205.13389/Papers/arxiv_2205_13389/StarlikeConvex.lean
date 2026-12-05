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
# Disk-Starlikeness and Disk-Convexity of the Clausen–Hohlov Operator

This module formalizes all results from Sections 2 and 3 of K. Chandrasekran and
D. J. Prabhakaran, *New Hohlov Type Integral Operator involving Clausen's Hypergeometric
Functions* (`arXiv:2205.13389`), establishing sufficient hypergeometric conditions for the
Clausen kernel `clausenKernel` and the Clausen–Hohlov convolution operator `clausenHohlovOp` to
map the rotated bounded-turning class `IsRotatedBoundedTurning` ($\mathcal{R}(\beta)$) and the
schlicht class `Complex.IsSchlicht` ($\mathcal{S}$) into the disk-starlike class
`IsDiskStarlike` ($\mathcal{S}^*_\lambda$) and the disk-convex class `IsDiskConvex`
($\mathcal{C}_\lambda$).

All results except the two schlicht-domain mapping theorems
(`isDiskStarlike_clausenHohlovOp_of_isSchlicht` and
`isDiskConvex_clausenHohlovOp_of_isSchlicht`, together with their Koebe-function witnesses) are
proved under standard Lean axioms. Those two theorems additionally depend on the allowlisted
`PaperLib` megatheorem `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht`
(de Branges' theorem / Bieberbach conjecture) via
`Complex.norm_iteratedDeriv_zero_div_factorial_le`.

## Main declarations

- `Papers.arxiv_2205_13389.isDiskStarlike_clausenKernel`: sufficient hypergeometric condition
  for `clausenKernel a b c` to belong to `IsDiskStarlike lam`.
- `Papers.arxiv_2205_13389.isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning`:
  repaired sufficient condition for `clausenHohlovOp a b c` to map `IsRotatedBoundedTurning β`
  into `IsDiskStarlike lam`.
- `Papers.arxiv_2205_13389.exists_counterexample_theorem_2_3`: concrete counterexample showing
  that omitting `‖a‖ + ‖b‖ < c` in the rotated bounded-turning disk-starlikeness theorem fails.
- `Papers.arxiv_2205_13389.isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning`:
  `lam = 1` specialization mapping `IsRotatedBoundedTurning β` into `IsDiskStarlike 1`.
- `Papers.arxiv_2205_13389.isDiskStarlike_clausenHohlovOp_of_isSchlicht`: sufficient condition
  for `clausenHohlovOp a b c` to map `Complex.IsSchlicht` into `IsDiskStarlike lam`.
- `Papers.arxiv_2205_13389.isDiskConvex_clausenKernel`: sufficient condition for
  `clausenKernel a b c` to belong to `IsDiskConvex lam`.
- `Papers.arxiv_2205_13389.isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning`: sufficient
  condition for `clausenHohlovOp a b c` to map `IsRotatedBoundedTurning β` into
  `IsDiskConvex lam`.
- `Papers.arxiv_2205_13389.isDiskConvex_clausenHohlovOp_of_isSchlicht`: sufficient condition
  for `clausenHohlovOp a b c` to map `Complex.IsSchlicht` into `IsDiskConvex lam`.
- Concrete joint non-vacuity witnesses at `(a, b, c) = (1 / 10, 1 / 2, 13 / 2)` for every
  theorem above.

## Source correspondence

In `main.tex` (Sections 2–3, lines 379–561):
- Lines 380–407 (Theorem 2.1, `\eqref{ch3thm1eq1}`):
  `isDiskStarlike_clausenKernel`.
- Lines 409–449 (Theorem 2.3, `\eqref{ch3thm2eq1}`):
  `isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` (repaired) and
  `exists_counterexample_theorem_2_3` (counterexample to the un-repaired statement).
- Lines 453–459 (Corollary 2.6):
  `isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning`.
- Lines 462–498 (Theorem 2.7, `\eqref{ch3thm3eq1}`):
  `isDiskStarlike_clausenHohlovOp_of_isSchlicht`.
- Lines 500–510 (Theorem 3.1, `\eqref{ch3thm10eq10}`):
  `isDiskConvex_clausenKernel`.
- Lines 511–518 (Theorem 3.2, `\eqref{ch3thm11eq1}`):
  `isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning`.
- Lines 519–561 (Theorem 3.3, `\eqref{ch3thm12eq1}`):
  `isDiskConvex_clausenHohlovOp_of_isSchlicht`.

## Formalization Notes

Theorem 2.3 in `arXiv:2205.13389v1` states
`c > max{|a| + 1, |a| + |b| - 1}`, which omits the convergence requirement `c > |a| + |b|`
needed to apply `\eqref{inteq6}` (`tsum_realClausenUnitCoeff`). For `|a| + |b| - 1 < c < |a| + |b|`,
`Real.Gamma (c - |a| - |b|) < 0` flips the sign of the left-hand side of `\eqref{ch3thm2eq1}`
while the series diverges, as demonstrated by `exists_counterexample_theorem_2_3` at
`(a, b, c, lam, β) = (2, 6, 15 / 2, 1, 0)` and `f(z) = z + (1 / 2) * z ^ 2`. Strengthening the
hypothesis to `max (‖a‖ + 1) (‖a‖ + ‖b‖) < c` repairs the theorem cleanly
(`isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2205_13389

/-! ### Private Weighted Summation Identities for Shifted Clausen Coefficients -/

private lemma realClausenUnitCoeff_zero (a b c : ℝ) : realClausenUnitCoeff a b c 0 = 1 := by
  simp [realClausenUnitCoeff_def]

private lemma summable_realClausenUnitCoeff_of_pos {a b c : ℝ} (hc : 0 < c) (hcab : a + b < c) :
    Summable (realClausenUnitCoeff a b c) :=
  summable_realClausenUnitCoeff
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)

private lemma tsum_weight_linear_realClausenUnitCoeff {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 1 < c) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff a b c (n + 1)) ∧
    (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ((a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          lam * realGaussHypergeomCont a b (c - a) (-1)) - lam := by
  have hc_pos : 0 < c := by linarith
  have h1_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * realClausenUnitCoeff a b c m) :=
    summable_realClausenUnitCoeff_mul_succ ha hb hc
  have h0_sum : Summable (realClausenUnitCoeff a b c) :=
    summable_realClausenUnitCoeff_of_pos hc_pos (by linarith)
  have hcomb_sum :
      Summable (fun m : ℕ ↦ (((m : ℝ) + 1) + (lam - 1)) * realClausenUnitCoeff a b c m) :=
    (h1_sum.add (h0_sum.mul_left (lam - 1))).congr fun m ↦ by ring
  have hshift_eq :
      (fun n : ℕ ↦ ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff a b c (n + 1)) =
        fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) + (lam - 1)) *
          realClausenUnitCoeff a b c (n + 1) := by
    ext n; push_cast; ring
  refine ⟨hshift_eq ▸ hcomb_sum.comp_injective Nat.succ_injective, ?_⟩
  have h0 := hcomb_sum.tsum_eq_zero_add
  have hterm0 : ((((0 : ℕ) : ℝ) + 1) + (lam - 1)) * realClausenUnitCoeff a b c 0 = lam := by
    rw [realClausenUnitCoeff_zero]; norm_num
  have hsum_val :
      (∑' m : ℕ, (((m : ℝ) + 1) + (lam - 1)) * realClausenUnitCoeff a b c m) =
        (∑' m : ℕ, ((m : ℝ) + 1) * realClausenUnitCoeff a b c m) +
          (lam - 1) * ∑' m : ℕ, realClausenUnitCoeff a b c m := by
    rw [← tsum_mul_left, ← h1_sum.tsum_add (h0_sum.mul_left (lam - 1))]
    exact tsum_congr fun m ↦ by ring
  rw [hshift_eq]
  have htail :
      (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) + 1) + (lam - 1)) * realClausenUnitCoeff a b c (n + 1)) =
        (∑' m : ℕ, (((m : ℝ) + 1) + (lam - 1)) * realClausenUnitCoeff a b c m) - lam := by
    linarith [h0, hterm0]
  rw [htail, hsum_val, tsum_realClausenUnitCoeff_mul_succ ha hb hc,
    tsum_realClausenUnitCoeff hc_pos (by linarith) (by linarith) (by linarith)]
  ring

private lemma tsum_weight_quad_realClausenUnitCoeff {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 2 < c) :
    Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) ∧
    (∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
              ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
            realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1) +
          ((lam + 2) * a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          lam * realGaussHypergeomCont a b (c - a) (-1)) - lam := by
  have h2_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c m) :=
    summable_realClausenUnitCoeff_mul_succ_sq ha hb hc
  have h1_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * realClausenUnitCoeff a b c m) :=
    summable_realClausenUnitCoeff_mul_succ ha hb (by linarith)
  have hcomb_sum :
      Summable (fun m : ℕ ↦
        (((m : ℝ) + 1) * (((m : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c m) :=
    (h2_sum.add (h1_sum.mul_left (lam - 1))).congr fun m ↦ by ring
  have hshift_eq :
      (fun n : ℕ ↦ ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) =
        fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c (n + 1) := by
    ext n; push_cast; ring
  refine ⟨hshift_eq ▸ hcomb_sum.comp_injective Nat.succ_injective, ?_⟩
  have h0 := hcomb_sum.tsum_eq_zero_add
  have hterm0 :
      ((((0 : ℕ) : ℝ) + 1) * ((((0 : ℕ) : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c 0 =
        lam := by
    rw [realClausenUnitCoeff_zero]; norm_num
  have hsum_val :
      (∑' m : ℕ, (((m : ℝ) + 1) * (((m : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c m) =
        (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c m) +
          (lam - 1) * ∑' m : ℕ, ((m : ℝ) + 1) * realClausenUnitCoeff a b c m := by
    rw [← tsum_mul_left, ← h2_sum.tsum_add (h1_sum.mul_left (lam - 1))]
    exact tsum_congr fun m ↦ by ring
  rw [hshift_eq]
  have htail :
      (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c (n + 1)) =
        (∑' m : ℕ, (((m : ℝ) + 1) * (((m : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c m) - lam := by
    linarith [h0, hterm0]
  rw [htail, hsum_val, tsum_realClausenUnitCoeff_mul_succ_sq ha hb hc,
    tsum_realClausenUnitCoeff_mul_succ ha hb (by linarith)]
  ring

private lemma tsum_weight_cube_realClausenUnitCoeff {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b + 3 < c) :
    Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) ^ 2 * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) ∧
    (∑' n : ℕ, ((n + 2 : ℝ) ^ 2 * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 6).eval b /
              ((ascPochhammer ℝ 3).eval (c - a) * (ascPochhammer ℝ 3).eval (c - a - b - 3))) *
            realGaussHypergeomCont (a + 3) (b + 6) (c - a + 3) (-1) +
          ((lam + 5) * (ascPochhammer ℝ 2).eval a * (ascPochhammer ℝ 4).eval b /
              ((ascPochhammer ℝ 2).eval (c - a) * (ascPochhammer ℝ 2).eval (c - a - b - 2))) *
            realGaussHypergeomCont (a + 2) (b + 4) (c - a + 2) (-1) +
          ((3 * lam + 4) * a * (ascPochhammer ℝ 2).eval b / ((c - a) * (c - a - b - 1))) *
            realGaussHypergeomCont (a + 1) (b + 2) (c - a + 1) (-1) +
          lam * realGaussHypergeomCont a b (c - a) (-1)) - lam := by
  have h3_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * realClausenUnitCoeff a b c m) :=
    summable_realClausenUnitCoeff_mul_succ_cube ha hb hc
  have h2_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c m) :=
    summable_realClausenUnitCoeff_mul_succ_sq ha hb (by linarith)
  have hcomb_sum :
      Summable (fun m : ℕ ↦
        (((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c m) :=
    (h3_sum.add (h2_sum.mul_left (lam - 1))).congr fun m ↦ by ring
  have hshift_eq :
      (fun n : ℕ ↦
        ((n + 2 : ℝ) ^ 2 * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff a b c (n + 1)) =
        fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ((((n + 1 : ℕ) : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c (n + 1) := by
    ext n; push_cast; ring
  refine ⟨hshift_eq ▸ hcomb_sum.comp_injective Nat.succ_injective, ?_⟩
  have h0 := hcomb_sum.tsum_eq_zero_add
  have hterm0 :
      ((((0 : ℕ) : ℝ) + 1) ^ 2 * ((((0 : ℕ) : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c 0 =
        lam := by
    rw [realClausenUnitCoeff_zero]; norm_num
  have hsum_val :
      (∑' m : ℕ, (((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1) + lam - 1)) * realClausenUnitCoeff a b c m) =
        (∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * realClausenUnitCoeff a b c m) +
          (lam - 1) * ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * realClausenUnitCoeff a b c m := by
    rw [← tsum_mul_left, ← h3_sum.tsum_add (h2_sum.mul_left (lam - 1))]
    exact tsum_congr fun m ↦ by ring
  rw [hshift_eq]
  have htail :
      (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ((((n + 1 : ℕ) : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c (n + 1)) =
        (∑' m : ℕ, (((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1) + lam - 1)) *
          realClausenUnitCoeff a b c m) - lam := by
    linarith [h0, hterm0]
  rw [htail, hsum_val, tsum_realClausenUnitCoeff_mul_succ_cube ha hb hc,
    tsum_realClausenUnitCoeff_mul_succ_sq ha hb (by linarith)]
  ring

private lemma tsum_weight_reciprocal_realClausenUnitCoeff {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hc : max (a + 1) (a + b) < c) :
    Summable (fun n : ℕ ↦
      (((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff a b c (n + 1)) ∧
    (∑' n : ℕ, (((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff a b c (n + 1)) =
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (((lam - 1) * (c - a - b) * (c - a - 1) / ((a - 1) * (b - 1) * (b - 2))) *
            realGaussHypergeomCont (a - 1) (b - 2) (c - a - 1) (-1) +
          realGaussHypergeomCont a b (c - a) (-1)) -
        (lam - 1) * (c - 1) * (c - 2) / ((a - 1) * (b - 1) * (b - 2)) - lam := by
  have hca1 : a + 1 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hcab : a + b < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc_pos : 0 < c := by linarith
  have hc_max : max (a + 1) (a + b - 1) < c := max_lt hca1 (by linarith)
  have h0_sum : Summable (realClausenUnitCoeff a b c) :=
    summable_realClausenUnitCoeff_of_pos hc_pos hcab
  have hdiv_sum : Summable (fun m : ℕ ↦ realClausenUnitCoeff a b c m / ((m : ℝ) + 1)) :=
    summable_realClausenUnitCoeff_div_succ hc_pos (by linarith)
  have hcomb_sum :
      Summable (fun m : ℕ ↦
        realClausenUnitCoeff a b c m +
          (lam - 1) * (realClausenUnitCoeff a b c m / ((m : ℝ) + 1))) :=
    h0_sum.add (hdiv_sum.mul_left (lam - 1))
  have hshift_eq :
      (fun n : ℕ ↦
        (((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff a b c (n + 1)) =
        fun n : ℕ ↦ realClausenUnitCoeff a b c (n + 1) +
          (lam - 1) * (realClausenUnitCoeff a b c (n + 1) / (((n + 1 : ℕ) : ℝ) + 1)) := by
    ext n
    have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring
  refine ⟨hshift_eq ▸ hcomb_sum.comp_injective Nat.succ_injective, ?_⟩
  have h0 := hcomb_sum.tsum_eq_zero_add
  have hterm0 :
      realClausenUnitCoeff a b c 0 +
          (lam - 1) * (realClausenUnitCoeff a b c 0 / (((0 : ℕ) : ℝ) + 1)) = lam := by
    rw [realClausenUnitCoeff_zero]; norm_num
  have hsum_val :
      (∑' m : ℕ, (realClausenUnitCoeff a b c m +
          (lam - 1) * (realClausenUnitCoeff a b c m / ((m : ℝ) + 1)))) =
        (∑' m : ℕ, realClausenUnitCoeff a b c m) +
          (lam - 1) * ∑' m : ℕ, realClausenUnitCoeff a b c m / ((m : ℝ) + 1) := by
    rw [← tsum_mul_left, ← h0_sum.tsum_add (hdiv_sum.mul_left (lam - 1))]
  rw [hshift_eq]
  have htail :
      (∑' n : ℕ, (realClausenUnitCoeff a b c (n + 1) +
          (lam - 1) * (realClausenUnitCoeff a b c (n + 1) / (((n + 1 : ℕ) : ℝ) + 1)))) =
        (∑' m : ℕ, (realClausenUnitCoeff a b c m +
          (lam - 1) * (realClausenUnitCoeff a b c m / ((m : ℝ) + 1)))) - lam := by
    linarith [h0, hterm0]
  have hpoch_c : (ascPochhammer ℝ 2).eval (c - 2) = (c - 2) * (c - 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    ring
  have hpoch_b : (ascPochhammer ℝ 2).eval (b - 2) = (b - 2) * (b - 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    ring
  rw [htail, hsum_val,
    tsum_realClausenUnitCoeff hc_pos (by linarith) (by linarith) hcab,
    tsum_realClausenUnitCoeff_div_succ ha hb ha1 hb1 hb2 hc_max (by linarith),
    hpoch_c, hpoch_b]
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb2' : b - 2 ≠ 0 := sub_ne_zero.mpr hb2
  have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [ha1', hb1', hb2', hGca_ne, hGcb_ne]
  ring

private lemma norm_taylorCoeffZero_clausenKernel_succ_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 1)‖ ≤
      realClausenUnitCoeff ‖a‖ ‖b‖ c n := by
  have hc₁ : ∀ k : ℕ, (c : ℂ) / 2 + k ≠ 0 := fun k ↦ by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : c / 2 + k ≠ 0)
  have hc₂ : ∀ k : ℕ, ((c : ℂ) + 1) / 2 + k ≠ 0 := fun k ↦ by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : (c + 1) / 2 + k ≠ 0)
  rw [taylorCoeffZero_clausenKernel_succ hc₁ hc₂ n]
  exact norm_clausenUnitCoeff_le a b hc n

private lemma norm_taylorCoeffZero_le_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (n : ℕ) : ‖Complex.taylorCoeffZero f n‖ ≤ (n : ℝ) := by
  rw [Complex.taylorCoeffZero_def]
  exact Complex.norm_iteratedDeriv_zero_div_factorial_le hf n

private lemma norm_taylorCoeffZero_clausenHohlovOp_le_of_isRotatedBoundedTurning
    (a b : ℂ) {c β : ℝ} (hc : 0 < c) {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
      realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ)) :=
  (norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)).trans
    (mul_le_mul_of_nonneg_left (hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2))
      (realClausenUnitCoeff_nonneg (norm_nonneg a) (norm_nonneg b) hc (n + 1)))

private lemma norm_taylorCoeffZero_clausenHohlovOp_le_of_isSchlicht
    (a b : ℂ) {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (n : ℕ) :
    ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
      realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * ((n + 2 : ℕ) : ℝ) :=
  (norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)).trans
    (mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_le_of_isSchlicht hf (n + 2))
      (realClausenUnitCoeff_nonneg (norm_nonneg a) (norm_nonneg b) hc (n + 1)))

/-! ### Private Lower Bound on `realGaussHypergeomCont 2 6 (11 / 2) (-1)` for the Counterexample -/

private lemma ascPochhammer_two_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 / (n.factorial : ℝ) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    calc (ascPochhammer ℝ k).eval 2 * (2 + (k : ℝ)) / (((k : ℝ) + 1) * (k.factorial : ℝ))
        = ((ascPochhammer ℝ k).eval 2 / (k.factorial : ℝ)) * ((2 + (k : ℝ)) / ((k : ℝ) + 1)) := by
          field_simp [hfk, hk1]
      _ = ((k : ℝ) + 1) * ((2 + (k : ℝ)) / ((k : ℝ) + 1)) := by rw [ih]
      _ = (k : ℝ) + 1 + 1 := by field_simp [hk1]; ring

private lemma abs_ascPochhammer_neg_half_div_eleven_half_le (m : ℕ) :
    |(ascPochhammer ℝ (m + 1)).eval (-1 / 2 : ℝ)| /
        (ascPochhammer ℝ (m + 1)).eval (11 / 2 : ℝ) ≤ 1 / 11 := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
      one_mul, Nat.cast_zero, add_zero]
    norm_num
  | succ k ih =>
    have hden_pos : 0 < (ascPochhammer ℝ (k + 1)).eval (11 / 2 : ℝ) :=
      ascPochhammer_pos (k + 1) (11 / 2 : ℝ) (by norm_num)
    have hstep_pos : 0 < (11 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    have hnum_nn : 0 ≤ (-1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrat_le : |(-1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ)| /
        ((11 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [abs_of_nonneg hnum_nn, div_le_one hstep_pos]
      linarith
    rw [ascPochhammer_succ_eval (k + 1), ascPochhammer_succ_eval (k + 1), abs_mul, mul_div_mul_comm]
    calc (|(ascPochhammer ℝ (k + 1)).eval (-1 / 2 : ℝ)| /
            (ascPochhammer ℝ (k + 1)).eval (11 / 2 : ℝ)) *
          (|(-1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ)| / ((11 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 11 : ℝ) * 1 :=
          mul_le_mul ih hrat_le (div_nonneg (abs_nonneg _) hstep_pos.le) (by norm_num)
      _ = 1 / 11 := mul_one _

private lemma summable_add_two_mul_half_pow :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)) := by
  have hle : ∀ m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1) ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have hk_ratio : (((k : ℝ) + 3) / ((k : ℝ) + 2)) * (1 / 2 : ℝ) ≤ 3 / 4 := by
        have hk2 : 0 < (k : ℝ) + 2 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hk2]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      calc (((k + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1 + 1)
          = (((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1)) *
              ((((k : ℝ) + 3) / ((k : ℝ) + 2)) * (1 / 2 : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp [hk2_ne]; ring
        _ ≤ ((3 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * (3 / 4 : ℝ) :=
            mul_le_mul ih hk_ratio (by positivity) (by positivity)
        _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 2 : ℝ))

private lemma tsum_add_two_mul_half_pow :
    (∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)) = 3 := by
  have hS := summable_add_two_mul_half_pow
  have hG : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsplit :
      (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 2)) =
        (1 / 2 : ℝ) * (∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)) +
          (1 / 4 : ℝ) * (∑' m : ℕ, (1 / 2 : ℝ) ^ m) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hS.mul_left (1 / 2 : ℝ)).tsum_add (hG.mul_left (1 / 4 : ℝ))]
    refine tsum_congr fun m ↦ ?_
    push_cast
    rw [pow_succ _ (m + 1), pow_succ _ m]
    ring
  have h0 := hS.tsum_eq_zero_add
  have h0_val : (((0 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (0 + 1) = 1 := by norm_num
  have hG_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith [h0, h0_val, hsplit, hG_val]

private lemma two_div_eleven_le_realGaussHypergeomCont_witness :
    (2 / 11 : ℝ) ≤ realGaussHypergeomCont 2 6 (11 / 2 : ℝ) (-1) := by
  rw [realGaussHypergeomCont_neg_one, show (11 / 2 : ℝ) - 6 = -1 / 2 by norm_num,
    ordinaryHypergeometric_eq_tsum]
  let g : ℕ → ℝ := fun n ↦
    ordinaryHypergeometricCoefficient (2 : ℝ) (-1 / 2 : ℝ) (11 / 2 : ℝ) n * (1 / 2 : ℝ) ^ n
  have hg_abs : ∀ m : ℕ, |g (m + 1)| ≤
      (1 / 11 : ℝ) * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
    have h2_pos : 0 < (ascPochhammer ℝ (m + 1)).eval 2 :=
      ascPochhammer_pos (m + 1) 2 (by norm_num)
    have h11_pos : 0 < (ascPochhammer ℝ (m + 1)).eval (11 / 2 : ℝ) :=
      ascPochhammer_pos (m + 1) (11 / 2 : ℝ) (by norm_num)
    have hfac_pos : (0 : ℝ) < (m + 1).factorial := Nat.cast_pos.mpr (m + 1).factorial_pos
    have h2_eq := ascPochhammer_two_div_factorial (m + 1)
    have hrat := abs_ascPochhammer_neg_half_div_eleven_half_le m
    have hg_eq : |g (m + 1)| =
        ((ascPochhammer ℝ (m + 1)).eval 2 / ((m + 1).factorial : ℝ)) *
          (|(ascPochhammer ℝ (m + 1)).eval (-1 / 2 : ℝ)| /
            (ascPochhammer ℝ (m + 1)).eval (11 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by
      dsimp only [g, ordinaryHypergeometricCoefficient]
      simp only [abs_mul, abs_inv, abs_pow, abs_of_pos h2_pos, abs_of_pos h11_pos,
        abs_of_pos hfac_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hg_eq, h2_eq]
    have h1 : (((m + 1 : ℕ) : ℝ) + 1) *
          (|(ascPochhammer ℝ (m + 1)).eval (-1 / 2 : ℝ)| /
            (ascPochhammer ℝ (m + 1)).eval (11 / 2 : ℝ)) ≤
        (((m + 1 : ℕ) : ℝ) + 1) * (1 / 11 : ℝ) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))
    push_cast at h2 ⊢
    linarith
  have hg_succ_sum : Summable (fun m : ℕ ↦ g (m + 1)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hg_abs
      (summable_add_two_mul_half_pow.mul_left (1 / 11 : ℝ))).of_abs
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp hg_succ_sum
  have hg0 : g 0 = 1 := by simp [g, ordinaryHypergeometricCoefficient]
  have htail_ge : -(3 / 11 : ℝ) ≤ ∑' m : ℕ, g (m + 1) := by
    have hbound_sum :
        Summable (fun m : ℕ ↦ -((1 / 11 : ℝ) * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)))) :=
      (summable_add_two_mul_half_pow.mul_left (1 / 11 : ℝ)).neg
    have hle := Summable.tsum_le_tsum (fun m ↦ neg_le_of_abs_le (hg_abs m)) hbound_sum hg_succ_sum
    rw [tsum_neg, tsum_mul_left, tsum_add_two_mul_half_pow] at hle
    linarith
  have hsum_ge : (8 / 11 : ℝ) ≤ ∑' n : ℕ, g n := by
    rw [hg_sum.tsum_eq_zero_add, hg0]
    linarith
  have hpow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  dsimp only
  have htsum_eq :
      (∑' n : ℕ, (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2 *
          (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) *
          ((ascPochhammer ℝ n).eval (11 / 2 : ℝ))⁻¹) • (1 / 2 : ℝ) ^ n)) = ∑' n : ℕ, g n :=
    tsum_congr fun n ↦ by
      simp only [g, ordinaryHypergeometricCoefficient, smul_eq_mul]
  rw [hpow, htsum_eq]
  linarith

/-! ### 1. Starlikeness Results for the Clausen Kernel and Convolution Operator -/

/-- Sufficient hypergeometric condition for the Clausen kernel `clausenKernel a b c` to belong to
`IsDiskStarlike lam`. -/
theorem isDiskStarlike_clausenKernel {a b : ℂ} {c lam : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 1 < c) (hlam : 0 < lam)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          lam * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 * lam) :
    IsDiskStarlike lam (clausenKernel a b (c : ℂ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hsum_maj, htsum_maj⟩ :=
    tsum_weight_linear_realClausenUnitCoeff (lam := lam) ha_pos hb_pos hc
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖ ≤
        ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := fun n ↦
    mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_clausenKernel_succ_le a b hc_pos (n + 1))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) + lam - 1) * ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hle_term hsum_maj
  refine isDiskStarlike_of_tsum_le hlam (isNormalizedAnalytic_clausenKernel_of_pos a b hc_pos)
    hsum_lhs ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ ≤ lam := by linarith [htsum_maj, hcond]

/-- Repaired sufficient hypergeometric condition for the Clausen–Hohlov operator
`clausenHohlovOp a b c` to map `IsRotatedBoundedTurning β` into `IsDiskStarlike lam`, requiring
`max (‖a‖ + 1) (‖a‖ + ‖b‖) < c`. -/
theorem isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning {a b : ℂ} {c lam β : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : ‖a‖ ≠ 1) (hb1 : ‖b‖ ≠ 1) (hb2 : ‖b‖ ≠ 2)
    (hc : max (‖a‖ + 1) (‖a‖ + ‖b‖) < c) (hlam : 0 < lam) (hβ : β < 1)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (((lam - 1) * (c - ‖a‖ - ‖b‖) * (c - ‖a‖ - 1) /
              ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤
        lam * (1 + 1 / (2 * (1 - β))) +
          (lam - 1) * (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)))
    {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    IsDiskStarlike lam (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith [lt_of_le_of_lt (le_max_right (‖a‖ + 1) (‖a‖ + ‖b‖)) hc]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  obtain ⟨hsum_w, htsum_w⟩ :=
    tsum_weight_reciprocal_realClausenUnitCoeff (lam := lam) ha_pos hb_pos ha1 hb1 hb2 hc
  have hsum_maj :
      Summable (fun n : ℕ ↦
        (2 * (1 - β)) *
          ((((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1))) :=
    hsum_w.mul_left (2 * (1 - β))
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        (2 * (1 - β)) *
          ((((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
    intro n
    have hstep := norm_taylorCoeffZero_clausenHohlovOp_le_of_isRotatedBoundedTurning a b hc_pos hf n
    refine (mul_le_mul_of_nonneg_left hstep (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
    push_cast
    ring
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hle_term hsum_maj
  refine isDiskStarlike_of_tsum_le hlam
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum_lhs ?_
  have hbound :
      (∑' n : ℕ, (((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) ≤ lam / (2 * (1 - β)) := by
    have h1 : lam * (1 + 1 / (2 * (1 - β))) - lam = lam / (2 * (1 - β)) := by ring
    linarith [htsum_w, hcond, h1]
  calc (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (1 - β)) *
          ((((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ = (2 * (1 - β)) * ∑' n : ℕ,
          (((n + 2 : ℝ) + lam - 1) / (n + 2 : ℝ)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        tsum_mul_left
    _ ≤ (2 * (1 - β)) * (lam / (2 * (1 - β))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = lam := by field_simp [h1β.ne']

/-- Counterexample showing that weakening `max (‖a‖ + 1) (‖a‖ + ‖b‖) < c` to
`max (‖a‖ + 1) (‖a‖ + ‖b‖ - 1) < c` makes the rotated bounded-turning disk-starlikeness criterion
false even under `0 < lam ≤ 1` and `0 ≤ β < 1`. -/
theorem exists_counterexample_theorem_2_3 :
    ∃ (a b : ℂ) (c lam β : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ 0 < c ∧ ‖a‖ ≠ 1 ∧ ‖b‖ ≠ 1 ∧ ‖b‖ ≠ 2 ∧
      max (‖a‖ + 1) (‖a‖ + ‖b‖ - 1) < c ∧ 0 < lam ∧ lam ≤ 1 ∧ 0 ≤ β ∧ β < 1 ∧
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (((lam - 1) * (c - ‖a‖ - ‖b‖) * (c - ‖a‖ - 1) /
              ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ - 1) (‖b‖ - 2) (c - ‖a‖ - 1) (-1) +
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤
        lam * (1 + 1 / (2 * (1 - β))) +
          (lam - 1) * (c - 1) * (c - 2) / ((‖a‖ - 1) * (‖b‖ - 1) * (‖b‖ - 2)) ∧
      IsRotatedBoundedTurning β f ∧
      ¬ IsDiskStarlike lam (clausenHohlovOp a b (c : ℂ) f) := by
  refine ⟨(2 : ℂ), (6 : ℂ), (15 / 2 : ℝ), (1 : ℝ), (0 : ℝ),
    fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [h2, h6]
    have hG15 : Real.Gamma (15 / 2 : ℝ) = (143 / 4 : ℝ) * Real.Gamma (11 / 2 : ℝ) := by
      have h1 : Real.Gamma (15 / 2 : ℝ) = (13 / 2 : ℝ) * Real.Gamma (13 / 2 : ℝ) := by
        rw [show (15 / 2 : ℝ) = 13 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      have h2' : Real.Gamma (13 / 2 : ℝ) = (11 / 2 : ℝ) * Real.Gamma (11 / 2 : ℝ) := by
        rw [show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [h1, h2']; ring
    have hG3 : Real.Gamma (3 / 2 : ℝ) = (-1 / 4 : ℝ) * Real.Gamma (-1 / 2 : ℝ) := by
      have h1 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      have h2' : Real.Gamma (1 / 2 : ℝ) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [h1, h2']; ring
    have hG11_ne : Real.Gamma (11 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGnh_ne : Real.Gamma (-1 / 2 : ℝ) ≠ 0 := by
      intro h0
      have h1 : Real.Gamma (1 / 2 : ℝ) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [h0, mul_zero] at h1
      exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne' h1
    have hratio : Real.Gamma (15 / 2 : ℝ) * Real.Gamma (15 / 2 - 2 - 6) /
        (Real.Gamma (15 / 2 - 2) * Real.Gamma (15 / 2 - 6)) = -143 := by
      rw [show (15 / 2 : ℝ) - 2 - 6 = -1 / 2 by norm_num,
        show (15 / 2 : ℝ) - 2 = 11 / 2 by norm_num,
        show (15 / 2 : ℝ) - 6 = 3 / 2 by norm_num, hG15, hG3]
      have hnum : (143 / 4 : ℝ) * Real.Gamma (11 / 2 : ℝ) * Real.Gamma (-1 / 2 : ℝ) =
          -143 * (Real.Gamma (11 / 2 : ℝ) * ((-1 / 4 : ℝ) * Real.Gamma (-1 / 2 : ℝ))) := by ring
      have hden_ne : Real.Gamma (11 / 2 : ℝ) * ((-1 / 4 : ℝ) * Real.Gamma (-1 / 2 : ℝ)) ≠ 0 :=
        mul_ne_zero hG11_ne (mul_ne_zero (by norm_num) hGnh_ne)
      rw [hnum, mul_div_cancel_right₀ _ hden_ne]
    have hF_pos : (2 / 11 : ℝ) ≤ realGaussHypergeomCont 2 6 (15 / 2 - 2) (-1) := by
      rw [show (15 / 2 : ℝ) - 2 = 11 / 2 by norm_num]
      exact two_div_eleven_le_realGaussHypergeomCont_witness
    rw [hratio, sub_self]
    simp only [zero_mul, zero_div, zero_add, add_zero]
    have hrhs : (1 : ℝ) * (1 + 1 / (2 * (1 - 0))) = 3 / 2 := by norm_num
    linarith
  · exact isRotatedBoundedTurning_zero_add_half_sq
  · intro hstar
    have hc₁ : ∀ n : ℕ, ((15 / 2 : ℝ) : ℂ) / 2 + n ≠ 0 := fun n ↦ by
      exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (15 / 2 : ℝ) / 2 + n ≠ 0)
    have hc₂ : ∀ n : ℕ, (((15 / 2 : ℝ) : ℂ) + 1) / 2 + n ≠ 0 := fun n ↦ by
      exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : ((15 / 2 : ℝ) + 1) / 2 + n ≠ 0)
    have heq := eqOn_clausenHohlovOp_quadratic (a := (2 : ℂ)) (b := (6 : ℂ)) hc₁ hc₂ (1 / 2 : ℂ)
    have hquad := hstar.congr heq
    have hcoeff : clausenUnitCoeff (2 : ℂ) (6 : ℂ) ((15 / 2 : ℝ) : ℂ) 1 * (1 / 2 : ℂ) =
        (56 / 85 : ℂ) := by
      simp only [clausenUnitCoeff_def, ascPochhammer_succ_eval, ascPochhammer_zero,
        Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero, Nat.factorial_one, Nat.cast_one]
      norm_num
    rw [hcoeff] at hquad
    have hle := (isDiskStarlike_quadratic_iff zero_lt_one).mp hquad
    have hnorm : ‖(56 / 85 : ℂ)‖ = 56 / 85 := by norm_num
    rw [hnorm] at hle
    norm_num at hle

/-- Specialization at `lam = 1` mapping `IsRotatedBoundedTurning β` into `IsDiskStarlike 1` under
the sharp convergence condition `‖a‖ + ‖b‖ < c`. -/
theorem isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning {a b : ℂ} {c β : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ < c) (hβ : β < 1)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) ≤ 1 + 1 / (2 * (1 - β)))
    {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    IsDiskStarlike 1 (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hca : ‖a‖ < c := by linarith
  have hcb : ‖b‖ < c := by linarith
  have hc_pos : 0 < c := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have h0_sum : Summable (realClausenUnitCoeff ‖a‖ ‖b‖ c) :=
    summable_realClausenUnitCoeff_of_pos hc_pos hc
  have hsum_maj :
      Summable (fun n : ℕ ↦ (2 * (1 - β)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) :=
    (h0_sum.comp_injective Nat.succ_injective).mul_left (2 * (1 - β))
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) + 1 - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        (2 * (1 - β)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := fun n ↦ by
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hmac := hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2)
    have hu_nn : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg ha_pos.le hb_pos.le hc_pos (n + 1)
    have hstep :
        ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ)) :=
      hcoeff.trans (mul_le_mul_of_nonneg_left hmac hu_nn)
    refine (mul_le_mul_of_nonneg_left hstep (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hn2]
    ring
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) + 1 - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hle_term hsum_maj
  refine isDiskStarlike_of_tsum_le zero_lt_one
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum_lhs ?_
  have htail :
      (∑' n : ℕ, realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) =
        (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
            (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
          realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1) - 1 := by
    have h0 := h0_sum.tsum_eq_zero_add
    rw [realClausenUnitCoeff_zero, tsum_realClausenUnitCoeff hc_pos hca hcb hc] at h0
    linarith
  have hbound : (∑' n : ℕ, realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) ≤ 1 / (2 * (1 - β)) := by
    linarith [htail, hcond]
  calc (∑' n : ℕ, ((n + 2 : ℝ) + 1 - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (1 - β)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ = (2 * (1 - β)) * ∑' n : ℕ, realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := tsum_mul_left
    _ ≤ (2 * (1 - β)) * (1 / (2 * (1 - β))) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1 := by field_simp [h1β.ne']

/-- Sufficient hypergeometric condition for the Clausen–Hohlov operator `clausenHohlovOp a b c` to
map the schlicht class `Complex.IsSchlicht` into `IsDiskStarlike lam`. -/
theorem isDiskStarlike_clausenHohlovOp_of_isSchlicht {a b : ℂ} {c lam : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 2 < c) (hlam : 0 < lam)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (((ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          ((lam + 2) * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ /
              ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          lam * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 * lam)
    {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    IsDiskStarlike lam (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hsum_maj, htsum_maj⟩ :=
    tsum_weight_quad_realClausenUnitCoeff (lam := lam) ha_pos hb_pos hc
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hdb := norm_taylorCoeffZero_le_of_isSchlicht hf (n + 2)
    have hu_nn : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg ha_pos.le hb_pos.le hc_pos (n + 1)
    have hstep :
        ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * ((n + 2 : ℕ) : ℝ) :=
      hcoeff.trans (mul_le_mul_of_nonneg_left hdb hu_nn)
    refine (mul_le_mul_of_nonneg_left hstep (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
    push_cast
    ring
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _))
      hle_term hsum_maj
  refine isDiskStarlike_of_tsum_le hlam
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum_lhs ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ ≤ lam := by linarith [htsum_maj, hcond]

/-! ### 2. Convexity Results for the Clausen Kernel and Convolution Operator -/

/-- Sufficient hypergeometric condition for the Clausen kernel `clausenKernel a b c` to belong to
`IsDiskConvex lam`. -/
theorem isDiskConvex_clausenKernel {a b : ℂ} {c lam : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 2 < c) (hlam : 0 < lam)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (((ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          ((lam + 2) * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ /
              ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          lam * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 * lam) :
    IsDiskConvex lam (clausenKernel a b (c : ℂ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hsum_maj, htsum_maj⟩ :=
    tsum_weight_quad_realClausenUnitCoeff (lam := lam) ha_pos hb_pos hc
  have hw_nn : ∀ n : ℕ, 0 ≤ (n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1) := fun n ↦
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖ ≤
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := fun n ↦
    mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_clausenKernel_succ_le a b hc_pos (n + 1))
      (hw_nn n)
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _)) hle_term hsum_maj
  refine isDiskConvex_of_tsum_le hlam (isNormalizedAnalytic_clausenKernel_of_pos a b hc_pos)
    hsum_lhs ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenKernel a b (c : ℂ)) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ ≤ lam := by linarith [htsum_maj, hcond]

/-- Sufficient hypergeometric condition for the Clausen–Hohlov operator `clausenHohlovOp a b c` to
map `IsRotatedBoundedTurning β` into `IsDiskConvex lam`. -/
theorem isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning {a b : ℂ} {c lam β : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 1 < c) (hlam : 0 < lam) (hβ : β < 1)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        ((‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ / ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          lam * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤
        lam * (1 / (2 * (1 - β)) + 1))
    {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    IsDiskConvex lam (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  obtain ⟨hsum_w, htsum_w⟩ :=
    tsum_weight_linear_realClausenUnitCoeff (lam := lam) ha_pos hb_pos hc
  have hsum_maj :
      Summable (fun n : ℕ ↦
        (2 * (1 - β)) * (((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1))) :=
    hsum_w.mul_left (2 * (1 - β))
  have hw_nn : ∀ n : ℕ, 0 ≤ (n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1) := fun n ↦
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        (2 * (1 - β)) * (((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hmac := hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2)
    have hu_nn : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg ha_pos.le hb_pos.le hc_pos (n + 1)
    have hstep :
        ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ)) :=
      hcoeff.trans (mul_le_mul_of_nonneg_left hmac hu_nn)
    refine (mul_le_mul_of_nonneg_left hstep (hw_nn n)).trans_eq ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hn2]
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _)) hle_term hsum_maj
  refine isDiskConvex_of_tsum_le hlam
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum_lhs ?_
  have hbound :
      (∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) ≤
        lam / (2 * (1 - β)) := by
    have h1 : lam * (1 / (2 * (1 - β)) + 1) - lam = lam / (2 * (1 - β)) := by ring
    linarith [htsum_w, hcond, h1]
  calc (∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, (2 * (1 - β)) *
          (((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1)) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ = (2 * (1 - β)) *
          ∑' n : ℕ, ((n + 2 : ℝ) + lam - 1) * realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        tsum_mul_left
    _ ≤ (2 * (1 - β)) * (lam / (2 * (1 - β))) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = lam := by field_simp [h1β.ne']

/-- Sufficient hypergeometric condition for the Clausen–Hohlov operator `clausenHohlovOp a b c` to
map the schlicht class `Complex.IsSchlicht` into `IsDiskConvex lam`. -/
theorem isDiskConvex_clausenHohlovOp_of_isSchlicht {a b : ℂ} {c lam : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ‖a‖ + ‖b‖ + 3 < c) (hlam : 0 < lam)
    (hcond :
      (Real.Gamma c * Real.Gamma (c - ‖a‖ - ‖b‖) /
          (Real.Gamma (c - ‖a‖) * Real.Gamma (c - ‖b‖))) *
        (((ascPochhammer ℝ 3).eval ‖a‖ * (ascPochhammer ℝ 6).eval ‖b‖ /
              ((ascPochhammer ℝ 3).eval (c - ‖a‖) *
                (ascPochhammer ℝ 3).eval (c - ‖a‖ - ‖b‖ - 3))) *
            realGaussHypergeomCont (‖a‖ + 3) (‖b‖ + 6) (c - ‖a‖ + 3) (-1) +
          ((lam + 5) * (ascPochhammer ℝ 2).eval ‖a‖ * (ascPochhammer ℝ 4).eval ‖b‖ /
              ((ascPochhammer ℝ 2).eval (c - ‖a‖) *
                (ascPochhammer ℝ 2).eval (c - ‖a‖ - ‖b‖ - 2))) *
            realGaussHypergeomCont (‖a‖ + 2) (‖b‖ + 4) (c - ‖a‖ + 2) (-1) +
          ((3 * lam + 4) * ‖a‖ * (ascPochhammer ℝ 2).eval ‖b‖ /
              ((c - ‖a‖) * (c - ‖a‖ - ‖b‖ - 1))) *
            realGaussHypergeomCont (‖a‖ + 1) (‖b‖ + 2) (c - ‖a‖ + 1) (-1) +
          lam * realGaussHypergeomCont ‖a‖ ‖b‖ (c - ‖a‖) (-1)) ≤ 2 * lam)
    {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    IsDiskConvex lam (clausenHohlovOp a b (c : ℂ) f) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_pos : 0 < c := by linarith
  obtain ⟨hsum_maj, htsum_maj⟩ :=
    tsum_weight_cube_realClausenUnitCoeff (lam := lam) ha_pos hb_pos hc
  have hw_nn : ∀ n : ℕ, 0 ≤ (n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1) := fun n ↦
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
        ((n + 2 : ℝ) ^ 2 * ((n + 2 : ℝ) + lam - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) := by
    intro n
    have hcoeff := norm_taylorCoeffZero_clausenHohlovOp_succ_le a b hc_pos
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hdb := norm_taylorCoeffZero_le_of_isSchlicht hf (n + 2)
    have hu_nn : 0 ≤ realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
      realClausenUnitCoeff_nonneg ha_pos.le hb_pos.le hc_pos (n + 1)
    have hstep :
        ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖ ≤
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) * ((n + 2 : ℕ) : ℝ) :=
      hcoeff.trans (mul_le_mul_of_nonneg_left hdb hu_nn)
    refine (mul_le_mul_of_nonneg_left hstep (hw_nn n)).trans_eq ?_
    push_cast
    ring
  have hsum_lhs :
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _)) hle_term hsum_maj
  refine isDiskConvex_of_tsum_le hlam
    (isNormalizedAnalytic_clausenHohlovOp_of_pos a b hc_pos hf.isNormalizedAnalytic) hsum_lhs ?_
  calc (∑' n : ℕ, ((n + 2 : ℝ) * ((n + 2 : ℝ) + lam - 1)) *
          ‖Complex.taylorCoeffZero (clausenHohlovOp a b (c : ℂ) f) (n + 2)‖)
      ≤ ∑' n : ℕ, ((n + 2 : ℝ) ^ 2 * ((n + 2 : ℝ) + lam - 1)) *
          realClausenUnitCoeff ‖a‖ ‖b‖ c (n + 1) :=
        Summable.tsum_le_tsum hle_term hsum_lhs hsum_maj
    _ ≤ lam := by linarith [htsum_maj, hcond]

/-! ### 3. Concrete Joint Non-Vacuity Witnesses -/

private lemma summable_cube_witness :
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 2) ^ 3 * realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) := by
  have hs := (summable_realClausenUnitCoeff_mul_succ_cube
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 10 : ℝ) + 1 / 2 + 3 < 13 / 2)).comp_injective Nat.succ_injective
  refine hs.congr fun n ↦ ?_
  dsimp [Function.comp_def]
  push_cast
  ring

private lemma witness_u_nonneg (n : ℕ) :
    0 ≤ realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1) :=
  realClausenUnitCoeff_nonneg (by norm_num) (by norm_num) (by norm_num) (n + 1)

private lemma witness_cube_ge (n : ℕ) :
    4 * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 3 := by
  have hsq : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hcube : ((n : ℝ) + 2) ^ 3 = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 2 := by ring
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma starlike_witness_params :
    (1 / 10 : ℂ) ≠ 0 ∧ (1 / 2 : ℂ) ≠ 0 ∧
      ‖(1 / 10 : ℂ)‖ = 1 / 10 ∧ ‖(1 / 2 : ℂ)‖ = 1 / 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma tsum_witness_le_half_of_le_cube {w : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦
      w n * realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)))
    (hw : ∀ n : ℕ, w n ≤ ((n : ℝ) + 2) ^ 3) :
    (∑' n : ℕ, w n * realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) ≤
      1 / 2 :=
  (Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hw n) (witness_u_nonneg n))
    hsum summable_cube_witness).trans tsum_mul_cube_realClausenUnitCoeff_witness_le

private lemma witness_hcond_quad :
    (Real.Gamma (13 / 2) * Real.Gamma (13 / 2 - ‖(1 / 10 : ℂ)‖ - ‖(1 / 2 : ℂ)‖) /
        (Real.Gamma (13 / 2 - ‖(1 / 10 : ℂ)‖) * Real.Gamma (13 / 2 - ‖(1 / 2 : ℂ)‖))) *
      (((ascPochhammer ℝ 2).eval ‖(1 / 10 : ℂ)‖ * (ascPochhammer ℝ 4).eval ‖(1 / 2 : ℂ)‖ /
            ((ascPochhammer ℝ 2).eval (13 / 2 - ‖(1 / 10 : ℂ)‖) *
              (ascPochhammer ℝ 2).eval (13 / 2 - ‖(1 / 10 : ℂ)‖ - ‖(1 / 2 : ℂ)‖ - 2))) *
          realGaussHypergeomCont (‖(1 / 10 : ℂ)‖ + 2) (‖(1 / 2 : ℂ)‖ + 4)
            (13 / 2 - ‖(1 / 10 : ℂ)‖ + 2) (-1) +
        (((1 / 2 : ℝ) + 2) * ‖(1 / 10 : ℂ)‖ * (ascPochhammer ℝ 2).eval ‖(1 / 2 : ℂ)‖ /
            ((13 / 2 - ‖(1 / 10 : ℂ)‖) * (13 / 2 - ‖(1 / 10 : ℂ)‖ - ‖(1 / 2 : ℂ)‖ - 1))) *
          realGaussHypergeomCont (‖(1 / 10 : ℂ)‖ + 1) (‖(1 / 2 : ℂ)‖ + 2)
            (13 / 2 - ‖(1 / 10 : ℂ)‖ + 1) (-1) +
        (1 / 2 : ℝ) * realGaussHypergeomCont ‖(1 / 10 : ℂ)‖ ‖(1 / 2 : ℂ)‖
          (13 / 2 - ‖(1 / 10 : ℂ)‖) (-1)) ≤ 2 * (1 / 2 : ℝ) := by
  obtain ⟨_, _, hna, hnb⟩ := starlike_witness_params
  rw [hna, hnb]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_weight_quad_realClausenUnitCoeff (a := 1 / 10) (b := 1 / 2)
    (c := 13 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hle := tsum_witness_le_half_of_le_cube hsum_w fun n ↦ by
    have hcube : ((n : ℝ) + 2) ^ 3 = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((n : ℝ) + 2), Nat.cast_nonneg (α := ℝ) n]
  linarith [htsum_w, hle]

/-- Concrete joint non-vacuity witness for `isDiskStarlike_clausenKernel` at
`(a, b, c, lam) = (1 / 10, 1 / 2, 13 / 2, 1 / 2)`. -/
theorem isDiskStarlike_clausenKernel_witness :
    IsDiskStarlike (1 / 2 : ℝ)
      (clausenKernel (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ)) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  refine isDiskStarlike_clausenKernel ha hb (by rw [hna, hnb]; norm_num) (by norm_num) ?_
  rw [hna, hnb]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_weight_linear_realClausenUnitCoeff (a := 1 / 10) (b := 1 / 2)
    (c := 13 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hle := tsum_witness_le_half_of_le_cube hsum_w fun n ↦ by
    linarith [witness_cube_ge n, Nat.cast_nonneg (α := ℝ) n]
  linarith [htsum_w, hle]

/-- Concrete joint non-vacuity witness for
`isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` at
`(a, b, c, lam, β) = (1 / 10, 1 / 2, 13 / 2, 1 / 2, 0)` on `z ↦ z + (1 / 2) * z ^ 2`. -/
theorem isDiskStarlike_clausenHohlovOp_quadratic_witness :
    IsDiskStarlike (1 / 2 : ℝ)
      (clausenHohlovOp (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ)
        (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2)) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  refine isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning ha hb
    (by rw [hna]; norm_num) (by rw [hnb]; norm_num) (by rw [hnb]; norm_num)
    (by rw [hna, hnb]; norm_num) (by norm_num) (by norm_num) ?_
    isRotatedBoundedTurning_zero_add_half_sq
  rw [hna, hnb]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_weight_reciprocal_realClausenUnitCoeff (a := 1 / 10)
    (b := 1 / 2) (c := 13 / 2) (lam := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsum_scaled : Summable (fun n : ℕ ↦
      (8 * (((n + 2 : ℝ) + 1 / 2 - 1) / (n + 2 : ℝ))) *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) :=
    (hsum_w.mul_left 8).congr fun n ↦ by ring
  have hle_scaled := tsum_witness_le_half_of_le_cube hsum_scaled fun n ↦ by
    have hpos : 0 < (n : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [witness_cube_ge n, Nat.cast_nonneg (α := ℝ) n]
  have hsum_eq : (∑' n : ℕ, (8 * (((n + 2 : ℝ) + 1 / 2 - 1) / (n + 2 : ℝ))) *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) =
      8 * ∑' n : ℕ, (((n + 2 : ℝ) + 1 / 2 - 1) / (n + 2 : ℝ)) *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  linarith [htsum_w, hle_scaled, hsum_eq]

/-- Concrete joint non-vacuity witness for
`isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning` at
`(a, b, c, β) = (1 / 10, 1 / 2, 13 / 2, 0)` on `z ↦ z + (1 / 2) * z ^ 2`. -/
theorem isDiskStarlike_one_clausenHohlovOp_quadratic_witness :
    IsDiskStarlike 1
      (clausenHohlovOp (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ)
        (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2)) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  refine isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning ha hb
    (by rw [hna, hnb]; norm_num) (by norm_num) ?_ isRotatedBoundedTurning_zero_add_half_sq
  rw [hna, hnb]
  have h0_sum : Summable (realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ)) :=
    summable_realClausenUnitCoeff_of_pos (by norm_num) (by norm_num)
  have h0 := h0_sum.tsum_eq_zero_add
  rw [realClausenUnitCoeff_zero,
    tsum_realClausenUnitCoeff (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h0
  have hle := tsum_witness_le_half_of_le_cube (w := fun _ ↦ (1 : ℝ))
    ((h0_sum.comp_injective Nat.succ_injective).congr fun n ↦ by simp)
    fun n ↦ by linarith [witness_cube_ge n, Nat.cast_nonneg (α := ℝ) n]
  simp only [one_mul] at hle
  linarith [h0, hle]

/-- Concrete joint non-vacuity witness for `isDiskStarlike_clausenHohlovOp_of_isSchlicht` at
`(a, b, c, lam) = (1 / 10, 1 / 2, 13 / 2, 1 / 2)` on the Koebe function `Complex.koebeFun`. -/
theorem isDiskStarlike_clausenHohlovOp_koebeFun_witness :
    IsDiskStarlike (1 / 2 : ℝ)
      (clausenHohlovOp (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ) Complex.koebeFun) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  exact isDiskStarlike_clausenHohlovOp_of_isSchlicht ha hb
    (by rw [hna, hnb]; norm_num) (by norm_num) witness_hcond_quad
    (Complex.isStarlikeOfOrder_zero_koebeFun.isSchlicht le_rfl)

/-- Concrete joint non-vacuity witness for `isDiskConvex_clausenKernel` at
`(a, b, c, lam) = (1 / 10, 1 / 2, 13 / 2, 1 / 2)`. -/
theorem isDiskConvex_clausenKernel_witness :
    IsDiskConvex (1 / 2 : ℝ)
      (clausenKernel (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ)) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  exact isDiskConvex_clausenKernel ha hb (by rw [hna, hnb]; norm_num) (by norm_num)
    witness_hcond_quad

/-- Concrete joint non-vacuity witness for
`isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning` at
`(a, b, c, lam, β) = (1 / 10, 1 / 2, 13 / 2, 1 / 2, 0)` on `z ↦ z + (1 / 2) * z ^ 2`. -/
theorem isDiskConvex_clausenHohlovOp_quadratic_witness :
    IsDiskConvex (1 / 2 : ℝ)
      (clausenHohlovOp (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ)
        (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2)) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  refine isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning ha hb
    (by rw [hna, hnb]; norm_num) (by norm_num) (by norm_num) ?_
    isRotatedBoundedTurning_zero_add_half_sq
  rw [hna, hnb]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_weight_linear_realClausenUnitCoeff (a := 1 / 10) (b := 1 / 2)
    (c := 13 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsum_scaled : Summable (fun n : ℕ ↦
      (4 * ((n + 2 : ℝ) + 1 / 2 - 1)) *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) :=
    (hsum_w.mul_left 4).congr fun n ↦ by ring
  have hle_scaled := tsum_witness_le_half_of_le_cube hsum_scaled fun n ↦ by
    linarith [witness_cube_ge n]
  have hsum_eq : (∑' n : ℕ, (4 * ((n + 2 : ℝ) + 1 / 2 - 1)) *
      realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1)) =
      4 * ∑' n : ℕ, ((n + 2 : ℝ) + 1 / 2 - 1) *
        realClausenUnitCoeff (1 / 10 : ℝ) (1 / 2 : ℝ) (13 / 2 : ℝ) (n + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  linarith [htsum_w, hle_scaled, hsum_eq]

/-- Concrete joint non-vacuity witness for `isDiskConvex_clausenHohlovOp_of_isSchlicht` at
`(a, b, c, lam) = (1 / 10, 1 / 2, 13 / 2, 1 / 2)` on the Koebe function `Complex.koebeFun`. -/
theorem isDiskConvex_clausenHohlovOp_koebeFun_witness :
    IsDiskConvex (1 / 2 : ℝ)
      (clausenHohlovOp (1 / 10 : ℂ) (1 / 2 : ℂ) ((13 / 2 : ℝ) : ℂ) Complex.koebeFun) := by
  obtain ⟨ha, hb, hna, hnb⟩ := starlike_witness_params
  refine isDiskConvex_clausenHohlovOp_of_isSchlicht ha hb
    (by rw [hna, hnb]; norm_num) (by norm_num) ?_
    (Complex.isStarlikeOfOrder_zero_koebeFun.isSchlicht le_rfl)
  rw [hna, hnb]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_weight_cube_realClausenUnitCoeff (a := 1 / 10) (b := 1 / 2)
    (c := 13 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hle := tsum_witness_le_half_of_le_cube hsum_w fun n ↦ by
    have hcube : ((n : ℝ) + 2) ^ 3 = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((n : ℝ) + 2), Nat.cast_nonneg (α := ℝ) n]
  linarith [htsum_w, hle]

end Papers.arxiv_2205_13389
