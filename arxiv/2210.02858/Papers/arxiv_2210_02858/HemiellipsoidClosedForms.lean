module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02858.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2210_02858.HemiellipsoidArea
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Appell $F_1$ Closed Forms for Hemiellipsoid Curved Surface Areas
(Section 3 of `arXiv:2210.02858v1`)

This module derives the Appell $F_1$ evaluation of the unified hemiellipsoid surface-area
integral and proves **Theorem 4**, **Theorem 5**, and **Theorem 6, Case I** from Section 3 of
Pathan, Qureshi, and Majid (`arXiv:2210.02858v1`):

1. **Unified Appell $F_1$ formula**: for any positive semi-axes $u_0, v_0, w_0 > 0$ with
   $|1 - v_0^2 / u_0^2| < 1$ and $|1 - w_0^2 / u_0^2| < 1$,
   $$\mathrm{graphSurfaceArea}(\text{openEllipseDisk } u_0\,v_0, w)
     = \frac{2\pi v_0^2 w_0^2}{u_0^2}
       F_1\!\left(2; \frac{1}{2}, \frac{1}{2}; \frac{3}{2};
         1 - \frac{v_0^2}{u_0^2},\, 1 - \frac{w_0^2}{u_0^2}\right).$$
2. **Theorem 4**: for $a \ge b \ge c > 0$, the curved surface area of the
   hemiellipsoid $z = c\sqrt{1 - x^2/a^2 - y^2/b^2}$ above $z = 0$ is
   $\hat{S}_1 = \text{ellipsoidAreaFormS1 } a\,b\,c$.
3. **Theorem 5**: for $a \ge b \ge c > 0$, the curved surface area of the hemiellipsoid
   $y = b\sqrt{1 - x^2/a^2 - z^2/c^2}$ above $y = 0$ is
   $\hat{S}_1 = \text{ellipsoidAreaFormS1 } a\,b\,c$.
4. **Theorem 6, Case I**: for $a \ge b \ge c > 0$ with $a^2 / b^2 < 2$,
   the curved surface area of the hemiellipsoid $x = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above $x = 0$
   is $\hat{S}_2 = \text{ellipsoidAreaFormS2 } a\,b\,c$.

## Main declarations

* `Papers.arxiv_2210_02858.hemiellipsoidGraphArea_eq_appellF1`.
* `Papers.arxiv_2210_02858.hemiellipsoidAreaZ_eq`,
  `Papers.arxiv_2210_02858.hemiellipsoidAreaY_eq`,
  `Papers.arxiv_2210_02858.hemiellipsoidAreaZ_eq_hemiellipsoidAreaY`,
  `Papers.arxiv_2210_02858.hemiellipsoidAreaX_eq_caseOne`.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`, Section 3):
* Theorem 4, : `hemiellipsoidAreaZ_eq`.
* Theorem 5: `hemiellipsoidAreaY_eq`.
* Theorem 6, Case I, : `hemiellipsoidAreaX_eq_caseOne`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Power-Series and Beta Integral Lemmas for the Appell $F_1$ Reduction -/

section SeriesHelpers

private lemma multichoose_eq_ascPochhammer_div' (r : ℝ) (n : ℕ) :
    Ring.multichoose r n = (ascPochhammer ℝ n).eval r / (n ! : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hfac_ne, mul_comm]
  exact h

private lemma ascPochhammer_three_half_add_half (m : ℕ) :
    (ascPochhammer ℝ m).eval (3 / 2 : ℝ) + (ascPochhammer ℝ m).eval (1 / 2 : ℝ) =
      2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    have h1 : (ascPochhammer ℝ (m + 1)).eval (3 / 2 : ℝ) =
        ((m : ℝ) + 3 / 2) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ) := by
      rw [ascPochhammer_succ_eval]; ring
    have h2 : (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) =
        ((m : ℝ) + 1 / 2) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
      rw [ascPochhammer_succ_eval]; ring
    rw [h1, h2]
    push_cast
    calc ((m : ℝ) + 3 / 2) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ) +
          ((m : ℝ) + 1 / 2) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)
        = ((m : ℝ) + 3 / 2) * ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) +
            (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) -
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by ring
      _ = ((m : ℝ) + 3 / 2) * (2 * ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) -
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by rw [ih]
      _ = 2 * ((m : ℝ) + 1 + 1) * (((m : ℝ) + 1 / 2) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) := by
          ring

private lemma ascPochhammer_neg_half_succ (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) =
      -(1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
  induction k with
  | zero => simp [ascPochhammer_one]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma hasSum_two_sub_mul_rpow_neg_three_half {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ ↦
      (2 * (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ))) * u ^ m)
      ((2 - u) * (1 - u) ^ (-(3 / 2 : ℝ))) := by
  have h1u : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hs1 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (3 / 2 : ℝ)) hu
  have hs2 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hu
  have hadd := hs1.add hs2
  have hterm : (fun m : ℕ ↦
      Ring.multichoose (3 / 2 : ℝ) m * u ^ m + Ring.multichoose (1 / 2 : ℝ) m * u ^ m) =
      (fun m : ℕ ↦
        (2 * (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ))) *
          u ^ m) := by
    ext m
    rw [multichoose_eq_ascPochhammer_div', multichoose_eq_ascPochhammer_div',
      ← add_mul, ← add_div, ascPochhammer_three_half_add_half]
    ring
  have hrhs : 1 / (1 - u) ^ (3 / 2 : ℝ) + 1 / (1 - u) ^ (1 / 2 : ℝ) =
      (2 - u) * (1 - u) ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, one_div, ← Real.rpow_neg h1u.le, ← Real.rpow_neg h1u.le]
    have hsplit : (1 - u) ^ (-(1 / 2 : ℝ)) = (1 - u) * (1 - u) ^ (-(3 / 2 : ℝ)) := by
      calc (1 - u) ^ (-(1 / 2 : ℝ))
          = (1 - u) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
        _ = (1 - u) ^ (1 : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ)) := Real.rpow_add h1u _ _
        _ = (1 - u) * (1 - u) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    rw [hsplit]
    ring
  rw [hterm, hrhs] at hadd
  exact hadd

private lemma ascPochhammer_half_pos (N : ℕ) :
    0 < (ascPochhammer ℝ N).eval (1 / 2 : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma summable_two_sub_coeff_norm {u : ℝ} (hu : |u| < 1) :
    Summable (fun m : ℕ ↦
      ‖(((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * u ^ m‖) := by
  have habs_u : abs |u| < 1 := by simpa using hu
  refine ((hasSum_two_sub_mul_rpow_neg_three_half habs_u).mul_left (1 / 2 : ℝ)).summable.congr
    fun m ↦ ?_
  have hnonneg : 0 ≤ ((m : ℝ) + 1) *
      (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) := by
    have h2 := (ascPochhammer_half_pos m).le
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, abs_pow]
  ring

private lemma hasSum_one_sub_rpow_half {v : ℝ} (hv : |v| < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * v ^ n)
      ((1 - v) ^ (1 / 2 : ℝ)) := by
  have h1v : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) hv
  have hs_shift : HasSum (fun n : ℕ ↦
      match n with
      | 0 => (0 : ℝ)
      | k + 1 => Ring.multichoose (1 / 2 : ℝ) k * v ^ (k + 1))
      (v * (1 / (1 - v) ^ (1 / 2 : ℝ))) := by
    have hmul : HasSum (fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) k * v ^ (k + 1))
        (v * (1 / (1 - v) ^ (1 / 2 : ℝ))) := by
      convert hs.mul_left v using 1
      ext k
      rw [pow_succ']
      ring
    have h1 : HasSum (fun n : ℕ ↦
        match n with
        | 0 => (0 : ℝ)
        | k + 1 => Ring.multichoose (1 / 2 : ℝ) k * v ^ (k + 1))
        (v * (1 / (1 - v) ^ (1 / 2 : ℝ)) +
          ∑ i ∈ Finset.range 1,
            match i with
            | 0 => (0 : ℝ)
            | k + 1 => Ring.multichoose (1 / 2 : ℝ) k * v ^ (k + 1)) :=
      (hasSum_nat_add_iff 1).mp hmul
    simpa using h1
  have hsub := hs.sub hs_shift
  have hterm : (fun n : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) n * v ^ n -
      match n with
      | 0 => (0 : ℝ)
      | k + 1 => Ring.multichoose (1 / 2 : ℝ) k * v ^ (k + 1)) =
      (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * v ^ n) := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      simp only [multichoose_eq_ascPochhammer_div', ← sub_mul]
      congr 1
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnum : (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) =
          ((1 / 2 : ℝ) + (k : ℝ)) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
        rw [ascPochhammer_succ_eval]; ring
      rw [ascPochhammer_neg_half_succ, hnum, hfac]
      field_simp [hk_ne, show (k : ℝ) + 1 ≠ 0 by positivity]
      ring
  have hrhs : 1 / (1 - v) ^ (1 / 2 : ℝ) - v * (1 / (1 - v) ^ (1 / 2 : ℝ)) =
      (1 - v) ^ (1 / 2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg h1v.le]
    calc (1 - v) ^ (-(1 / 2 : ℝ)) - v * (1 - v) ^ (-(1 / 2 : ℝ))
        = (1 - v) ^ (1 : ℝ) * (1 - v) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (1 - v) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add h1v _ _).symm
      _ = (1 - v) ^ (1 / 2 : ℝ) := by norm_num
  rw [hterm, hrhs] at hsub
  exact hsub

private lemma summable_one_sub_half_coeff_norm {v : ℝ} (hv : |v| < 1) :
    Summable (fun n : ℕ ↦ ‖((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * v ^ n‖) := by
  have habs_v : abs |v| < 1 := by simpa using hv
  have hs :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) habs_v).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, multichoose_eq_ascPochhammer_div']
  have hfac_pos : 0 < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hfac_abs : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_pos hfac_pos
  rw [hfac_abs]
  have hv_nonneg : 0 ≤ |v| ^ n := pow_nonneg (abs_nonneg v) n
  cases n with
  | zero => simp
  | succ k =>
    rw [ascPochhammer_neg_half_succ, abs_mul]
    have h1 : |(-(1 / 2 : ℝ))| = 1 / 2 := by norm_num
    have h2 : |(ascPochhammer ℝ k).eval (1 / 2 : ℝ)| = (ascPochhammer ℝ k).eval (1 / 2 : ℝ) :=
      abs_of_nonneg (ascPochhammer_half_pos k).le
    rw [h1, h2]
    have hstep : (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) =
        ((1 / 2 : ℝ) + (k : ℝ)) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
      rw [ascPochhammer_succ_eval]; ring
    have hpos := (ascPochhammer_half_pos k).le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hstep]
    gcongr
    linarith

private lemma ascPochhammer_three_half_pos (N : ℕ) :
    0 < (ascPochhammer ℝ N).eval (3 / 2 : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma Gamma_three_half_add_nat (N : ℕ) :
    Real.Gamma ((3 / 2 : ℝ) + (N : ℝ)) =
      (ascPochhammer ℝ N).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hne : (3 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, ascPochhammer_succ_eval]
    ring

private lemma integral_one_sub_rpow_neg_half_mul_pow (N : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) * t ^ N =
      2 * (N ! : ℝ) / (ascPochhammer ℝ N).eval (3 / 2 : ℝ) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (a := (N : ℝ) + 1) (b := (1 / 2 : ℝ))
    (by positivity) (by norm_num)
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (((N : ℝ) + 1) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) * t ^ N := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, mul_comm]
  rw [hcongr] at hbeta
  rw [hbeta, Real.Gamma_nat_eq_factorial N]
  have hadd : (N : ℝ) + 1 + 1 / 2 = (3 / 2 : ℝ) + (N : ℝ) := by ring
  rw [hadd, Gamma_three_half_add_nat N]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [hG32]
  have hG12_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpoch_ne : (ascPochhammer ℝ N).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_three_half_pos N).ne'
  field_simp [hG12_ne, hpoch_ne]

private lemma integrableOn_one_sub_rpow_neg_half_mul_pow (N : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * t ^ N) (Set.Ioo (0 : ℝ) 1) := by
  refine MeasureTheory.Integrable.of_integral_ne_zero ?_
  rw [integral_one_sub_rpow_neg_half_mul_pow N]
  have hfac_pos : 0 < (N ! : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  exact (div_pos (mul_pos two_pos hfac_pos) (ascPochhammer_three_half_pos N)).ne'

private lemma ascPochhammer_two_eq_factorial (N : ℕ) :
    (ascPochhammer ℝ N).eval 2 = ((N + 1)! : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hfac : ((n + 1 + 1)! : ℝ) = ((n : ℝ) + 2) * ((n + 1)! : ℝ) := by
      rw [show n + 1 + 1 = (n + 1).succ by rfl, Nat.factorial_succ]
      push_cast
      ring
    rw [ascPochhammer_succ_eval, ih, hfac]
    ring

private lemma coeff_match_zero (m : ℕ) :
    (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
      ((ascPochhammer ℝ 0).eval (-(1 / 2 : ℝ)) / (0 ! : ℝ)) *
      (2 * ((m + 0)! : ℝ) / (ascPochhammer ℝ (m + 0)).eval (3 / 2 : ℝ)) =
    2 * Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m 0 := by
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, add_zero,
    appellF1Coeff_eq_div, ascPochhammer_two_eq_factorial]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfac_m1 : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ m]; push_cast; ring
  have hpoch_ne : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_three_half_pos m).ne'
  rw [hfac_m1]
  field_simp [hm_ne, hpoch_ne]

private lemma coeff_match_succ (m k : ℕ) :
    (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
      ((ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) / ((k + 1)! : ℝ)) *
      (2 * ((m + (k + 1))! : ℝ) / (ascPochhammer ℝ (m + (k + 1))).eval (3 / 2 : ℝ)) =
    2 * (Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m (k + 1) -
         Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m k) := by
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmk_ne : ((m + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + k).factorial_ne_zero
  have hpoch_mk_ne : (ascPochhammer ℝ (m + k)).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_three_half_pos (m + k)).ne'
  have hpoch32_step : (ascPochhammer ℝ (m + (k + 1))).eval (3 / 2 : ℝ) =
      ((m : ℝ) + (k : ℝ) + 3 / 2) * (ascPochhammer ℝ (m + k)).eval (3 / 2 : ℝ) := by
    rw [show m + (k + 1) = (m + k) + 1 by ring, ascPochhammer_succ_eval]
    push_cast
    ring
  have hpoch12_step : (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) =
      ((k : ℝ) + 1 / 2) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
    rw [ascPochhammer_succ_eval]
    ring
  have hfac_k1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ k]; push_cast; ring
  have hfac_mk0 : ((m + k + 1)! : ℝ) = ((m : ℝ) + (k : ℝ) + 1) * ((m + k)! : ℝ) := by
    rw [show m + k + 1 = (m + k).succ by rfl, Nat.factorial_succ]
    push_cast
    ring
  have hfac_mk1 : ((m + (k + 1))! : ℝ) = ((m : ℝ) + (k : ℝ) + 1) * ((m + k)! : ℝ) := by
    rw [show m + (k + 1) = (m + k).succ by rfl, Nat.factorial_succ]
    push_cast
    ring
  have hfac_mk2 : ((m + (k + 1) + 1)! : ℝ) =
      ((m : ℝ) + (k : ℝ) + 2) * (((m : ℝ) + (k : ℝ) + 1) * ((m + k)! : ℝ)) := by
    rw [Nat.factorial_succ (m + (k + 1)), show m + (k + 1) = (m + k).succ by rfl,
      Nat.factorial_succ]
    push_cast
    ring
  simp only [appellF1Coeff_eq_div, ascPochhammer_two_eq_factorial, ascPochhammer_neg_half_succ]
  rw [hpoch32_step, hpoch12_step, hfac_k1, hfac_mk0, hfac_mk1, hfac_mk2]
  field_simp [hm_ne, hk_ne, hmk_ne, hpoch_mk_ne,
    show (k : ℝ) + 1 ≠ 0 by positivity,
    show (m : ℝ) + (k : ℝ) + 1 ≠ 0 by positivity,
    show (m : ℝ) + (k : ℝ) + 3 / 2 ≠ 0 by positivity]
  ring

end SeriesHelpers

/-! ### 2. Unified Appell $F_1$ Formula and Theorems 4, 5, and 6 (Case I) -/

section MainClosedForms

/-- **Unified Appell $F_1$ evaluation of hemiellipsoid curved surface area**:
for any positive semi-axes $u_0, v_0, w_0 > 0$ with $|1 - v_0^2 / u_0^2| < 1$ and
$|1 - w_0^2 / u_0^2| < 1$,
$$\mathrm{graphSurfaceArea}(\text{openEllipseDisk } u_0\,v_0, w)
  = \frac{2\pi v_0^2 w_0^2}{u_0^2}
    F_1\!\left(2; \frac{1}{2}, \frac{1}{2}; \frac{3}{2};
      1 - \frac{v_0^2}{u_0^2},\, 1 - \frac{w_0^2}{u_0^2}\right).$$ -/
theorem hemiellipsoidGraphArea_eq_appellF1 {u₀ v₀ w₀ : ℝ}
    (hu : 0 < u₀) (hv : 0 < v₀) (hw : 0 < w₀)
    (hx : |1 - v₀ ^ 2 / u₀ ^ 2| < 1) (hy : |1 - w₀ ^ 2 / u₀ ^ 2| < 1) :
    graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) =
    (2 * Real.pi * v₀ ^ 2 * w₀ ^ 2 / u₀ ^ 2) *
      Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
        (1 - v₀ ^ 2 / u₀ ^ 2) (1 - w₀ ^ 2 / u₀ ^ 2) := by
  rw [hemiellipsoidGraphArea_eq_single_integral hu hv hw]
  set x : ℝ := 1 - v₀ ^ 2 / u₀ ^ 2
  set y : ℝ := 1 - w₀ ^ 2 / u₀ ^ 2
  have h1y : 1 - y = w₀ ^ 2 / u₀ ^ 2 := by dsimp [y]; ring
  have h1y_pos : 0 < 1 - y := by rw [h1y]; positivity
  let g : ℝ → ℝ := fun t ↦ (1 - t) / (1 - y * t)
  have hden_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - y * t := fun t ht ↦ by
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    nlinarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (-(1 - y) / (1 - y * t) ^ 2) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
      convert (hasDerivAt_id' t).const_sub (1 : ℝ) using 1
    have hd2 : HasDerivAt (fun r : ℝ ↦ 1 - y * r) (-y) t := by
      convert ((hasDerivAt_id' t).const_mul y).const_sub (1 : ℝ) using 1
      ring
    have hd := hd1.div hd2 (hden_pos t ht).ne'
    convert hd.hasDerivWithinAt using 1
    ring
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hd1 := (hden_pos t₁ ht₁).ne'
    have hd2 := (hden_pos t₂ ht₂).ne'
    dsimp [g] at hEq
    rw [div_eq_div_iff hd1 hd2] at hEq
    have hdiff : (1 - y) * (t₁ - t₂) = 0 := by linear_combination -hEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1y_pos.ne')
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hd := hden_pos t ht
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      refine ⟨div_pos (sub_pos.mpr ht1) hd, (div_lt_one hd).mpr ?_⟩
      nlinarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
    · rintro ⟨hs0, hs1⟩
      have hd_s : 0 < 1 - y * s := by nlinarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
      refine ⟨(1 - s) / (1 - y * s), ⟨div_pos (sub_pos.mpr hs1) hd_s, (div_lt_one hd_s).mpr ?_⟩, ?_⟩
      · nlinarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
      · have hnum_inner : 1 - (1 - s) / (1 - y * s) = ((1 - y) * s) / (1 - y * s) := by
          rw [one_sub_div hd_s.ne']; congr 1; ring
        have hden_inner : 1 - y * ((1 - s) / (1 - y * s)) = (1 - y) / (1 - y * s) := by
          rw [mul_div_assoc', one_sub_div hd_s.ne']; congr 1; ring
        rw [hnum_inner, hden_inner, div_div_div_cancel_right₀ hd_s.ne',
          mul_div_cancel_left₀ _ h1y_pos.ne']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) *
      (u₀ ^ 2 * (1 - s) + v₀ ^ 2 * (1 - s) + 2 * w₀ ^ 2 * s) /
      ((u₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ) *
       (v₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ)))
  rw [hg_img] at hchg
  have hbeta_int : (Real.pi * u₀ ^ 2 * v₀ ^ 2 * w₀ ^ 2 / 2) *
      ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (-(1 / 2 : ℝ)) *
          (u₀ ^ 2 * (1 - s) + v₀ ^ 2 * (1 - s) + 2 * w₀ ^ 2 * s) /
          ((u₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ) *
           (v₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ)) =
      (Real.pi * v₀ ^ 2) * ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) *
          ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2) := by
    rw [hchg, (MeasureTheory.integral_const_mul (Real.pi * v₀ ^ 2) _).symm,
      (MeasureTheory.integral_const_mul (Real.pi * u₀ ^ 2 * v₀ ^ 2 * w₀ ^ 2 / 2) _).symm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have hd := hden_pos t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h1xt : 0 < 1 - x * t := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    have habs : |-(1 - y) / (1 - y * t) ^ 2| = (1 - y) / (1 - y * t) ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos h1y_pos, abs_of_pos (sq_pos_of_pos hd)]
    have h1g : 1 - g t = (1 - y) * t / (1 - y * t) := by
      dsimp [g]
      rw [one_sub_div hd.ne']
      congr 1; ring
    have hg_rpow : (g t) ^ (-(1 / 2 : ℝ)) =
        (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) := by
      dsimp [g]
      rw [Real.div_rpow h1t.le hd.le, div_eq_mul_inv,
        ← Real.rpow_neg hd.le, neg_neg]
    have hA_eq : u₀ ^ 2 * (1 - g t) + w₀ ^ 2 * g t =
        u₀ ^ 2 * (1 - y) / (1 - y * t) := by
      rw [h1g]; dsimp [g, y]
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      congr 1; field_simp [hu.ne']; ring
    have hB_eq : v₀ ^ 2 * (1 - g t) + w₀ ^ 2 * g t =
        u₀ ^ 2 * (1 - y) * (1 - x * t) / (1 - y * t) := by
      rw [h1g]; dsimp [g, x, y]
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      congr 1; field_simp [hu.ne']; ring
    have hAB_sum : u₀ ^ 2 * (1 - g t) + v₀ ^ 2 * (1 - g t) + 2 * w₀ ^ 2 * g t =
        u₀ ^ 2 * (1 - y) * (2 - x * t) / (1 - y * t) := by
      rw [h1g]; dsimp [g, x, y]
      rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div]
      congr 1; field_simp [hu.ne']; ring
    have hA_rpow : (u₀ ^ 2 * (1 - g t) + w₀ ^ 2 * g t) ^ (3 / 2 : ℝ) =
        u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - y * t) ^ (-(3 / 2 : ℝ)) := by
      have hu3 : (u₀ ^ 2) ^ (3 / 2 : ℝ) = u₀ ^ 3 := by
        rw [← Real.rpow_natCast u₀ 2, ← Real.rpow_mul hu.le,
          show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hA_eq, Real.div_rpow (by positivity) hd.le,
        Real.mul_rpow (sq_nonneg u₀) h1y_pos.le, hu3,
        div_eq_mul_inv, ← Real.rpow_neg hd.le]
    have hB_rpow : (v₀ ^ 2 * (1 - g t) + w₀ ^ 2 * g t) ^ (3 / 2 : ℝ) =
        u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - x * t) ^ (3 / 2 : ℝ) *
          (1 - y * t) ^ (-(3 / 2 : ℝ)) := by
      have hu3 : (u₀ ^ 2) ^ (3 / 2 : ℝ) = u₀ ^ 3 := by
        rw [← Real.rpow_natCast u₀ 2, ← Real.rpow_mul hu.le,
          show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hB_eq, Real.div_rpow (by positivity) hd.le,
        Real.mul_rpow (by positivity) h1xt.le,
        Real.mul_rpow (sq_nonneg u₀) h1y_pos.le, hu3,
        div_eq_mul_inv, ← Real.rpow_neg hd.le]
    have h1y_pow : (1 - y) ^ (3 / 2 : ℝ) * (1 - y) ^ (3 / 2 : ℝ) = (1 - y) ^ 3 := by
      rw [← Real.rpow_add h1y_pos,
        show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hd_pow : (1 - y * t) ^ (-(3 / 2 : ℝ)) * (1 - y * t) ^ (-(3 / 2 : ℝ)) =
        ((1 - y * t) ^ 3)⁻¹ := by
      rw [← Real.rpow_add hd, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hd.le, Real.rpow_natCast]
    have hxt_pow : ((1 - x * t) ^ (3 / 2 : ℝ))⁻¹ = (1 - x * t) ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_neg h1xt.le (3 / 2 : ℝ)).symm
    simp only [smul_eq_mul, habs]
    rw [hAB_sum, hA_rpow, hB_rpow, hg_rpow]
    have hden_cancel :
        (u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - y * t) ^ (-(3 / 2 : ℝ))) *
          (u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - x * t) ^ (3 / 2 : ℝ) *
            (1 - y * t) ^ (-(3 / 2 : ℝ))) =
        u₀ ^ 6 * (1 - y) ^ 3 * ((1 - y * t) ^ 3)⁻¹ * (1 - x * t) ^ (3 / 2 : ℝ) := by
      calc (u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - y * t) ^ (-(3 / 2 : ℝ))) *
            (u₀ ^ 3 * (1 - y) ^ (3 / 2 : ℝ) * (1 - x * t) ^ (3 / 2 : ℝ) *
              (1 - y * t) ^ (-(3 / 2 : ℝ)))
          = u₀ ^ 6 * ((1 - y) ^ (3 / 2 : ℝ) * (1 - y) ^ (3 / 2 : ℝ)) *
              ((1 - y * t) ^ (-(3 / 2 : ℝ)) * (1 - y * t) ^ (-(3 / 2 : ℝ))) *
              (1 - x * t) ^ (3 / 2 : ℝ) := by ring
        _ = u₀ ^ 6 * (1 - y) ^ 3 * ((1 - y * t) ^ 3)⁻¹ * (1 - x * t) ^ (3 / 2 : ℝ) := by
            rw [h1y_pow, hd_pow]
    rw [hden_cancel, h1y, ← hxt_pow]
    have hd3_ne : (1 - y * t) ^ 3 ≠ 0 := pow_ne_zero 3 hd.ne'
    have hxt32_ne : (1 - x * t) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1xt _).ne'
    field_simp [hu.ne', hw.ne', hd.ne', hd3_ne, hxt32_ne]
  rw [hbeta_int]
  let K : ℕ × ℕ → ℝ := fun mn ↦
    (((mn.1 : ℝ) + 1) * (ascPochhammer ℝ mn.1).eval (1 / 2 : ℝ) / (mn.1 ! : ℝ)) *
    ((ascPochhammer ℝ mn.2).eval (-(1 / 2 : ℝ)) / (mn.2 ! : ℝ)) *
    x ^ mn.1 * y ^ mn.2
  let f : ℕ × ℕ → ℝ → ℝ := fun mn t ↦
    K mn * ((1 - t) ^ (-(1 / 2 : ℝ)) * t ^ (mn.1 + mn.2))
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun mn : ℕ × ℕ ↦ f mn t)
        ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) *
          ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2)) := by
    intro t ht
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have hxt_abs : |x * t| < 1 := by
      rw [abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg x]
    have hyt_abs : |y * t| < 1 := by
      rw [abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg y]
    have hs_half : HasSum (fun m : ℕ ↦
        (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) * (x * t) ^ m)
        ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2) := by
      have h1 := (hasSum_two_sub_mul_rpow_neg_three_half hxt_abs).mul_left (1 / 2 : ℝ)
      have hfn : (fun m : ℕ ↦ (1 / 2 : ℝ) *
          ((2 * (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ))) *
            (x * t) ^ m)) =
          (fun m : ℕ ↦
            (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
              (x * t) ^ m) := funext fun m ↦ by ring
      rw [hfn, show (1 / 2 : ℝ) * ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ))) =
        (2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2 by ring] at h1
      exact h1
    have hmul := hs_half.mul (hasSum_one_sub_rpow_half hyt_abs)
      (summable_mul_of_summable_norm (summable_two_sub_coeff_norm hxt_abs)
        (summable_one_sub_half_coeff_norm hyt_abs))
    have hmul' := hmul.mul_left ((1 - t) ^ (-(1 / 2 : ℝ)))
    have hfn' : (fun mn : ℕ × ℕ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) *
        ((((mn.1 : ℝ) + 1) * (ascPochhammer ℝ mn.1).eval (1 / 2 : ℝ) /
            (mn.1 ! : ℝ)) * (x * t) ^ mn.1 *
          (((ascPochhammer ℝ mn.2).eval (-(1 / 2 : ℝ)) / (mn.2 ! : ℝ)) * (y * t) ^ mn.2))) =
        (fun mn : ℕ × ℕ ↦ f mn t) := by
      ext ⟨m, n⟩
      dsimp [f, K]
      rw [mul_pow, mul_pow, pow_add]
      ring
    rw [hfn', show (1 - t) ^ (-(1 / 2 : ℝ)) *
        (((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2) * (1 - y * t) ^ (1 / 2 : ℝ)) =
        (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) *
          ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2) by ring] at hmul'
    exact hmul'
  let g : ℕ × ℕ → ℝ := fun mn ↦
    Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) mn.1 mn.2 *
      x ^ mn.1 * y ^ mn.2
  let term : ℕ × ℕ → ℝ := fun mn ↦
    K mn * (2 * ((mn.1 + mn.2)! : ℝ) / (ascPochhammer ℝ (mn.1 + mn.2)).eval (3 / 2 : ℝ))
  have hterm_zero : ∀ m : ℕ, term (m, 0) = 2 * g (m, 0) := by
    intro m
    dsimp [term, K, g]
    calc (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
          ((ascPochhammer ℝ 0).eval (-(1 / 2 : ℝ)) / (0 ! : ℝ)) * x ^ m * y ^ 0 *
          (2 * ((m + 0)! : ℝ) / (ascPochhammer ℝ (m + 0)).eval (3 / 2 : ℝ))
        = ((((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
            ((ascPochhammer ℝ 0).eval (-(1 / 2 : ℝ)) / (0 ! : ℝ)) *
            (2 * ((m + 0)! : ℝ) / (ascPochhammer ℝ (m + 0)).eval (3 / 2 : ℝ))) *
          x ^ m * y ^ 0 := by ring
      _ = (2 * Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m 0) *
          x ^ m * y ^ 0 := by rw [coeff_match_zero m]
      _ = 2 * (Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m 0 *
          x ^ m * y ^ 0) := by ring
  have hterm_succ : ∀ m k : ℕ, term (m, k + 1) = 2 * g (m, k + 1) - 2 * y * g (m, k) := by
    intro m k
    dsimp [term, K, g]
    calc (((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
          ((ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) / ((k + 1)! : ℝ)) *
          x ^ m * y ^ (k + 1) *
          (2 * ((m + (k + 1))! : ℝ) / (ascPochhammer ℝ (m + (k + 1))).eval (3 / 2 : ℝ))
        = ((((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
            ((ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) / ((k + 1)! : ℝ)) *
            (2 * ((m + (k + 1))! : ℝ) / (ascPochhammer ℝ (m + (k + 1))).eval (3 / 2 : ℝ))) *
          x ^ m * y ^ (k + 1) := by ring
      _ = 2 * (Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m (k + 1) -
            Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m k) *
          x ^ m * y ^ (k + 1) := by rw [coeff_match_succ m k]
      _ = 2 * (Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m (k + 1) *
            x ^ m * y ^ (k + 1)) -
          2 * y * (Hypergeometric.appellF1Coeff 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) m k *
            x ^ m * y ^ k) := by rw [pow_succ]; ring
  have hbeta_le_two : ∀ N : ℕ,
      0 ≤ 2 * (N ! : ℝ) / (ascPochhammer ℝ N).eval (3 / 2 : ℝ) ∧
        2 * (N ! : ℝ) / (ascPochhammer ℝ N).eval (3 / 2 : ℝ) ≤ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ih0, ih2⟩
      have hpoch_pos : ∀ r : ℕ, 0 < (ascPochhammer ℝ r).eval (3 / 2 : ℝ) := by
        intro r
        induction r with
        | zero => simp
        | succ n ih' =>
          rw [ascPochhammer_succ_eval]
          exact mul_pos ih' (by positivity)
      have hstep : 2 * ((k + 1)! : ℝ) / (ascPochhammer ℝ (k + 1)).eval (3 / 2 : ℝ) =
          (2 * (k ! : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ)) *
            (((k : ℝ) + 1) / ((k : ℝ) + 3 / 2)) := by
        rw [Nat.factorial_succ, ascPochhammer_succ_eval]
        push_cast
        have h32 : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
        field_simp [(hpoch_pos k).ne', h32]
        ring
      have hfrac0 : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 3 / 2) := by positivity
      have hfrac1 : ((k : ℝ) + 1) / ((k : ℝ) + 3 / 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      rw [hstep]
      exact ⟨mul_nonneg ih0 hfrac0, by nlinarith⟩
  let dom : ℕ × ℕ → ℝ := fun mn ↦
    2 * ‖(((mn.1 : ℝ) + 1) * (ascPochhammer ℝ mn.1).eval (1 / 2 : ℝ) / (mn.1 ! : ℝ)) *
          x ^ mn.1‖ *
        ‖((ascPochhammer ℝ mn.2).eval (-(1 / 2 : ℝ)) / (mn.2 ! : ℝ)) * y ^ mn.2‖
  have hdom_sum : Summable dom := by
    have hs1 := summable_two_sub_coeff_norm hx
    have hs2 := summable_one_sub_half_coeff_norm hy
    have hs1_norm : Summable (fun m : ℕ ↦
        ‖‖(((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
          x ^ m‖‖) :=
      hs1.congr fun m ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hs2_norm : Summable (fun n : ℕ ↦
        ‖‖((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * y ^ n‖‖) :=
      hs2.congr fun n ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    obtain ⟨S, hS⟩ := summable_mul_of_summable_norm hs1_norm hs2_norm
    have hS2 := hS.mul_left 2
    have hfn_dom : (fun mn : ℕ × ℕ ↦ 2 *
        (‖(((mn.1 : ℝ) + 1) * (ascPochhammer ℝ mn.1).eval (1 / 2 : ℝ) /
              (mn.1 ! : ℝ)) * x ^ mn.1‖ *
          ‖((ascPochhammer ℝ mn.2).eval (-(1 / 2 : ℝ)) / (mn.2 ! : ℝ)) * y ^ mn.2‖)) = dom := by
      ext ⟨m, n⟩; dsimp [dom]; ring
    rw [hfn_dom] at hS2
    exact ⟨2 * S, hS2⟩
  have hterm_norm_sum : Summable (fun mn : ℕ × ℕ ↦ ‖term mn‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_) hdom_sum
    rcases hbeta_le_two (m + n) with ⟨hb0, hb2⟩
    dsimp [term, K, dom]
    rw [abs_mul, abs_of_nonneg hb0]
    have hK_eq : |(((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
          ((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * x ^ m * y ^ n| =
        ‖(((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ)) *
            x ^ m‖ *
          ‖((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * y ^ n‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
      congr 1
      ring
    rw [hK_eq]
    have hnn : 0 ≤ |(((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) /
          (m ! : ℝ)) * x ^ m| *
        |((ascPochhammer ℝ n).eval (-(1 / 2 : ℝ)) / (n ! : ℝ)) * y ^ n| := by positivity
    simp only [Real.norm_eq_abs]
    nlinarith
  have hterm_sum : Summable term := hterm_norm_sum.of_norm
  have hint_norm_eq : ∀ mn : ℕ × ℕ,
      ∫ t in Set.Ioo (0 : ℝ) 1, ‖f mn t‖ = ‖term mn‖ := by
    intro ⟨m, n⟩
    rcases hbeta_le_two (m + n) with ⟨hb0, _⟩
    have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, ‖f (m, n) t‖ =
        ∫ t in Set.Ioo (0 : ℝ) 1, |K (m, n)| * ((1 - t) ^ (-(1 / 2 : ℝ)) * t ^ (m + n)) := by
      refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hpos : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) * t ^ (m + n) := by positivity
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul (K (m, n)), abs_of_nonneg hpos]
    rw [hcongr]
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul, integral_one_sub_rpow_neg_half_mul_pow (m + n),
      Real.norm_eq_abs, abs_mul (K (m, n)), abs_of_nonneg hb0]
  have hf_sum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun mn ↦ (integrableOn_one_sub_rpow_neg_half_mul_pow (mn.1 + mn.2)).const_mul (K mn))
    (hterm_norm_sum.congr fun mn ↦ (hint_norm_eq mn).symm)
  have hae_eq : (fun t : ℝ ↦ ∑' mn : ℕ × ℕ, f mn t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) *
        ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2)) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with t ht
    exact (hpoint t ht).tsum_eq
  have hint_eq_tsum : ∫ t in Set.Ioo (0 : ℝ) 1,
      (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - y * t) ^ (1 / 2 : ℝ) *
        ((2 - x * t) * (1 - x * t) ^ (-(3 / 2 : ℝ)) / 2) =
      ∑' mn : ℕ × ℕ, term mn := by
    rw [← MeasureTheory.integral_congr_ae hae_eq, ← hf_sum_int.tsum_eq]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp only [f, term]
    rw [MeasureTheory.integral_const_mul, integral_one_sub_rpow_neg_half_mul_pow (m + n)]
  have hsum_g : Summable g :=
    (Hypergeometric.hasSum_appellF1 (2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
      (by simpa [Real.norm_eq_abs] using hx) (by simpa [Real.norm_eq_abs] using hy)).summable
  have htsum_term : ∑' mn : ℕ × ℕ, term mn =
      2 * (1 - y) * Hypergeometric.appellF1 2 (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) x y := by
    rw [hterm_sum.tsum_prod]
    have hrow : ∀ m : ℕ, ∑' n : ℕ, term (m, n) = 2 * (1 - y) * ∑' n : ℕ, g (m, n) := by
      intro m
      have htm : Summable (fun n : ℕ ↦ term (m, n)) :=
        hterm_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
      have hgm : Summable (fun n : ℕ ↦ g (m, n)) :=
        hsum_g.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
      have hgm_succ : Summable (fun k : ℕ ↦ g (m, k + 1)) :=
        hgm.comp_injective Nat.succ_injective
      have h2gm_succ : Summable (fun k : ℕ ↦ 2 * g (m, k + 1)) :=
        let ⟨a, ha⟩ := hgm_succ; ⟨2 * a, ha.mul_left 2⟩
      have h2ygm : Summable (fun k : ℕ ↦ 2 * y * g (m, k)) :=
        let ⟨a, ha⟩ := hgm; ⟨2 * y * a, ha.mul_left (2 * y)⟩
      have h2gm : Summable (fun n : ℕ ↦ 2 * g (m, n)) :=
        let ⟨a, ha⟩ := hgm; ⟨2 * a, ha.mul_left 2⟩
      rw [htm.tsum_eq_zero_add, hterm_zero m]
      have htail : ∑' k : ℕ, term (m, k + 1) =
          (∑' k : ℕ, 2 * g (m, k + 1)) - ∑' k : ℕ, 2 * y * g (m, k) := by
        rw [← h2gm_succ.tsum_sub h2ygm]
        exact tsum_congr fun k ↦ hterm_succ m k
      rw [htail]
      have hfull : 2 * g (m, 0) + ∑' k : ℕ, 2 * g (m, k + 1) = ∑' n : ℕ, 2 * g (m, n) :=
        h2gm.tsum_eq_zero_add.symm
      calc 2 * g (m, 0) + ((∑' k : ℕ, 2 * g (m, k + 1)) - ∑' k : ℕ, 2 * y * g (m, k))
          = (2 * g (m, 0) + ∑' k : ℕ, 2 * g (m, k + 1)) - ∑' k : ℕ, 2 * y * g (m, k) := by ring
        _ = (∑' n : ℕ, 2 * g (m, n)) - ∑' k : ℕ, 2 * y * g (m, k) := by rw [hfull]
        _ = 2 * ∑' n : ℕ, g (m, n) - 2 * y * ∑' n : ℕ, g (m, n) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ = 2 * (1 - y) * ∑' n : ℕ, g (m, n) := by ring
    simp_rw [hrow]
    rw [tsum_mul_left, ← hsum_g.tsum_prod, ← Hypergeometric.appellF1_eq_tsum_prod]
  rw [hint_eq_tsum, htsum_term, h1y]
  field_simp [hu.ne']

/-- **Theorem 4** ( of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0`, the exact
curved surface area of the hemiellipsoid `z = c √(1 - x²/a² - y²/b²)` above `z = 0` is given by
`ellipsoidAreaFormS1 a b c`. -/
theorem hemiellipsoidAreaZ_eq {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    hemiellipsoidAreaZ a b c = ellipsoidAreaFormS1 a b c := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc hb
  have ha_pos : 0 < a := lt_of_lt_of_le hb_pos ha
  have hx : |1 - b ^ 2 / a ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 0 < b ^ 2 / a ^ 2 := by positivity
    have h2 : b ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos ha_pos)]
      nlinarith
    constructor <;> linarith
  have hy : |1 - c ^ 2 / a ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 0 < c ^ 2 / a ^ 2 := by positivity
    have h2 : c ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos ha_pos)]
      have hca : c ≤ a := le_trans hb ha
      nlinarith
    constructor <;> linarith
  exact hemiellipsoidGraphArea_eq_appellF1 ha_pos hb_pos hc hx hy

/-- **Theorem 5** (`arXiv:2210.02858v1`, Section 3): for `a ≥ b ≥ c > 0`, the exact curved surface
area of the hemiellipsoid `y = b √(1 - x²/a² - z²/c²)` above `y = 0` equals
`ellipsoidAreaFormS1 a b c`. -/
theorem hemiellipsoidAreaY_eq {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    hemiellipsoidAreaY a b c = ellipsoidAreaFormS1 a b c := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc hb
  have ha_pos : 0 < a := lt_of_lt_of_le hb_pos ha
  have hx : |1 - c ^ 2 / a ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 0 < c ^ 2 / a ^ 2 := by positivity
    have h2 : c ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos ha_pos)]
      have hca : c ≤ a := le_trans hb ha
      nlinarith
    constructor <;> linarith
  have hy : |1 - b ^ 2 / a ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 0 < b ^ 2 / a ^ 2 := by positivity
    have h2 : b ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos ha_pos)]
      nlinarith
    constructor <;> linarith
  calc hemiellipsoidAreaY a b c
      = (2 * Real.pi * c ^ 2 * b ^ 2 / a ^ 2) *
          Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
            (1 - c ^ 2 / a ^ 2) (1 - b ^ 2 / a ^ 2) :=
        hemiellipsoidGraphArea_eq_appellF1 ha_pos hc hb_pos hx hy
    _ = ellipsoidAreaFormS1 a b c := by
        rw [ellipsoidAreaFormS1_def, Hypergeometric.appellF1_symm]
        ring

/-- **Remark following Theorem 5** (`arXiv:2210.02858v1`, Section 3): for `a ≥ b ≥ c > 0`, the
curved surface areas of the hemiellipsoids above `z = 0` and `y = 0` are identical. -/
theorem hemiellipsoidAreaZ_eq_hemiellipsoidAreaY {a b c : ℝ}
    (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    hemiellipsoidAreaZ a b c = hemiellipsoidAreaY a b c :=
  (hemiellipsoidAreaZ_eq ha hb hc).trans (hemiellipsoidAreaY_eq ha hb hc).symm

/-- **Theorem 6, Case I** ( of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0` with
`a² / b² < 2`, the exact curved surface area of the hemiellipsoid `x = a √(1 - y²/b² - z²/c²)`
above `x = 0` is given by `ellipsoidAreaFormS2 a b c`. -/
theorem hemiellipsoidAreaX_eq_caseOne {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hcase : a ^ 2 / b ^ 2 < 2) :
    hemiellipsoidAreaX a b c = ellipsoidAreaFormS2 a b c := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc hb
  have ha_pos : 0 < a := lt_of_lt_of_le hb_pos ha
  have hx : |1 - c ^ 2 / b ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 0 < c ^ 2 / b ^ 2 := by positivity
    have h2 : c ^ 2 / b ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hb_pos)]
      nlinarith
    constructor <;> linarith
  have hy : |1 - a ^ 2 / b ^ 2| < 1 := by
    rw [abs_lt]
    have h1 : 1 ≤ a ^ 2 / b ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hb_pos)]
      nlinarith
    constructor <;> linarith
  calc hemiellipsoidAreaX a b c
      = (2 * Real.pi * c ^ 2 * a ^ 2 / b ^ 2) *
          Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
            (1 - c ^ 2 / b ^ 2) (1 - a ^ 2 / b ^ 2) :=
        hemiellipsoidGraphArea_eq_appellF1 hb_pos hc ha_pos hx hy
    _ = ellipsoidAreaFormS2 a b c := by
        rw [ellipsoidAreaFormS2_def, Hypergeometric.appellF1_symm]
        ring

end MainClosedForms

end Papers.arxiv_2210_02858
