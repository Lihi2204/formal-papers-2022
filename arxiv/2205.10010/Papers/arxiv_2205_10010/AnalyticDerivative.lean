module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 Taekyun Kim, Dae San Kim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.Defs
public import Papers.arxiv_2205_10010.DegPolyQ
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real-Analytic Higher Derivatives on $(-\infty, 1)$ (Equations `(20)`--`(27)`)

Analytic differentiation formulas on $(-\infty, 1)$ for $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$
in terms of the polynomials $q_n(\lambda)$ from Section 2 of Taekyun Kim and Dae San Kim,
*Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.hasDerivAt_neg_degenerateLog_div_pow`,
  `Papers.arxiv_2205_10010.hasDerivAt_neg_degenerateLog_div_pow_of_pos`: analytic first
  derivative of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ on $(-\infty, 1)$ (Equation `(20)`).
- `Papers.arxiv_2205_10010.iteratedDeriv_neg_degenerateLog_div_pow`: real-analytic $k$-th
  derivative of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ on $(-\infty, 1)$ in polynomial
  $q_n(\lambda)$ form (Equations `(26)`--`(27)`).
- `Papers.arxiv_2205_10010.iteratedDeriv_neg_degenerateLog_div_pow_eq_prod`: direct product
  form of the real-analytic $k$-th derivative on $(-\infty, 1)$ (Equation `(26)`).

## Source correspondence

- `main.tex`, Section 2 (Equations `(20)`--`(27)`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset
open scoped Topology

section RealAnalyticDerivative

private lemma hasDerivAt_neg_degenerateLog_one_sub (lam : ℝ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x)) ((1 - z) ^ (lam - 1)) z := by
  have hpos : 0 < 1 - z := sub_pos.mpr hz
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z :=
    (hasDerivAt_id z).const_sub (1 : ℝ)
  by_cases hlam : lam = 0
  · subst hlam
    have heq : (fun x : ℝ ↦ -degenerateLogOneAdd 0 (-x)) = fun x : ℝ ↦ -Real.log (1 - x) := by
      ext x; simp [degenerateLogOneAdd_zero_left, sub_eq_add_neg]
    rw [heq]
    have hlog := (HasDerivAt.log hsub hpos.ne').neg
    convert hlog using 1
    rw [zero_sub, Real.rpow_neg_one]; ring
  · have heq : (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x)) =
        fun x : ℝ ↦ -(((1 - x) ^ lam - 1) / lam) := by
      ext x; simp [degenerateLogOneAdd_def, degenerateLog_of_ne_zero hlam, sub_eq_add_neg]
    rw [heq]
    have hrpow :
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ lam) (lam * (1 - z) ^ (lam - 1) * (-1)) z := by
      convert HasDerivAt.rpow_const hsub (Or.inl hpos.ne') using 1; ring
    have hquot : HasDerivAt (fun x : ℝ ↦ -(((1 - x) ^ lam - 1) / lam))
        (-(lam * (1 - z) ^ (lam - 1) * (-1) / lam)) z :=
      ((hrpow.sub_const 1).div_const lam).neg
    have hsimp : -(lam * (1 - z) ^ (lam - 1) * (-1) / lam) = (1 - z) ^ (lam - 1) := by
      field_simp [hlam]
    rwa [hsimp] at hquot

/-- Analytic first derivative of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ on $(-\infty, 1)$
(Equation `(20)` of `arXiv:2205.10010`): for $\lambda \in \mathbb{R}$, $r \in \mathbb{N}$, and
$z < 1$,
$$\frac{\mathrm{d}}{\mathrm{d}z}\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^r}\right) =
(1 - z)^{-(r + 1)} + (r - \lambda)\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^{r + 1}}\right).$$ -/
theorem hasDerivAt_neg_degenerateLog_div_pow (lam : ℝ) (r : ℕ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x) / (1 - x) ^ r)
      ((1 - z) ^ (-((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ) - lam) * (-degenerateLogOneAdd lam (-z) / (1 - z) ^ (r + 1))) z := by
  have hpos : 0 < 1 - z := sub_pos.mpr hz
  have hne : 1 - z ≠ 0 := hpos.ne'
  have hlog := hasDerivAt_neg_degenerateLog_one_sub lam hz
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z :=
    (hasDerivAt_id z).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ r) ((r : ℝ) * (1 - z) ^ (r - 1) * (-1)) z :=
    HasDerivAt.pow hsub r
  have hdiv := hlog.div hpow (pow_ne_zero r hne)
  refine hdiv.congr_deriv ?_
  have hrpow1 : (1 - z) ^ (lam - 1) = (1 + lam * degenerateLogOneAdd lam (-z)) * (1 - z)⁻¹ := by
    by_cases hlam : lam = 0
    · subst hlam; simp [Real.rpow_neg_one]
    · rw [degenerateLogOneAdd_def, degenerateLog_of_ne_zero hlam, ← sub_eq_add_neg,
        Real.rpow_sub hpos, Real.rpow_one]
      field_simp [hlam]
      ring
  have hrpow2 : (1 - z) ^ (-((r + 1 : ℕ) : ℝ)) = ((1 - z) ^ (r + 1))⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hrpow1, hrpow2]
  rcases r with _ | r
  · simp [pow_succ]
    ring
  · rw [pow_succ (1 - z) r]
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    field_simp [hne]
    ring

/-- Exact Equation `(20)` form of the analytic first derivative on $(-\infty, 1)$ for $r \ge 1$:
$$\frac{\mathrm{d}}{\mathrm{d}z}\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^r}\right) =
\frac{r}{(1 - z)^{r + 1}}\left\{\frac{1}{r} - \log_\lambda(1 - z)
\left(1 - \frac{\lambda}{r}\right)\right\}.$$ -/
theorem hasDerivAt_neg_degenerateLog_div_pow_of_pos (lam : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun x : ℝ ↦ -degenerateLog lam (1 - x) / (1 - x) ^ r)
      (((r : ℝ) / (1 - z) ^ (r + 1)) *
        (1 / (r : ℝ) - degenerateLog lam (1 - z) * (1 - lam / (r : ℝ)))) z := by
  have heq : (fun x : ℝ ↦ -degenerateLog lam (1 - x) / (1 - x) ^ r) =
      fun x : ℝ ↦ -degenerateLogOneAdd lam (-x) / (1 - x) ^ r := by
    ext x
    rw [degenerateLogOneAdd_def, show 1 + -x = 1 - x by ring]
  rw [heq]
  refine (hasDerivAt_neg_degenerateLog_div_pow lam r hz).congr_deriv ?_
  have hpos : 0 < 1 - z := sub_pos.mpr hz
  have hne : (1 - z) ^ (r + 1) ≠ 0 := pow_ne_zero _ hpos.ne'
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, degenerateLogOneAdd_def,
    show 1 + -z = 1 - z by ring]
  field_simp [hne, hr0]
  ring

private lemma iteratedDeriv_one_div_pow :
    ∀ (m a : ℕ) {w : ℝ}, w < 1 → 1 ≤ a →
      iteratedDeriv m (fun x : ℝ ↦ 1 / (1 - x) ^ a) w =
        (((a + m - 1).factorial : ℝ) / ((a - 1).factorial : ℝ)) / (1 - w) ^ (a + m)
  | 0, a, w, _, ha => by
    rcases a with _ | a
    · omega
    · have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      simp [div_self haf]
  | m + 1, a, w, hw, ha => by
    rw [iteratedDeriv_succ']
    have hpow_eq : ∀ᶠ x in 𝓝 w,
        deriv (fun y : ℝ ↦ 1 / (1 - y) ^ a) x = (a : ℝ) * (1 / (1 - x) ^ (a + 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds hw] with x hx
      have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      have hpow_x : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ a)
          ((a : ℝ) * (1 - x) ^ (a - 1) * (-1)) x :=
        HasDerivAt.pow hsub a
      have hd := (hpow_x.inv (pow_ne_zero a hne)).deriv
      change deriv (fun y : ℝ ↦ ((1 - y) ^ a)⁻¹) x =
        -(↑a * (1 - x) ^ (a - 1) * -1) / ((1 - x) ^ a) ^ 2 at hd
      simp only [one_div]
      rw [hd]
      rcases a with _ | a
      · simp
      · rw [pow_succ (1 - x) a]
        simp only [Nat.add_sub_cancel, Nat.cast_succ]
        field_simp [hne]
        ring
    have hc_pow : ContDiffAt ℝ m (fun x : ℝ ↦ 1 / (1 - x) ^ (a + 1)) w := by
      have hne : 1 - w ≠ 0 := (sub_pos.mpr hw).ne'
      exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow _)
        (pow_ne_zero _ hne)
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hpow_eq,
      iteratedDeriv_const_mul (a : ℝ) hc_pow,
      iteratedDeriv_one_div_pow m (a + 1) hw (by omega)]
    rcases a with _ | a
    · omega
    · have ha1 : (a + 1 + 1 + m - 1) = a + m + 1 := by omega
      have ha2 : (a + 1 + (m + 1) - 1) = a + m + 1 := by omega
      have ha3 : (a + 1 + 1 - 1) = a + 1 := by omega
      have ha4 : (a + 1 - 1) = a := by omega
      rw [ha1, ha2, ha3, ha4, show a + 1 + 1 + m = a + m + 2 by omega,
        show a + 1 + (m + 1) = a + m + 2 by omega]
      have ha_fact : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      rw [Nat.factorial_succ a]
      push_cast; field_simp

private lemma one_add_mul_aeval_degPolyQ_shift (lam : ℝ) (a b : ℕ) :
    1 + lam * Polynomial.aeval lam (degPolyQ a (b + 1)) =
      (1 - lam / (a : ℝ)) * (1 + lam * Polynomial.aeval lam (degPolyQ (a + 1) b)) := by
  have hpa : (1 + lam * Polynomial.aeval lam (degPolyQ a (b + 1))) =
      ∏ i ∈ Finset.range (b + 1), (1 - lam / ((a + i : ℕ) : ℝ)) := by
    have h := congrArg (Polynomial.aeval lam) (one_add_X_mul_degPolyQ a (b + 1))
    simpa [map_add, map_one, map_mul, map_prod, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, eq_ratCast, div_eq_inv_mul, mul_comm lam] using h
  have hpb : (1 + lam * Polynomial.aeval lam (degPolyQ (a + 1) b)) =
      ∏ i ∈ Finset.range b, (1 - lam / ((a + 1 + i : ℕ) : ℝ)) := by
    have h := congrArg (Polynomial.aeval lam) (one_add_X_mul_degPolyQ (a + 1) b)
    simpa [map_add, map_one, map_mul, map_prod, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, eq_ratCast, div_eq_inv_mul, mul_comm lam] using h
  rw [hpa, hpb, Finset.prod_range_succ']
  simp only [add_zero, mul_comm (1 - lam / (a : ℝ))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show a + (i + 1) = a + 1 + i by omega]

private lemma degPolyQ_shift_sum_rel (lam : ℝ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∀ m : ℕ,
      (harmonic (r₀ + (m + 1) - 1) - harmonic (r₀ - 1) : ℝ) +
          lam * ∑ l ∈ Finset.Icc 2 (m + 1),
            (1 / ((r₀ + l - 1 : ℕ) : ℝ)) * Polynomial.aeval lam (degPolyQ r₀ (l - 1)) =
        (1 / (r₀ : ℝ)) +
          (1 - lam / (r₀ : ℝ)) *
            ((harmonic (r₀ + 1 + m - 1) - harmonic (r₀ + 1 - 1) : ℝ) +
              lam * ∑ l ∈ Finset.Icc 2 m,
                (1 / ((r₀ + 1 + l - 1 : ℕ) : ℝ)) *
                  Polynomial.aeval lam (degPolyQ (r₀ + 1) (l - 1))) := by
  have hr0_pos : (r₀ : ℝ) ≠ 0 := by positivity
  intro m
  have hsum1 :
      lam * ∑ l ∈ Finset.Icc 2 (m + 1),
          (1 / ((r₀ + l - 1 : ℕ) : ℝ)) * Polynomial.aeval lam (degPolyQ r₀ (l - 1)) =
        -(lam / (r₀ : ℝ)) * (harmonic (r₀ + 1 + m - 1) - harmonic (r₀ + 1 - 1) : ℝ) +
          (1 - lam / (r₀ : ℝ)) * (lam * ∑ l ∈ Finset.Icc 2 m,
            (1 / ((r₀ + 1 + l - 1 : ℕ) : ℝ)) *
              Polynomial.aeval lam (degPolyQ (r₀ + 1) (l - 1))) := by
    induction m with
    | zero =>
      have he21 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have he20 : (Finset.Icc 2 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      simp only [zero_add, he21, he20, Finset.sum_empty, mul_zero, add_zero, sub_self]
    | succ m ihm =>
      have hle1 : 2 ≤ m + 1 + 1 := by omega
      rw [Finset.sum_Icc_succ_top hle1, mul_add, ihm]
      have hhar_step : (harmonic (r₀ + 1 + (m + 1) - 1) - harmonic (r₀ + 1 - 1) : ℝ) =
          (harmonic (r₀ + 1 + m - 1) - harmonic (r₀ + 1 - 1) : ℝ) +
            1 / ((r₀ + 1 + m : ℕ) : ℝ) := by
        have heq : r₀ + 1 + (m + 1) - 1 = (r₀ + 1 + m - 1) + 1 := by omega
        rw [heq, harmonic_succ, show r₀ + 1 + m - 1 + 1 = r₀ + 1 + m by omega]
        push_cast; ring
      rw [hhar_step]
      rcases eq_or_ne m 0 with rfl | hm
      · have he20 : (Finset.Icc 2 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        have he21 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        simp only [zero_add, he20, he21, Finset.sum_empty, mul_zero, add_zero, Nat.add_sub_cancel,
          degPolyQ_one, map_neg, Polynomial.aeval_C, eq_ratCast, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast]
        rw [show r₀ + (1 + 1) - 1 = r₀ + 1 by omega]
        field_simp [hr0_pos]
        ring
      · have hle2 : 2 ≤ m + 1 := by omega
        rw [Finset.sum_Icc_succ_top hle2, mul_add lam, mul_add (1 - lam / (r₀ : ℝ))]
        have heval_m :
            lam * ((1 / ((r₀ + (m + 1 + 1) - 1 : ℕ) : ℝ)) *
                Polynomial.aeval lam (degPolyQ r₀ (m + 1 + 1 - 1))) =
              -(lam / (r₀ : ℝ)) * (1 / ((r₀ + 1 + m : ℕ) : ℝ)) +
                (1 - lam / (r₀ : ℝ)) * (lam * ((1 / ((r₀ + 1 + (m + 1) - 1 : ℕ) : ℝ)) *
                  Polynomial.aeval lam (degPolyQ (r₀ + 1) (m + 1 - 1)))) := by
          have hidx1 : r₀ + (m + 1 + 1) - 1 = r₀ + 1 + m := by omega
          have hidx2 : r₀ + 1 + (m + 1) - 1 = r₀ + 1 + m := by omega
          rw [hidx1, hidx2, Nat.add_sub_cancel]
          rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨m', rfl⟩
          rw [show m' + 1 + 1 - 1 = m' + 1 by omega]
          have heq_lhs :
              lam * (1 / ((r₀ + 1 + (m' + 1) : ℕ) : ℝ) *
                  Polynomial.aeval lam (degPolyQ r₀ (m' + 1 + 1))) =
                1 / ((r₀ + 1 + (m' + 1) : ℕ) : ℝ) *
                  (lam * Polynomial.aeval lam (degPolyQ r₀ (m' + 1 + 1))) := by ring
          have heq_rhs :
              -(lam / (r₀ : ℝ)) * (1 / ((r₀ + 1 + (m' + 1) : ℕ) : ℝ)) +
                (1 - lam / (r₀ : ℝ)) * (lam * (1 / ((r₀ + 1 + (m' + 1) : ℕ) : ℝ) *
                  Polynomial.aeval lam (degPolyQ (r₀ + 1) (m' + 1)))) =
                1 / ((r₀ + 1 + (m' + 1) : ℕ) : ℝ) *
                  (-(lam / (r₀ : ℝ)) + (1 - lam / (r₀ : ℝ)) *
                    (lam * Polynomial.aeval lam (degPolyQ (r₀ + 1) (m' + 1)))) := by ring
          have hq_m'' : lam * Polynomial.aeval lam (degPolyQ r₀ (m' + 1 + 1)) =
              -(lam / (r₀ : ℝ)) + (1 - lam / (r₀ : ℝ)) *
                (lam * Polynomial.aeval lam (degPolyQ (r₀ + 1) (m' + 1))) := by
            have h := one_add_mul_aeval_degPolyQ_shift lam r₀ (m' + 1)
            linear_combination h
          rw [heq_lhs, heq_rhs, hq_m'']
        rw [heval_m]; ring
  have hhar1 : (harmonic (r₀ + (m + 1) - 1) - harmonic (r₀ - 1) : ℝ) =
      1 / (r₀ : ℝ) + (harmonic (r₀ + 1 + m - 1) - harmonic (r₀ + 1 - 1) : ℝ) := by
    have hhar_r0 : harmonic (r₀ + 1 - 1) = harmonic (r₀ - 1) + ((r₀ : ℚ))⁻¹ := by
      have heq : r₀ + 1 - 1 = (r₀ - 1) + 1 := by omega
      rw [heq, harmonic_succ, show (r₀ - 1) + 1 = r₀ by omega]
    rw [show r₀ + (m + 1) - 1 = r₀ + 1 + m - 1 by omega, hhar_r0]
    push_cast; ring
  rw [hhar1, hsum1]
  ring

private lemma contDiffAt_neg_degenerateLog_div_pow (lam : ℝ) (m a : ℕ) {w : ℝ} (hw : w < 1) :
    ContDiffAt ℝ m (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x) / (1 - x) ^ a) w := by
  have hpos : 0 < 1 - w := sub_pos.mpr hw
  have hlogc : ContDiffAt ℝ m (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x)) w := by
    by_cases hlam : lam = 0
    · subst hlam
      have heq : (fun x : ℝ ↦ -degenerateLogOneAdd 0 (-x)) =
          fun x : ℝ ↦ -Real.log (1 - x) := by
        ext x; simp [degenerateLogOneAdd_zero_left, sub_eq_add_neg]
      rw [heq]
      exact ((contDiffAt_const.sub contDiffAt_id).log hpos.ne').neg
    · have heq : (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x)) =
          fun x : ℝ ↦ -(((1 - x) ^ lam - 1) / lam) := by
        ext x; simp [degenerateLogOneAdd_def, degenerateLog_of_ne_zero hlam, sub_eq_add_neg]
      rw [heq]
      exact (((((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne
        hpos.ne').sub contDiffAt_const).div_const lam)).neg
  exact hlogc.div ((contDiffAt_const.sub contDiffAt_id).pow _) (pow_ne_zero _ hpos.ne')

/-- Real-analytic $k$-th derivative formula on $(-\infty, 1)$
(Equations `(26)`--`(27)` of `arXiv:2205.10010`): for $r \ge 1$, $k \in \mathbb{N}$, and $z < 1$,
$$\frac{\mathrm{d}^k}{\mathrm{d}z^k}\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^r}\right)
= \frac{(r + k - 1)!}{(r - 1)!}\frac{1}{(1 - z)^{r + k}}\left\{
\left(H_{r+k-1} - H_{r-1} + \lambda\sum_{l=2}^k \frac{q_{l-1}(\lambda)}{r + l - 1}\right)
- (1 + \lambda q_k(\lambda))\log_\lambda(1 - z)\right\}.$$ -/
theorem iteratedDeriv_neg_degenerateLog_div_pow (lam : ℝ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {z : ℝ} (hz : z < 1) :
    iteratedDeriv k (fun x : ℝ ↦ -degenerateLogOneAdd lam (-x) / (1 - x) ^ r) z =
      (((r + k - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) *
        ((1 / (1 - z) ^ (r + k)) *
            ((harmonic (r + k - 1) - harmonic (r - 1) : ℝ) +
              lam * ∑ l ∈ Finset.Icc 2 k,
                (1 / ((r + l - 1 : ℕ) : ℝ)) * Polynomial.aeval lam (degPolyQ r (l - 1))) +
          (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
            (-degenerateLogOneAdd lam (-z) / (1 - z) ^ (r + k))) := by
  induction k generalizing r z with
  | zero =>
    have hr0 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hr0, degPolyQ_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hev' : ∀ᶠ x in 𝓝 z,
        deriv (fun y : ℝ ↦ -degenerateLogOneAdd lam (-y) / (1 - y) ^ r) x =
          1 / (1 - x) ^ (r + 1) +
            ((r : ℝ) - lam) * (-degenerateLogOneAdd lam (-x) / (1 - x) ^ (r + 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds hz] with x hx
      rw [(hasDerivAt_neg_degenerateLog_div_pow lam r hx).deriv,
        Real.rpow_neg (sub_pos.mpr hx).le, Real.rpow_natCast, one_div]
    have hc1 : ContDiffAt ℝ m (fun x : ℝ ↦ 1 / (1 - x) ^ (r + 1)) z := by
      have hne : 1 - z ≠ 0 := (sub_pos.mpr hz).ne'
      exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow _)
        (pow_ne_zero _ hne)
    have hc2_base := contDiffAt_neg_degenerateLog_div_pow lam m (r + 1) hz
    have hc2 : ContDiffAt ℝ m (fun x : ℝ ↦
        ((r : ℝ) - lam) * (-degenerateLogOneAdd lam (-x) / (1 - x) ^ (r + 1))) z :=
      contDiffAt_const.mul hc2_base
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hev']
    have hadd := iteratedDeriv_add hc1 hc2
    change iteratedDeriv m
        (fun x : ℝ ↦ 1 / (1 - x) ^ (r + 1) +
          ((r : ℝ) - lam) * (-degenerateLogOneAdd lam (-x) / (1 - x) ^ (r + 1))) z =
      iteratedDeriv m (fun x : ℝ ↦ 1 / (1 - x) ^ (r + 1)) z +
        iteratedDeriv m (fun x : ℝ ↦
          ((r : ℝ) - lam) * (-degenerateLogOneAdd lam (-x) / (1 - x) ^ (r + 1))) z at hadd
    rw [hadd, iteratedDeriv_const_mul ((r : ℝ) - lam) hc2_base,
      iteratedDeriv_one_div_pow m (r + 1) hz (by omega), ih (by omega) hz]
    have hr0_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr0_pos : (r : ℝ) ≠ 0 := by positivity
    have hq_step := one_add_mul_aeval_degPolyQ_shift lam r m
    have hsum_rel := degPolyQ_shift_sum_rel lam hr m
    rw [Nat.add_sub_cancel r 1] at hsum_rel
    have hfac_m1 : (((r + 1 + m - 1).factorial : ℝ) / ((r + 1 - 1).factorial : ℝ)) =
        (((r + (m + 1) - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) / (r : ℝ) := by
      have h1 : r + 1 + m - 1 = r + (m + 1) - 1 := by omega
      have h2 : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [h1, h2, Nat.factorial_succ, show r - 1 + 1 = r by omega]
      push_cast; field_simp [hr0_pos, hr0_ne]
    have hmul_sub : ((r : ℝ) - lam) / (r : ℝ) = 1 - lam / (r : ℝ) := by
      field_simp [hr0_pos]
    rw [hfac_m1, show r + 1 + m = r + (m + 1) by omega,
      show (r + 1) - 1 = r by omega, show (r + (m + 1) - 1) = r + 1 + m - 1 by omega]
    calc
      (((r + 1 + m - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) / (r : ℝ) /
            (1 - z) ^ (r + (m + 1)) +
          ((r : ℝ) - lam) *
            ((((r + 1 + m - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) / (r : ℝ) *
              ((1 / (1 - z) ^ (r + (m + 1))) *
                  ((harmonic (r + 1 + m - 1) - harmonic r : ℝ) +
                    lam * ∑ l ∈ Finset.Icc 2 m,
                      (1 / ((r + 1 + l - 1 : ℕ) : ℝ)) *
                        Polynomial.aeval lam (degPolyQ (r + 1) (l - 1))) +
                (1 + lam * Polynomial.aeval lam (degPolyQ (r + 1) m)) *
                  (-degenerateLogOneAdd lam (-z) / (1 - z) ^ (r + (m + 1)))))
          = (((r + 1 + m - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) *
              ((1 / (1 - z) ^ (r + (m + 1))) *
                  (1 / (r : ℝ) + (1 - lam / (r : ℝ)) *
                    ((harmonic (r + 1 + m - 1) - harmonic r : ℝ) +
                      lam * ∑ l ∈ Finset.Icc 2 m,
                        (1 / ((r + 1 + l - 1 : ℕ) : ℝ)) *
                          Polynomial.aeval lam (degPolyQ (r + 1) (l - 1)))) +
                ((1 - lam / (r : ℝ)) *
                  (1 + lam * Polynomial.aeval lam (degPolyQ (r + 1) m))) *
                  (-degenerateLogOneAdd lam (-z) / (1 - z) ^ (r + (m + 1)))) := by
            rw [← hmul_sub]; ring
      _ = _ := by
            rw [show r + 1 + m - 1 = r + (m + 1) - 1 by omega] at hsum_rel ⊢
            rw [← hsum_rel, ← hq_step]

/-- Product form of the real-analytic $k$-th derivative of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$
on $(-\infty, 1)$ for $r \ge 1$ and $k \ge 1$:
$$\frac{\mathrm{d}^k}{\mathrm{d}z^k}\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^r}\right)
= \frac{r(r + 1)\cdots(r + k - 1)}{(1 - z)^{r + k}}\left(\frac{1}{r}
+ \sum_{l=2}^k \frac{1}{r + l - 1}\prod_{j=0}^{l - 2}\left(1 - \frac{\lambda}{r + j}\right)\right)
- r(r + 1)\cdots(r + k - 1)\prod_{l=0}^{k - 1}\left(1 - \frac{\lambda}{r + l}\right)
\frac{\log_\lambda(1 - z)}{(1 - z)^{r + k}}.$$ -/
theorem iteratedDeriv_neg_degenerateLog_div_pow_eq_prod (lam : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z < 1) :
    iteratedDeriv k (fun x : ℝ ↦ -degenerateLog lam (1 - x) / (1 - x) ^ r) z =
      ((∏ i ∈ Finset.range k, ((r + i : ℕ) : ℝ)) / (1 - z) ^ (r + k)) *
          (1 / (r : ℝ) + ∑ l ∈ Finset.Icc 2 k,
            (1 / ((r + l - 1 : ℕ) : ℝ)) *
              ∏ j ∈ Finset.range (l - 1), (1 - lam / ((r + j : ℕ) : ℝ))) -
        (∏ i ∈ Finset.range k, ((r + i : ℕ) : ℝ)) *
          (∏ l ∈ Finset.range k, (1 - lam / ((r + l : ℕ) : ℝ))) *
          (degenerateLog lam (1 - z) / (1 - z) ^ (r + k)) := by
  have heq : (fun x : ℝ ↦ -degenerateLog lam (1 - x) / (1 - x) ^ r) =
      fun x : ℝ ↦ -degenerateLogOneAdd lam (-x) / (1 - x) ^ r := by
    ext x
    rw [degenerateLogOneAdd_def, show 1 + -x = 1 - x by ring]
  have hlogz : degenerateLogOneAdd lam (-z) = degenerateLog lam (1 - z) := by
    rw [degenerateLogOneAdd_def, show 1 + -z = 1 - z by ring]
  have hprod_fac : ∀ n : ℕ, ∏ i ∈ Finset.range n, ((r + i : ℕ) : ℝ) =
      ((r + n - 1).factorial : ℝ) / ((r - 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      have hr0 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [div_self hr0]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : r + (n + 1) - 1 = (r + n - 1) + 1 := by omega
      have h2 : (r + n - 1) + 1 = r + n := by omega
      rw [h1, Nat.factorial_succ, h2]
      push_cast
      ring
  have hpoly : ∀ m : ℕ, 1 + lam * Polynomial.aeval lam (degPolyQ r m) =
      ∏ j ∈ Finset.range m, (1 - lam / ((r + j : ℕ) : ℝ)) := by
    intro m
    have h := congrArg (Polynomial.aeval lam) (one_add_X_mul_degPolyQ r m)
    simpa [map_add, map_one, map_mul, map_prod, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, eq_ratCast, div_eq_inv_mul, mul_comm lam] using h
  have hharm : (harmonic (r + k - 1) - harmonic (r - 1) : ℝ) =
      1 / (r : ℝ) + ∑ l ∈ Finset.Icc 2 k, (1 / ((r + l - 1 : ℕ) : ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have he : (Finset.Icc 2 1 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have hr1 : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [he, Finset.sum_empty, add_zero, hr1, harmonic_succ, show (r - 1) + 1 = r by omega]
      push_cast
      ring
    | succ m hm ih =>
      have hle : 2 ≤ m + 1 := by omega
      have h1 : r + (m + 1) - 1 = (r + m - 1) + 1 := by omega
      have h2 : (r + m - 1) + 1 = r + m := by omega
      rw [Finset.sum_Icc_succ_top hle, h1, harmonic_succ, h2, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast, ← one_div ((r + m : ℕ) : ℝ)]
      linear_combination ih
  have hsum :
      1 / (r : ℝ) + ∑ l ∈ Finset.Icc 2 k,
          (1 / ((r + l - 1 : ℕ) : ℝ)) *
            ∏ j ∈ Finset.range (l - 1), (1 - lam / ((r + j : ℕ) : ℝ)) =
        (harmonic (r + k - 1) - harmonic (r - 1) : ℝ) +
          lam * ∑ l ∈ Finset.Icc 2 k,
            (1 / ((r + l - 1 : ℕ) : ℝ)) * Polynomial.aeval lam (degPolyQ r (l - 1)) := by
    have hcongr : ∑ l ∈ Finset.Icc 2 k,
        (1 / ((r + l - 1 : ℕ) : ℝ)) *
          ∏ j ∈ Finset.range (l - 1), (1 - lam / ((r + j : ℕ) : ℝ)) =
      ∑ l ∈ Finset.Icc 2 k,
        (1 / ((r + l - 1 : ℕ) : ℝ) +
          lam * ((1 / ((r + l - 1 : ℕ) : ℝ)) * Polynomial.aeval lam (degPolyQ r (l - 1)))) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hpoly (l - 1)]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc, hharm]
  rw [heq, iteratedDeriv_neg_degenerateLog_div_pow lam hr k hz, hlogz, ← hprod_fac k,
    ← hsum, hpoly k]
  ring

end RealAnalyticDerivative

end Papers.arxiv_2205_10010
