module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.ResponsePhysicality

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_05017.BorderSets

/-!
# Above-Border No-Jump Regime (`F₀ ≥ 6.5321`)

This module formalizes the above-border no-jump regime of Subsection 4.1.1 (, line 341)
of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`).

Combining a quartic Young inequality on the reduced 4-term factored form of `jumpFn` with
degree-`7` quadratic Taylor enclosures and a convexity interpolation around `F₀^(4) ≈ 6.5321`, we
prove that for every `F₀ ≥ 65321 / 10000`, `jumpFn A₀ > 0` for all `A₀ ≥ 0`, and therefore no real
or physical jump points exist.

## Main declarations

* `Papers.arxiv_2203_05017.benchmark_no_jumps_above_border`:
  global positivity `0 < jumpFn A₀` on `A₀ ≥ 0` and absence of real or physical jump points for all
  `F₀ ≥ 65321 / 10000`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  , line 341):
  `Papers.arxiv_2203_05017.benchmark_no_jumps_above_border`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Taylor and Degree-7 Quadratic Enclosures -/

private lemma cast_choose_eq (n k : ℕ) :
    (n.choose k : ℝ) = if k ≤ n then
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) else 0 := by
  split_ifs with h
  · exact Nat.cast_choose ℝ h
  · push Not at h; simp [Nat.choose_eq_zero_of_lt h]

private lemma taylor_quad_pos_Icc {Q : ℝ[X]} {d : ℕ} {lo hi : ℝ} (hd : 2 ≤ d)
    (hdeg : Q.natDegree ≤ d)
    (hc2 : 0 < (Q.hasseDeriv 2).eval ((lo + hi) / 2) - ∑ k ∈ Finset.range (d - 2),
      |(Q.hasseDeriv (3 + k)).eval ((lo + hi) / 2)| * ((hi - lo) / 2) ^ (1 + k))
    (hdisc : ((Q.hasseDeriv 1).eval ((lo + hi) / 2)) ^ 2 < 4 * Q.eval ((lo + hi) / 2) *
      ((Q.hasseDeriv 2).eval ((lo + hi) / 2) - ∑ k ∈ Finset.range (d - 2),
        |(Q.hasseDeriv (3 + k)).eval ((lo + hi) / 2)| * ((hi - lo) / 2) ^ (1 + k))) :
    ∀ y ∈ Set.Icc lo hi, 0 < Q.eval y := by
  intro y hy; set c := (lo + hi) / 2; set δ := (hi - lo) / 2; set t := y - c
  have ht : |t| ≤ δ := abs_le.mpr
    ⟨by dsimp [t, c, δ]; linarith [hy.1], by dsimp [t, c, δ]; linarith [hy.2]⟩
  rw [← Polynomial.taylor_eval_sub c Q y]; set R := Q.taylor c
  rw [R.eval_eq_sum_range' (Nat.lt_succ_of_le (by simpa [R] using hdeg)) t,
    ← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ d + 1), Finset.sum_Ico_eq_sum_range,
    show d + 1 - 3 = d - 2 by omega]
  have hr3 : ∑ k ∈ Finset.range 3, R.coeff k * t ^ k =
      Q.eval c + (Q.hasseDeriv 1).eval c * t + (Q.hasseDeriv 2).eval c * t ^ 2 := by
    simp [Finset.sum_range_succ, R, Polynomial.taylor_coeff]
  set tail := ∑ k ∈ Finset.range (d - 2), |(Q.hasseDeriv (3 + k)).eval c| * δ ^ (1 + k)
  have htail : -(tail * t ^ 2) ≤ ∑ k ∈ Finset.range (d - 2), R.coeff (3 + k) * t ^ (3 + k) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show R.coeff (3 + k) = (Q.hasseDeriv (3 + k)).eval c from Polynomial.taylor_coeff c Q _]
    have habs : |(Q.hasseDeriv (3 + k)).eval c * t ^ (3 + k)| ≤
        |(Q.hasseDeriv (3 + k)).eval c| * δ ^ (1 + k) * t ^ 2 := by
      rw [show (3 + k : ℕ) = (1 + k) + 2 by omega, pow_add, abs_mul, abs_mul,
        abs_pow, abs_pow, sq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg t) ht _) (abs_nonneg _)) (sq_nonneg t)
    linarith [neg_abs_le ((Q.hasseDeriv (3 + k)).eval c * t ^ (3 + k))]
  set c2 := (Q.hasseDeriv 2).eval c - tail
  have h4 : 0 < 4 * c2 * (Q.eval c + (Q.hasseDeriv 1).eval c * t + c2 * t ^ 2) := by
    have := sq_nonneg (2 * c2 * t + (Q.hasseDeriv 1).eval c)
    linarith [show 4 * c2 * (Q.eval c + (Q.hasseDeriv 1).eval c * t + c2 * t ^ 2) =
      (2 * c2 * t + (Q.hasseDeriv 1).eval c) ^ 2 +
        (4 * Q.eval c * c2 - ((Q.hasseDeriv 1).eval c) ^ 2) by ring]
  have hquad := (mul_pos_iff_of_pos_left (by linarith : 0 < 4 * c2)).mp h4
  have hid : Q.eval c + (Q.hasseDeriv 1).eval c * t + (Q.hasseDeriv 2).eval c * t ^ 2 -
      tail * t ^ 2 = Q.eval c + (Q.hasseDeriv 1).eval c * t + c2 * t ^ 2 := by simp only [c2]; ring
  rw [hr3]; linarith

private def eval7 (c7 c6 c5 c4 c3 c2 c1 c0 x : ℝ) : ℝ :=
  c7 * x ^ 7 + c6 * x ^ 6 + c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0

private lemma eval7_shift (c7 c6 c5 c4 c3 c2 c1 c0 c t : ℝ) :
    eval7 c7 c6 c5 c4 c3 c2 c1 c0 (c + t) =
      eval7 c7 (7 * c7 * c + c6) (21 * c7 * c ^ 2 + 6 * c6 * c + c5)
        (35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4)
        (35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3)
        (21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 + 3 * c3 * c + c2)
        (7 * c7 * c ^ 6 + 6 * c6 * c ^ 5 + 5 * c5 * c ^ 4 + 4 * c4 * c ^ 3 + 3 * c3 * c ^ 2 +
          2 * c2 * c + c1) (eval7 c7 c6 c5 c4 c3 c2 c1 c0 c) t := by
  simp only [eval7]; ring

private lemma eval7_pos_Icc {c7 c6 c5 c4 c3 c2 c1 c0 lo hi : ℝ}
    (hb : let c := (lo + hi) / 2; let δ := (hi - lo) / 2
      |7 * c7 * c ^ 6 + 6 * c6 * c ^ 5 + 5 * c5 * c ^ 4 + 4 * c4 * c ^ 3 + 3 * c3 * c ^ 2 +
          2 * c2 * c + c1| * δ +
        |21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 +
          3 * c3 * c + c2| * δ ^ 2 +
        |35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3| * δ ^ 3 +
        |35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4| * δ ^ 4 +
        |21 * c7 * c ^ 2 + 6 * c6 * c + c5| * δ ^ 5 + |7 * c7 * c + c6| * δ ^ 6 + |c7| * δ ^ 7 <
        eval7 c7 c6 c5 c4 c3 c2 c1 c0 c) :
    ∀ y ∈ Set.Icc lo hi, 0 < eval7 c7 c6 c5 c4 c3 c2 c1 c0 y := by
  intro y hy; set c := (lo + hi) / 2; set δ := (hi - lo) / 2; set t := y - c
  have ht : |t| ≤ δ := abs_le.mpr
    ⟨by dsimp [t, c, δ]; linarith [hy.1], by dsimp [t, c, δ]; linarith [hy.2]⟩
  have hp : ∀ k : ℕ, ∀ b : ℝ, -(|b| * δ ^ k) ≤ b * t ^ k := fun k b ↦ by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht k) (abs_nonneg b)
    rw [← abs_pow, ← abs_mul] at h1; linarith [neg_abs_le (b * t ^ k)]
  rw [show y = c + t by simp [t], eval7_shift]; simp only [eval7] at hb ⊢
  have h1 := hp 1 (7*c7*c^6 + 6*c6*c^5 + 5*c5*c^4 + 4*c4*c^3 + 3*c3*c^2 + 2*c2*c + c1)
  simp only [pow_one] at h1
  linarith [hb, h1,
    hp 2 (21*c7*c^5 + 15*c6*c^4 + 10*c5*c^3 + 6*c4*c^2 + 3*c3*c + c2),
    hp 3 (35*c7*c^4 + 20*c6*c^3 + 10*c5*c^2 + 4*c4*c + c3),
    hp 4 (35*c7*c^3 + 15*c6*c^2 + 5*c5*c + c4),
    hp 5 (21*c7*c^2 + 6*c6*c + c5), hp 6 (7*c7*c + c6), hp 7 c7]

private lemma quad_rem_pos {b0 b1 b2 b3 b4 b5 b6 c7 δ t : ℝ} (ht : |t| ≤ δ)
    (hc2 : 0 < b2 - (|b3| * δ + |b4| * δ ^ 2 + |b5| * δ ^ 3 + |b6| * δ ^ 4 + |c7| * δ ^ 5))
    (hdisc : b1 ^ 2 <
      4 * b0 * (b2 - (|b3| * δ + |b4| * δ ^ 2 + |b5| * δ ^ 3 + |b6| * δ ^ 4 + |c7| * δ ^ 5))) :
    0 < eval7 c7 b6 b5 b4 b3 b2 b1 b0 t := by
  have hp : ∀ k : ℕ, ∀ b : ℝ, 0 ≤ b * t ^ (k + 2) + |b| * δ ^ k * t ^ 2 := fun k b ↦ by
    have h1 : |b * t ^ (k + 2)| ≤ |b| * δ ^ k * t ^ 2 := by
      rw [pow_add, ← mul_assoc, abs_mul, abs_mul, abs_pow, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht k) (abs_nonneg b))
        (sq_nonneg t)
    linarith only [h1, neg_abs_le (b * t ^ (k + 2))]
  set q2 := b2 - (|b3| * δ + |b4| * δ ^ 2 + |b5| * δ ^ 3 + |b6| * δ ^ 4 + |c7| * δ ^ 5)
  have h4 : 0 < 4 * q2 * (b0 + b1 * t + q2 * t ^ 2) := by
    have hsq := sq_nonneg (2 * q2 * t + b1)
    have hid4 : 4 * q2 * (b0 + b1 * t + q2 * t ^ 2) =
        (2 * q2 * t + b1) ^ 2 + (4 * b0 * q2 - b1 ^ 2) := by ring
    linarith only [hsq, hdisc, hid4]
  have hq : 0 < b0 + b1 * t + q2 * t ^ 2 :=
    (mul_pos_iff_of_pos_left (by linarith only [hc2] : 0 < 4 * q2)).mp h4
  have hp1 := hp 1 b3; have hp2 := hp 2 b4; have hp3 := hp 3 b5
  have hp4 := hp 4 b6; have hp5 := hp 5 c7
  simp only [Nat.reduceAdd, pow_one] at hp1 hp2 hp3 hp4 hp5
  have hid :
      eval7 c7 b6 b5 b4 b3 b2 b1 b0 t =
        (b0 + b1 * t + q2 * t ^ 2) + (b3 * t ^ 3 + |b3| * δ * t ^ 2) +
          (b4 * t ^ 4 + |b4| * δ ^ 2 * t ^ 2) + (b5 * t ^ 5 + |b5| * δ ^ 3 * t ^ 2) +
          (b6 * t ^ 6 + |b6| * δ ^ 4 * t ^ 2) + (c7 * t ^ 7 + |c7| * δ ^ 5 * t ^ 2) := by
    simp only [eval7, q2]; ring
  rw [hid]
  linarith only [hp1, hp2, hp3, hp4, hp5, hq]

private lemma eval7_quad_pos_Icc {c7 c6 c5 c4 c3 c2 c1 c0 lo hi : ℝ}
    (hc2 : let c := (lo + hi) / 2; let δ := (hi - lo) / 2
      0 < (21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 +
          3 * c3 * c + c2) -
        (|35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3| * δ +
          |35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4| * δ ^ 2 +
          |21 * c7 * c ^ 2 + 6 * c6 * c + c5| * δ ^ 3 + |7 * c7 * c + c6| * δ ^ 4 + |c7| * δ ^ 5))
    (hdisc : let c := (lo + hi) / 2; let δ := (hi - lo) / 2
      (7 * c7 * c ^ 6 + 6 * c6 * c ^ 5 + 5 * c5 * c ^ 4 + 4 * c4 * c ^ 3 + 3 * c3 * c ^ 2 +
          2 * c2 * c + c1) ^ 2 < 4 * eval7 c7 c6 c5 c4 c3 c2 c1 c0 c *
        ((21 * c7 * c ^ 5 + 15 * c6 * c ^ 4 + 10 * c5 * c ^ 3 + 6 * c4 * c ^ 2 +
            3 * c3 * c + c2) -
          (|35 * c7 * c ^ 4 + 20 * c6 * c ^ 3 + 10 * c5 * c ^ 2 + 4 * c4 * c + c3| * δ +
            |35 * c7 * c ^ 3 + 15 * c6 * c ^ 2 + 5 * c5 * c + c4| * δ ^ 2 +
            |21 * c7 * c ^ 2 + 6 * c6 * c + c5| * δ ^ 3 + |7 * c7 * c + c6| * δ ^ 4 +
            |c7| * δ ^ 5))) :
    ∀ y ∈ Set.Icc lo hi, 0 < eval7 c7 c6 c5 c4 c3 c2 c1 c0 y := by
  intro y hy
  rw [show y = (lo + hi) / 2 + (y - (lo + hi) / 2) by ring, eval7_shift]
  exact quad_rem_pos
    (abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩) hc2 hdisc

/-! ### 2. Young Inequality, Interpolation Around `F₀^(4)`, and Global No-Jump Theorem -/

private lemma quartic_young_pos {α β δ C₀ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hgap : 27 * β ^ 4 < 256 * α ^ 3 * C₀) :
    0 < α * δ ^ 4 - β * δ ^ 3 + C₀ := by
  have hid : 256 * α ^ 3 * (α * δ ^ 4 - β * δ ^ 3) + 27 * β ^ 4 =
      (4 * α * δ - 3 * β) ^ 2 * (16 * α ^ 2 * δ ^ 2 + 8 * α * β * δ + 3 * β ^ 2) := by ring
  have hrhs : 0 ≤ (4 * α * δ - 3 * β) ^ 2 *
      (16 * α ^ 2 * δ ^ 2 + 8 * α * β * δ + 3 * β ^ 2) := by positivity
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 256 * α ^ 3)).mp (by linarith)

private lemma benchmark_jumpFn_ge_reduced {A₀ F₀ : ℝ} (hA0 : 0 ≤ A₀) :
    (8 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * A₀ ^ 3 + F₀) -
        144 * benchmarkZeta ^ 4 * A₀) *
          (benchmarkGamma * A₀ ^ 3 - F₀) ^ 4 * (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 +
        6 * benchmarkF ^ 2 * benchmarkGamma * A₀ ^ 2 *
          (benchmarkGamma * A₀ ^ 3 - F₀) ^ 3 * (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 +
        8 * benchmarkF ^ 4 * benchmarkGamma ^ 2 * A₀ ^ 5 *
          (2 * benchmarkGamma * A₀ ^ 3 + F₀) ^ 2 ≤
      jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  rw [jumpFn_eq_factored]
  have hsq : 0 ≤ A₀ * (benchmarkF ^ 2 * benchmarkGamma * A₀ ^ 2 *
      (2 * benchmarkGamma * A₀ ^ 3 + F₀) - 12 * benchmarkZeta ^ 2 *
      (benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 * (10 * benchmarkGamma * A₀ ^ 3 - F₀)) ^ 2 := by
    positivity
  linarith

private lemma no_jump_young_of_w {A₀ F₀ : ℝ} (hF0 : (65321 / 10000 : ℝ) ≤ F₀)
    (hA0 : 0 < A₀) (hlt : benchmarkGamma * A₀ ^ 3 < F₀)
    (hreg : benchmarkGamma * A₀ ^ 3 / F₀ ≤ 1 / 3 ∨ 8 ≤ F₀) :
    0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  set γ := benchmarkGamma; set ζ := benchmarkZeta; set F := benchmarkF
  have hγv : γ = 783 / 10000 := benchmarkGamma_def
  have hζv : ζ = 25 / 1000 := benchmarkZeta_def
  have hFv : F = 1 / 10 := benchmarkF_def
  have hγ : 0 < γ := by rw [hγv]; norm_num
  have hF0_pos : 0 < F₀ := by linarith
  set u := γ * A₀ ^ 3; set w := u / F₀
  have hw_pos : 0 < w := div_pos (by positivity) hF0_pos
  have hA0_ub : A₀ < (67 / 100 : ℝ) * F₀ := by
    by_contra! hge
    have hp := pow_le_pow_left₀ (by positivity) hge 3
    have hF2 : (65321 / 10000 : ℝ) ^ 2 ≤ F₀ ^ 2 := by nlinarith
    have h2 : 1 < F₀ ^ 2 * γ * (67 / 100 : ℝ) ^ 3 := by rw [hγv]; nlinarith
    have h1 : F₀ < γ * ((67 / 100 : ℝ) * F₀) ^ 3 := by
      rw [show γ * ((67 / 100 : ℝ) * F₀) ^ 3 = F₀ * (F₀ ^ 2 * γ * (67 / 100 : ℝ) ^ 3) by ring]
      exact lt_mul_of_one_lt_right hF0_pos h2
    linarith [h1.trans_le (mul_le_mul_of_nonneg_left hp hγ.le)]
  have hred := benchmark_jumpFn_ge_reduced (F₀ := F₀) hA0.le
  by_cases h10 : 10 * u - F₀ = 0
  · have : 0 < 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 := by rw [hFv, hγv]; positivity
    have h1 : (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) * (u - F₀) ^ 4 *
        (10 * u - F₀) ^ 2 = 0 := by rw [h10]; ring
    have h2 : 6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 = 0 := by rw [h10]; ring
    linarith
  · set α := (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) * (10 * u - F₀) ^ 2
    set β := 6 * F ^ 2 * γ * A₀ ^ 2 * (10 * u - F₀) ^ 2
    set C₀ := 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2
    have hcore : F₀ * (1 / 200 * (5 * w + 49 / 50)) <
        8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
      rw [show u = F₀ * w by simp only [w]; field_simp [hF0_pos.ne'], hζv]
      linarith [show (144 : ℝ) * (25 / 1000) ^ 4 * A₀ <
        144 * (25 / 1000) ^ 4 * ((67 / 100) * F₀) by nlinarith]
    have hcore_pos : 0 < F₀ * (1 / 200 * (5 * w + 49 / 50)) := by positivity
    have hpoly : 34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2 <
        2048 * F₀ ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2 := by
      have hsub : ∀ c : ℝ, c ^ 2 ≤ F₀ ^ 2 →
          0 < 2048 * c ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2 -
            34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2 →
          34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2 <
            2048 * F₀ ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2 :=
        fun c hc hgap ↦ by
          have h1 : (0 : ℝ) ≤ (1 / 200 * (5 * w + 49 / 50)) ^ 3 := by positivity
          have h2 : (0 : ℝ) ≤ (2 * w + 1) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2048)) h1) h2
          linarith
      rcases hreg with hw3 | hF8
      · refine hsub (65 / 10) (by nlinarith) ?_
        set uu := 3 * w; set vv := 1 - 3 * w
        have huu : 0 < uu := by positivity
        have hvv : 0 ≤ vv := sub_nonneg.mpr (by linarith)
        have hid : 2048 * (65 / 10 : ℝ) ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2 -
              34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2 =
            2269479749 / 37968750000 * uu ^ 5 + 22745902709 / 31640625000 * uu ^ 4 * vv +
              75724457107 / 52734375000 * uu ^ 3 * vv ^ 2 +
              6763154351 / 8789062500 * uu ^ 2 * vv ^ 3 +
              293932253 / 11718750000 * uu * vv ^ 4 + 19882681 / 1953125000 * vv ^ 5 := by
          rw [hFv, hγv]; simp only [uu, vv]; ring
        rw [hid]; positivity
      · refine hsub 8 (by nlinarith) ?_
        have hid : 2048 * (8 : ℝ) ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2 -
              34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2 =
            13 * w ^ 2 * (w - 19 / 25) ^ 2 + 1024 / 125 * w ^ 5 + 139 / 15625 * w ^ 4 +
              1330247 / 7812500 * w ^ 3 + 176723413 / 976562500 * w ^ 2 +
              92666027 / 3906250000 * w + 3764768 / 244140625 := by rw [hFv, hγv]; ring
        rw [hid]; positivity
    have hgap : 27 * β ^ 4 < 256 * α ^ 3 * C₀ := by
      have hw10 : 10 * w - 1 ≠ 0 := fun hz ↦ h10 <| by
        simp only [w] at hz; field_simp [hF0_pos.ne'] at hz; linarith
      set fac := F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 6 * (10 * w - 1) ^ 6
      have hfac : 0 < fac := by
        have : 0 < F ^ 4 := by rw [hFv]; norm_num
        have : 0 < (10 * w - 1) ^ 6 := Even.pow_pos (by decide : Even 6) hw10; positivity
      have hl : 27 * β ^ 4 = (34992 * F ^ 4 * γ * w * (10 * w - 1) ^ 2) * F₀ ^ 3 * fac := by
        simp only [β, fac, w, u]; field_simp [hF0_pos.ne']; ring
      have hr : 256 * α ^ 3 * C₀ = (2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 *
          F₀ ^ 2 * (2 * w + 1) ^ 2) * fac := by
        simp only [α, C₀, fac, w, u]; field_simp [hF0_pos.ne']; ring
      have hmul := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hcore hcore_pos.le (by norm_num : 3 ≠ 0))
        (by positivity : 0 < 2048 * F₀ ^ 2 * (2 * w + 1) ^ 2)
      have hbig :
          (2048 * F₀ ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2) * F₀ ^ 3 <
            2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 *
              F₀ ^ 2 * (2 * w + 1) ^ 2 := by
        linarith [show (F₀ * (1 / 200 * (5 * w + 49 / 50))) ^ 3 *
              (2048 * F₀ ^ 2 * (2 * w + 1) ^ 2) =
            (2048 * F₀ ^ 2 * (1 / 200 * (5 * w + 49 / 50)) ^ 3 * (2 * w + 1) ^ 2) * F₀ ^ 3 by ring,
          show (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 *
              (2048 * F₀ ^ 2 * (2 * w + 1) ^ 2) =
            2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 *
              F₀ ^ 2 * (2 * w + 1) ^ 2 by ring]
      rw [hl, hr]
      exact mul_lt_mul_of_pos_right
        (lt_trans (mul_lt_mul_of_pos_right hpoly (pow_pos hF0_pos 3)) hbig) hfac
    have hq := quartic_young_pos (mul_pos (lt_trans hcore_pos hcore) (sq_pos_of_ne_zero h10))
      (by positivity) (sub_pos.mpr hlt).le hgap
    have hform : α * (F₀ - u) ^ 4 - β * (F₀ - u) ^ 3 + C₀ =
        (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) * (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
        6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 + C₀ := by
      simp only [α, β, C₀]; ring
    linarith

private noncomputable def uaBench7 (k10 k6 k4 k0 u : ℝ) : ℝ :=
  let γ := benchmarkGamma; let ζ := benchmarkZeta; let F := benchmarkF; let Fs : ℝ := 65321 / 10000
  eval7 (4000 * k10 * ζ ^ 2) (-16000 * Fs * k10 * ζ ^ 2)
    (600 * F ^ 2 * γ * k6 - 480 * F ^ 2 * k4 * ζ ^ 2 + 23880 * Fs ^ 2 * k10 * ζ ^ 2)
    (-1920 * F ^ 2 * Fs * γ * k6 + 768 * F ^ 2 * Fs * k4 * ζ ^ 2 - 15512 * Fs ^ 3 * k10 * ζ ^ 2)
    (36 * F ^ 4 * γ * k0 + 2166 * F ^ 2 * Fs ^ 2 * γ * k6 -
      72 * F ^ 2 * Fs ^ 2 * k4 * ζ ^ 2 + 3248 * Fs ^ 4 * k10 * ζ ^ 2)
    (36 * F ^ 4 * Fs * γ * k0 - 978 * F ^ 2 * Fs ^ 3 * γ * k6 -
      240 * F ^ 2 * Fs ^ 3 * k4 * ζ ^ 2 + 528 * Fs ^ 5 * k10 * ζ ^ 2)
    (9 * F ^ 4 * Fs ^ 2 * γ * k0 + 138 * F ^ 2 * Fs ^ 4 * γ * k6 +
      24 * F ^ 2 * Fs ^ 4 * k4 * ζ ^ 2 - 152 * Fs ^ 6 * k10 * ζ ^ 2)
    (-6 * F ^ 2 * Fs ^ 5 * γ * k6 + 8 * Fs ^ 7 * k10 * ζ ^ 2) u

private lemma eval_uaBench7 (k10 k6 k4 k0 u : ℝ) :
    uaBench7 k10 k6 k4 k0 u =
      k10 * (8 * benchmarkZeta ^ 2 * (u - 65321 / 10000) ^ 4 * (10 * u - 65321 / 10000) ^ 2 *
          (5 * u + 65321 / 10000)) +
        k6 * (6 * benchmarkF ^ 2 * benchmarkGamma * (u - 65321 / 10000) ^ 3 *
          (10 * u - 65321 / 10000) ^ 2) +
        k4 * (-24 * benchmarkF ^ 2 * benchmarkZeta ^ 2 * u * (u - 65321 / 10000) ^ 2 *
          (10 * u - 65321 / 10000) * (2 * u + 65321 / 10000)) +
        k0 * (9 * benchmarkF ^ 4 * benchmarkGamma * u * (2 * u + 65321 / 10000) ^ 2) := by
  simp only [uaBench7, eval7]; ring

private lemma benchFs_jumpFn_pos_Icc {a : ℝ}
    (ha : a ∈ Set.Icc (42901 / 10000 - 1 / 20 : ℝ) (42901 / 10000 + 1 / 20)) :
    0 < jumpFn a benchmarkGamma benchmarkZeta benchmarkF (65321 / 10000) := by
  rw [jumpFn_def]
  refine taylor_quad_pos_Icc (by omega) (natDegree_jumpPolyA0_le ..) ?_ ?_ a ha <;>
    (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def,
      map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
     norm_num)

private lemma no_jump_mid_band_Fs_8 {A₀ F₀ : ℝ}
    (hFs : (65321 / 10000 : ℝ) ≤ F₀) (hF8 : F₀ < 8) (hA0 : 0 < A₀)
    (hw1 : 1 / 3 ≤ benchmarkGamma * A₀ ^ 3 / F₀) (hw2 : benchmarkGamma * A₀ ^ 3 < F₀) :
    0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  set γ := benchmarkGamma; set ζ := benchmarkZeta; set F := benchmarkF; let Fs : ℝ := 65321 / 10000
  have hγv : γ = 783 / 10000 := benchmarkGamma_def
  have hγ : 0 < γ := by rw [hγv]; norm_num
  have hF0_pos : 0 < F₀ := by linarith
  set t := Real.signedCbrt (F₀ / Fs)
  have ht1 : 1 ≤ t := by
    rw [← Real.signedCbrt_one, show t = Real.signedCbrt (F₀ / Fs) from rfl,
      Real.signedCbrt_le_signedCbrt_iff, one_le_div (by positivity)]; exact hFs
  have ht3 : t ^ 3 = F₀ / Fs := by
    rw [show t = Real.signedCbrt (F₀ / Fs) from rfl, Real.signedCbrt_pow_three]
  have ht2_ub : t ^ 2 ≤ 23 / 20 := by
    by_contra! hgt
    have h1 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
    rw [show (t ^ 2) ^ 3 = (F₀ / Fs) ^ 2 by rw [← ht3]; ring] at h1; norm_num [Fs] at h1; nlinarith
  set a := A₀ / t; have ha_pos : 0 < a := div_pos hA0 (by linarith)
  have hAt : A₀ = t * a := by simp only [a]; field_simp [(by linarith : t ≠ 0)]
  have hF0t : F₀ = t ^ 3 * Fs := by rw [ht3]; field_simp [(by norm_num : Fs ≠ 0)]
  set u := γ * a ^ 3
  have hu2 : 2 ≤ u := by
    have : u = (γ * A₀ ^ 3 / F₀) * Fs := by
      simp only [u, a, div_pow, ht3]; field_simp [hF0_pos.ne', (by norm_num : Fs ≠ 0)]
    nlinarith [hw1]
  have hu_lt : u < Fs := by
    have : u * t ^ 3 = γ * A₀ ^ 3 := by
      simp only [u, a, div_pow]; field_simp [(by linarith : t ≠ 0)]
    rw [hF0t] at hw2; nlinarith [pow_pos (by linarith : 0 < t) 3]
  set P10 := 8 * ζ ^ 2 * (u - Fs) ^ 4 * (10 * u - Fs) ^ 2 * (5 * u + Fs)
  set P6 := 6 * F ^ 2 * γ * (u - Fs) ^ 3 * (10 * u - Fs) ^ 2
  set P4 := -24 * F ^ 2 * ζ ^ 2 * u * (u - Fs) ^ 2 * (10 * u - Fs) * (2 * u + Fs)
  set P0 := 9 * F ^ 4 * γ * u * (2 * u + Fs) ^ 2
  have hP10_nn : 0 ≤ P10 := by positivity
  have hP6_np : P6 ≤ 0 := by
    have : (u - Fs) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (u - Fs), hu_lt.le]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this)
      (sq_nonneg _)
  have hP4_np : P4 ≤ 0 := by
    have h10 : 0 ≤ 10 * u - Fs := by dsimp [Fs]; linarith
    have : 0 ≤ 24 * F ^ 2 * ζ ^ 2 * u * (u - Fs) ^ 2 * (10 * u - Fs) * (2 * u + Fs) := by
      positivity
    linarith
  have hP0_nn : 0 ≤ P0 := by positivity
  have hid_J : jumpFn A₀ γ ζ F F₀ =
      t ^ 11 * (t ^ 10 * P10 + t ^ 6 * a ^ 2 * P6 + t ^ 4 * P4 + a ^ 2 * P0) := by
    rw [hAt, hF0t, jumpFn_eq_factored]; simp only [P10, P6, P4, P0, u]; ring
  have ha_sq_ub : ∀ {b c : ℝ}, u ≤ b → (b / γ) ^ 2 < c ^ 3 → a ^ 2 ≤ c := by
    intro b c hub hbc; have hc : 0 ≤ c := by
      by_contra! hlt; have := Odd.pow_nonpos (by decide : Odd 3) hlt.le
      have := sq_nonneg (b / γ); linarith
    by_contra! hgt; have hp := pow_lt_pow_left₀ hgt hc (by norm_num : 3 ≠ 0)
    have ha6 : (a ^ 2) ^ 3 = (u / γ) ^ 2 := by simp only [u]; field_simp [hγ.ne']
    rw [ha6] at hp
    have := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hub hγ.le) 2; linarith
  have ha_sq_lb : ∀ {b c : ℝ}, b ≤ u → 0 ≤ b → c ^ 3 < (b / γ) ^ 2 → c ≤ a ^ 2 := by
    intro b c hbu hb0 hcb; by_contra! hlt
    have hp := pow_lt_pow_left₀ hlt (sq_nonneg a) (by norm_num : 3 ≠ 0)
    have ha6 : (a ^ 2) ^ 3 = (u / γ) ^ 2 := by simp only [u]; field_simp [hγ.ne']
    rw [ha6] at hp
    have := pow_le_pow_left₀ (div_nonneg hb0 hγ.le) (div_le_div_of_nonneg_right hbu hγ.le) 2
    linarith
  have hdiv_t6 : ∀ ahi2 alo2 : ℝ, a ^ 2 ≤ ahi2 → alo2 ≤ a ^ 2 →
      0 < uaBench7 1 ahi2 1 (8000 / 12167 * alo2) u → 0 < jumpFn A₀ γ ζ F F₀ := by
    intro ahi2 alo2 hhi hlo hua; rw [eval_uaBench7] at hua
    have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1; have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
    have ht6_le : t ^ 6 ≤ 12167 / 8000 :=
      (show t ^ 6 = (t ^ 2) ^ 3 by ring) ▸
        (pow_le_pow_left₀ (sq_nonneg t) ht2_ub 3).trans (by norm_num)
    have hd1 : 0 ≤ t ^ 6 * (t ^ 4 - 1) * P10 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht4)) hP10_nn
    have hd2 : 0 ≤ t ^ 6 * (ahi2 - a ^ 2) * (-P6) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hhi)) (neg_nonneg.mpr hP6_np)
    have hd3 : 0 ≤ t ^ 4 * (t ^ 2 - 1) * (-P4) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht2)) (neg_nonneg.mpr hP4_np)
    have hd4 : 0 ≤ (a ^ 2 - t ^ 6 * (8000 / 12167 * alo2)) * P0 := by
      refine mul_nonneg (sub_nonneg.mpr ?_) hP0_nn
      rcases le_or_gt 0 alo2 with hal | hal
      · calc t ^ 6 * (8000 / 12167 * alo2) ≤ (12167 / 8000) * (8000 / 12167 * a ^ 2) :=
              mul_le_mul ht6_le (mul_le_mul_of_nonneg_left hlo (by norm_num))
                (mul_nonneg (by norm_num) hal) (by norm_num)
          _ = a ^ 2 := by ring
      · have : t ^ 6 * (8000 / 12167 * alo2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hal.le)
        linarith [sq_nonneg a]
    have hid_sub : (t ^ 10 * P10 + t ^ 6 * a ^ 2 * P6 + t ^ 4 * P4 + a ^ 2 * P0) -
          t ^ 6 * (1 * P10 + ahi2 * P6 + 1 * P4 + (8000 / 12167 * alo2) * P0) =
        t ^ 6 * (t ^ 4 - 1) * P10 + t ^ 6 * (ahi2 - a ^ 2) * (-P6) +
          t ^ 4 * (t ^ 2 - 1) * (-P4) + (a ^ 2 - t ^ 6 * (8000 / 12167 * alo2)) * P0 := by ring
    have hpos_t6 : 0 < t ^ 6 * (1 * P10 + ahi2 * P6 + 1 * P4 + (8000 / 12167 * alo2) * P0) :=
      mul_pos (by positivity) (by dsimp only [P10, P6, P4, P0, Fs]; exact hua)
    rw [hid_J]
    exact mul_pos (pow_pos (by linarith only [ht1]) 11)
      (by linarith only [hid_sub, hd1, hd2, hd3, hd4, hpos_t6])
  by_cases hu6 : u ≤ 6
  · refine hdiv_t6 (181 / 10) 0 (ha_sq_ub hu6 (by rw [hγv]; norm_num)) (sq_nonneg a) ?_
    rw [mul_zero, uaBench7]
    refine (if h1 : u ≤ 43 / 10 then eval7_pos_Icc ?_ u ⟨hu2, h1⟩
      else if h2 : u ≤ 26 / 5 then eval7_pos_Icc ?_ u ⟨(not_le.mp h1).le, h2⟩
      else eval7_quad_pos_Icc ?_ ?_ u ⟨(not_le.mp h2).le, hu6⟩) <;>
      (dsimp only; rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
       try simp only [eval7]
       norm_num)
  · push Not at hu6
    by_cases hu127 : 127 / 20 ≤ u
    · refine hdiv_t6 (191 / 10) (187 / 10) (ha_sq_ub hu_lt.le (by rw [hγv]; norm_num [Fs]))
        (ha_sq_lb hu127 (by norm_num) (by rw [hγv]; norm_num)) ?_
      rw [uaBench7]; refine eval7_pos_Icc ?_ u ⟨hu127, hu_lt.le⟩
      dsimp only; rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
      simp only [eval7, Fs]; norm_num
    · push Not at hu127
      have hhi : a ^ 2 ≤ 188 / 10 := ha_sq_ub hu127.le (by rw [hγv]; norm_num)
      have hlo : 18 ≤ a ^ 2 := ha_sq_lb hu6.le (by norm_num) (by rw [hγv]; norm_num)
      have ha_mem : a ∈ Set.Icc (42901 / 10000 - 1 / 20 : ℝ) (42901 / 10000 + 1 / 20) := by
        have ha3 : a ^ 3 = u / γ := by simp only [u]; field_simp [hγ.ne']
        rw [hγv] at ha3
        have h1 : (42901 / 10000 - 1 / 20 : ℝ) ^ 3 < a ^ 3 := by rw [ha3]; linarith
        have h2 : a ^ 3 < (42901 / 10000 + 1 / 20 : ℝ) ^ 3 := by rw [ha3]; linarith
        constructor <;> by_contra! h <;>
          [exact absurd (pow_lt_pow_left₀ h ha_pos.le (by norm_num : 3 ≠ 0)) (not_lt_of_ge h1.le);
           exact absurd (pow_lt_pow_left₀ h (by norm_num) (by norm_num : 3 ≠ 0))
             (not_lt_of_ge h2.le)]
      have hd0 : 0 < jumpFn a γ ζ F Fs := benchFs_jumpFn_pos_Icc ha_mem
      have hd3_pos : 0 < uaBench7 10 (188 / 10) 0 0 u := by
        rw [uaBench7]; refine eval7_quad_pos_Icc ?_ ?_ u ⟨hu6.le, hu127.le⟩ <;>
          (dsimp only; rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
           try simp only [eval7]
           norm_num)
      have hd2_pos : 0 < uaBench7 10 (3 * (188 / 10)) 1 0 u := by
        rw [uaBench7]
        refine (if h1 : u ≤ 63 / 10 then eval7_quad_pos_Icc ?_ ?_ u ⟨hu6.le, h1⟩
          else eval7_pos_Icc ?_ u ⟨(not_le.mp h1).le, hu127.le⟩) <;>
          (dsimp only; rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
           try simp only [eval7]
           norm_num)
      have hd01_pos : 0 < uaBench7 (7 / 4) (29 / 20 * (188 / 10)) (13 / 10) 18 u := by
        rw [uaBench7]
        refine (if h1 : u ≤ 31 / 5 then eval7_quad_pos_Icc ?_ ?_ u ⟨hu6.le, h1⟩
          else if h2 : u ≤ 63 / 10 then eval7_quad_pos_Icc ?_ ?_ u ⟨(not_le.mp h1).le, h2⟩
          else eval7_pos_Icc ?_ u ⟨(not_le.mp h2).le, hu127.le⟩) <;>
          (dsimp only; rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
           try simp only [eval7]
           norm_num)
      rw [eval_uaBench7] at hd3_pos hd2_pos hd01_pos
      have hd3' : 0 < 10 * P10 + (188 / 10 : ℝ) * P6 := by
        rw [zero_mul, zero_mul, add_zero, add_zero] at hd3_pos
        exact hd3_pos
      have hd2' : 0 < 10 * P10 + 3 * (188 / 10 : ℝ) * P6 + P4 := by
        rw [one_mul, zero_mul, add_zero] at hd2_pos
        exact hd2_pos
      have hd01' : 0 < 7 / 4 * P10 + 29 / 20 * (188 / 10 : ℝ) * P6 + 13 / 10 * P4 + 18 * P0 :=
        hd01_pos
      set s2 := t ^ 2 - 1; have hs2_nn : 0 ≤ s2 := sub_nonneg.mpr (one_le_pow₀ ht1)
      have hs2_ub : s2 ≤ 3 / 20 := by linarith only [ht2_ub]
      have hgap_p6 : 0 ≤ (188 / 10 - a ^ 2) * (-P6) :=
        mul_nonneg (sub_nonneg.mpr hhi) (neg_nonneg.mpr hP6_np)
      have hgap_p0 : 0 ≤ (a ^ 2 - 18) * P0 :=
        mul_nonneg (sub_nonneg.mpr hlo) hP0_nn
      have hd3 : 0 < 10 * P10 + a ^ 2 * P6 := by
        have hid3 : 10 * P10 + a ^ 2 * P6 =
            (10 * P10 + (188 / 10 : ℝ) * P6) + (188 / 10 - a ^ 2) * (-P6) := by ring
        linarith only [hd3', hgap_p6, hid3]
      have hd2 : 0 < 10 * P10 + 3 * a ^ 2 * P6 + P4 := by
        have hid2 : 10 * P10 + 3 * a ^ 2 * P6 + P4 =
            (10 * P10 + 3 * (188 / 10 : ℝ) * P6 + P4) + 3 * ((188 / 10 - a ^ 2) * (-P6)) := by
          ring
        linarith only [hd2', hgap_p6, hid2]
      have hd01 : 0 < 7 / 4 * P10 + 29 / 20 * a ^ 2 * P6 + 13 / 10 * P4 + a ^ 2 * P0 := by
        have hid01 : 7 / 4 * P10 + 29 / 20 * a ^ 2 * P6 + 13 / 10 * P4 + a ^ 2 * P0 =
            (7 / 4 * P10 + 29 / 20 * (188 / 10 : ℝ) * P6 + 13 / 10 * P4 + 18 * P0) +
              29 / 20 * ((188 / 10 - a ^ 2) * (-P6)) + (a ^ 2 - 18) * P0 := by
          ring
        linarith only [hd01', hgap_p6, hgap_p0, hid01]
      have hd0_id : jumpFn a γ ζ F Fs = P10 + a ^ 2 * P6 + P4 + a ^ 2 * P0 := by
        rw [jumpFn_eq_factored]; simp only [P10, P6, P4, P0, u]; ring
      have hid_s2 : t ^ 10 * P10 + t ^ 6 * a ^ 2 * P6 + t ^ 4 * P4 + a ^ 2 * P0 =
          (1 - 20 / 3 * s2) * jumpFn a γ ζ F Fs +
            (20 / 3 * s2) * (7 / 4 * P10 + 29 / 20 * a ^ 2 * P6 + 13 / 10 * P4 + a ^ 2 * P0) +
            s2 ^ 2 * (10 * P10 + 3 * a ^ 2 * P6 + P4) + s2 ^ 3 * (10 * P10 + a ^ 2 * P6) +
            (5 * s2 ^ 4 + s2 ^ 5) * P10 := by rw [hd0_id]; simp only [s2]; ring
      have hconv : 0 < (1 - 20 / 3 * s2) * jumpFn a γ ζ F Fs + (20 / 3 * s2) *
          (7 / 4 * P10 + 29 / 20 * a ^ 2 * P6 + 13 / 10 * P4 + a ^ 2 * P0) := by
        rcases hs2_ub.eq_or_lt with heq | hlt_s2
        · rw [heq]; norm_num; exact hd01
        · have hconv1 : 0 < (1 - 20 / 3 * s2) * jumpFn a γ ζ F Fs :=
            mul_pos (by linarith only [hlt_s2]) hd0
          have hconv2 : 0 ≤ 20 / 3 * s2 *
              (7 / 4 * P10 + 29 / 20 * a ^ 2 * P6 + 13 / 10 * P4 + a ^ 2 * P0) :=
            mul_nonneg (by linarith only [hs2_nn]) hd01.le
          linarith only [hconv1, hconv2]
      rw [hid_J, hid_s2]; refine mul_pos (pow_pos (by linarith only [ht1]) 11) ?_
      have h2 := mul_nonneg (sq_nonneg s2) hd2.le
      have h3 := mul_nonneg (pow_nonneg hs2_nn 3) hd3.le
      have h4 := mul_nonneg (by positivity : 0 ≤ 5 * s2 ^ 4 + s2 ^ 5) hP10_nn
      linarith only [hconv, h2, h3, h4]

/-- Above `F₀ = 65321 / 10000`, `jumpFn A₀ > 0` for all `A₀ ≥ 0`, and no real or physical jump
point exists. -/
theorem benchmark_no_jumps_above_border {F₀ : ℝ} (hF0 : (65321 / 10000 : ℝ) ≤ F₀) :
    (∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀) ∧
      (∀ Ω A₀ : ℝ, ¬ IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀) ∧
      (∀ Ω A₀ A₁ : ℝ,
        ¬ IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith
  have hpos : ∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    intro A₀ hA0
    rcases hA0.eq_or_lt with rfl | hA0_pos
    · rw [jumpFn_eq_factored, benchmarkZeta_def]; have : 0 < F₀ ^ 7 := pow_pos hF0_pos 7; nlinarith
    · by_cases hlt : benchmarkGamma * A₀ ^ 3 < F₀
      · rcases le_or_gt (benchmarkGamma * A₀ ^ 3 / F₀) (1 / 3) with hw | hw
        · exact no_jump_young_of_w hF0 hA0_pos hlt (Or.inl hw)
        · rcases le_or_gt 8 F₀ with h8 | h8
          · exact no_jump_young_of_w hF0 hA0_pos hlt (Or.inr h8)
          · exact no_jump_mid_band_Fs_8 hF0 h8 hA0_pos hw.le hlt
      · push Not at hlt; have hred := benchmark_jumpFn_ge_reduced (F₀ := F₀) hA0
        have hdamp : 36 * benchmarkZeta ^ 2 * A₀ ≤ 5 * benchmarkGamma * A₀ ^ 3 + F₀ := by
          rw [benchmarkGamma_def, benchmarkZeta_def]; have hA3 : 0 ≤ A₀ ^ 3 := by positivity
          rcases le_or_gt A₀ 1 with _ | ha1
          · linarith
          · have : A₀ ≤ A₀ ^ 3 := by nlinarith
            linarith
        have hcore : 0 < 8 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * A₀ ^ 3 + F₀) -
            144 * benchmarkZeta ^ 4 * A₀ := by
          have hz2 : 0 < benchmarkZeta ^ 2 := by rw [benchmarkZeta_def]; norm_num
          nlinarith [show 144 * benchmarkZeta ^ 4 * A₀ =
            4 * benchmarkZeta ^ 2 * (36 * benchmarkZeta ^ 2 * A₀) by ring,
            show 0 < 4 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * A₀ ^ 3 + F₀) by positivity]
        have h1 : 0 ≤ (8 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * A₀ ^ 3 + F₀) -
            144 * benchmarkZeta ^ 4 * A₀) * (benchmarkGamma * A₀ ^ 3 - F₀) ^ 4 *
            (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 :=
          mul_nonneg (mul_nonneg hcore.le (by positivity)) (sq_nonneg _)
        have h2 : 0 ≤ 6 * benchmarkF ^ 2 * benchmarkGamma * A₀ ^ 2 *
            (benchmarkGamma * A₀ ^ 3 - F₀) ^ 3 * (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity)
            (by nlinarith [sub_nonneg.mpr hlt, sq_nonneg (benchmarkGamma * A₀ ^ 3 - F₀)]))
            (sq_nonneg _)
        have h4 : 0 < 8 * benchmarkF ^ 4 * benchmarkGamma ^ 2 * A₀ ^ 5 *
            (2 * benchmarkGamma * A₀ ^ 3 + F₀) ^ 2 := by rw [benchmarkF_def]; positivity
        linarith
  have hno : ∀ Ω A₀ : ℝ, ¬ IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    intro Ω A₀ hj
    have ha := pos_of_steadyFn_eq_zero hγ hF hF0_pos ((isJumpPoint_iff ..).mp hj).1
    have hJ0 := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0_pos.ne').mp hj).1
    linarith [hpos A₀ ha.le]
  exact ⟨hpos, hno, fun Ω A₀ A₁ hp ↦ hno Ω A₀ hp.isJumpPoint⟩

end Papers.arxiv_2203_05017
