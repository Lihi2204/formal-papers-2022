module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2203_07532.LdaEgf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Generating Functions for Refined Level, Descent, and Ascent Totals (Section 3)

This module formalizes Theorem 3.4 (`\label{tote1}`, `\label{tote2}`, `\label{tote3}`,
`\label{hxye1}`) from Section 3 of Mansour and Shattuck (`arXiv:2203.07532`, lines 345--381):

1. **Refined statistic-total EGFs**: `levelTotalEgf`, `descentTotalEgf`, and `ascentTotalEgf`,
   identified with partial derivatives of `ldaEgf` at $(p, q, r) = (1, 1, 1)$
   (`hasDerivAt_ldaEgf_p`, `hasDerivAt_ldaEgf_q`, `hasDerivAt_ldaEgf_r`).
2. **Closed-form formulas (`\label{tote1}`, `\label{tote2}`, `\label{tote3}`)**:
   `levelTotalEgf_eq`, `descentTotalEgf_eq`, and `ascentTotalEgf_eq` on
   $\{|x| < 1, |xy| < 1, y \ne 1\}$, together with the $y = 1$ specialization
   `levelTotalEgf_one_eq`.
3. **Differential equation and $y \to 1$ limits (`\label{hxye1}`)**:
   `hasDerivAt_levelTotalEgf`, `tendsto_sq_log_div_one_sub`, `tendsto_lin_log_div_one_sub`,
   and `tendsto_levelTotalEgf_one`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset Filter Topology

section RefinedTotalsEgf

private lemma summable_nat_add_one_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])).summable
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun n ↦ by ring

/-- Exponential generating function for the refined level totals on $I_{n,j}$. -/
noncomputable def levelTotalEgf (x y : ℝ) : ℝ :=
  ∑' n : ℕ, levelTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Exponential generating function for the refined descent totals on $I_{n,j}$. -/
noncomputable def descentTotalEgf (x y : ℝ) : ℝ :=
  ∑' n : ℕ, descentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Exponential generating function for the refined ascent totals on $I_{n,j}$. -/
noncomputable def ascentTotalEgf (x y : ℝ) : ℝ :=
  ∑' n : ℕ, ascentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)

private lemma hasDerivAt_ldaEgf_stat
    (stat : ∀ {n : ℕ}, InversionSequence n → ℕ)
    (hstat_le : ∀ {n : ℕ} (ρ : InversionSequence n), stat ρ ≤ n)
    (poly : ℕ → ℝ → ℝ)
    (hpoly : ∀ n y, poly (n + 1) y =
      ∑ ρ : InversionSequence (n + 1), (stat ρ : ℝ) * y ^ lastEntry (Nat.succ_pos n) ρ)
    {x y : ℝ} (hx : |x| < ldaEgfRadius y 1 1 1) :
    HasDerivAt
      (fun z : ℝ ↦ ∑' n : ℕ,
        (∑ ρ : InversionSequence (n + 1), z ^ stat ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (∑' n : ℕ, poly (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)) 1 := by
  let A := |x| * ((1 + |y|) * 4)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have h2A : 2 * A < 1 := by
    have hW : ldaWeightBound y 1 1 1 = (1 + |y|) * 8 := by
      rw [ldaWeightBound_def]; norm_num; ring
    have hmul : ldaWeightBound y 1 1 1 * |x| < 1 := by
      calc ldaWeightBound y 1 1 1 * |x| < ldaWeightBound y 1 1 1 * (ldaWeightBound y 1 1 1)⁻¹ :=
            mul_lt_mul_of_pos_left hx (pos_ldaWeightBound y 1 1 1)
        _ = 1 := mul_inv_cancel₀ (pos_ldaWeightBound y 1 1 1).ne'
    rw [hW] at hmul; dsimp [A]; linarith
  let δ := min (1 / 2) ((1 - 2 * A) / (2 * (A + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  let r₀ := (1 + 2 * A) / 2
  have hr₀0 : 0 ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hu : Summable fun n : ℕ ↦ ((n + 1 : ℝ) * r₀ ^ (n + 1)) := by
    convert (summable_nat_add_one_mul_geom hr₀0 hr₀1).mul_left r₀ using 1
    ext n; rw [pow_succ']; ring
  have hW_ball : ∀ z ∈ Metric.ball (1 : ℝ) δ, ((1 + |y|) * (1 + |z|) * 4) * |x| ≤ r₀ := by
    intro z hz; rw [Metric.mem_ball, Real.dist_eq] at hz
    have hz_abs : |z| ≤ 1 + δ := by
      have := abs_sub_abs_le_abs_sub z 1; simp only [abs_one] at this; linarith
    have hδA : δ * A ≤ (1 - 2 * A) / 2 := by
      calc δ * A ≤ ((1 - 2 * A) / (2 * (A + 1))) * A :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hA0
        _ ≤ ((1 - 2 * A) / (2 * (A + 1))) * (A + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        _ = (1 - 2 * A) / 2 := by field_simp [(by linarith : A + 1 ≠ 0)]
    have hW_eq : ((1 + |y|) * (1 + |z|) * 4) * |x| = (1 + |z|) * A := by dsimp [A]; ring
    rw [hW_eq]; dsimp [r₀]; nlinarith
  have hderiv : ∀ (n : ℕ) (z : ℝ),
      HasDerivAt
        (fun t ↦ (∑ ρ : InversionSequence (n + 1), t ^ stat ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((∑ ρ : InversionSequence (n + 1),
          ((stat ρ : ℝ) * z ^ (stat ρ - 1)) * y ^ lastEntry (Nat.succ_pos n) ρ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ)) z := fun n z ↦ by
    have hs := HasDerivAt.sum (u := Finset.univ) fun ρ _ ↦
      (hasDerivAt_pow (stat ρ) z).mul_const (y ^ lastEntry (Nat.succ_pos n) ρ)
    simpa using (hs.mul_const (x ^ (n + 1))).div_const (((n + 1).factorial : ℝ))
  have hbound : ∀ (n : ℕ) (z : ℝ), z ∈ Metric.ball (1 : ℝ) δ →
      ‖(∑ ρ : InversionSequence (n + 1),
          ((stat ρ : ℝ) * z ^ (stat ρ - 1)) * y ^ lastEntry (Nat.succ_pos n) ρ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ)‖ ≤
        (n + 1 : ℝ) * r₀ ^ (n + 1) := by
    intro n z hz
    have hfact : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfact, div_le_iff₀ hfact]
    have hterm : ∀ ρ : InversionSequence (n + 1),
        |((stat ρ : ℝ) * z ^ (stat ρ - 1)) * y ^ lastEntry (Nat.succ_pos n) ρ| ≤
          (n + 1 : ℝ) * ((1 + |y|) * (1 + |z|) * 4) ^ (n + 1) := by
      intro ρ
      have hy1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      have hz1 : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
      have hs_cast : (stat ρ : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hstat_le ρ
      have hpp : |z ^ (stat ρ - 1)| ≤ (1 + |z|) ^ (n + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg z) (by linarith) _).trans
          (pow_le_pow_right₀ hz1 (by have := hstat_le ρ; omega))
      have hpy : |y ^ lastEntry (Nat.succ_pos n) ρ| ≤ (1 + |y|) ^ (n + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _).trans
          (pow_le_pow_right₀ hy1 (lastEntry_le (Nat.succ_pos n) ρ))
      have hW_ge : (1 + |y|) ^ (n + 1) * (1 + |z|) ^ (n + 1) ≤
          ((1 + |y|) * (1 + |z|) * 4) ^ (n + 1) := by
        rw [mul_pow, mul_pow]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
      have h1 := (mul_le_mul hpp hpy (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
      exact (mul_le_mul hs_cast h1 (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hW_ge (by positivity))
    have hsum_le :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ ↦ hterm ρ)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, InversionSequence.card (n + 1), nsmul_eq_mul])
    have hpow_Wx : (((1 + |y|) * (1 + |z|) * 4) * |x|) ^ (n + 1) ≤ r₀ ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (hW_ball z hz) (n + 1)
    calc |∑ ρ : InversionSequence (n + 1),
            ((stat ρ : ℝ) * z ^ (stat ρ - 1)) * y ^ lastEntry (Nat.succ_pos n) ρ| * |x| ^ (n + 1)
        ≤ (((n + 1).factorial : ℝ) *
            ((n + 1 : ℝ) * ((1 + |y|) * (1 + |z|) * 4) ^ (n + 1))) * |x| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = ((n + 1 : ℝ) * (((1 + |y|) * (1 + |z|) * 4) * |x|) ^ (n + 1)) *
            ((n + 1).factorial : ℝ) := by
          rw [mul_pow ((1 + |y|) * (1 + |z|) * 4) |x|]; ring
      _ ≤ ((n + 1 : ℝ) * r₀ ^ (n + 1)) * ((n + 1).factorial : ℝ) := by gcongr
  have hs0 : Summable fun n : ℕ ↦
      (∑ ρ : InversionSequence (n + 1), (1 : ℝ) ^ stat ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    convert summable_ldaEgf hx using 2 with n; congr 2
    rw [ldaPoly_eq_sum ℝ (Nat.succ_pos n) y 1 1 1]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (1 : ℝ) δ).isPreconnected (fun n z _ ↦ hderiv n z) hbound
    (y₀ := (1 : ℝ)) (Metric.mem_ball_self hδ) hs0 (Metric.mem_ball_self hδ)
  convert htsum using 2; ext n; rw [hpoly n y]; congr 2
  exact Finset.sum_congr rfl fun ρ _ ↦ by simp

theorem hasDerivAt_ldaEgf_p {x y : ℝ} (hx : |x| < ldaEgfRadius y 1 1 1) :
    HasDerivAt (fun p : ℝ ↦ ldaEgf x y p 1 1) (levelTotalEgf x y) 1 := by
  have heq : (fun p : ℝ ↦ ldaEgf x y p 1 1) = fun p : ℝ ↦ ∑' n : ℕ,
      (∑ ρ : InversionSequence (n + 1), p ^ levelCount ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext p; rw [ldaEgf_def]; congr 1; ext n; congr 2
    rw [ldaPoly_eq_sum ℝ (Nat.succ_pos n) y p 1 1]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq]; exact hasDerivAt_ldaEgf_stat levelCount
    (fun {n} ρ ↦ by cases n with | zero => simp | succ m =>
      have := levelCount_add_descentCount_add_ascentCount (Nat.succ_pos m) ρ; omega)
    (levelTotalPoly ℝ) (fun n y ↦ levelTotalPoly_eq_sum ℝ (Nat.succ_pos n) y) hx

theorem hasDerivAt_ldaEgf_q {x y : ℝ} (hx : |x| < ldaEgfRadius y 1 1 1) :
    HasDerivAt (fun q : ℝ ↦ ldaEgf x y 1 q 1) (descentTotalEgf x y) 1 := by
  have heq : (fun q : ℝ ↦ ldaEgf x y 1 q 1) = fun q : ℝ ↦ ∑' n : ℕ,
      (∑ ρ : InversionSequence (n + 1), q ^ descentCount ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext q; rw [ldaEgf_def]; congr 1; ext n; congr 2
    rw [ldaPoly_eq_sum ℝ (Nat.succ_pos n) y 1 q 1]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq]; exact hasDerivAt_ldaEgf_stat descentCount
    (fun {n} ρ ↦ by cases n with | zero => simp | succ m =>
      have := levelCount_add_descentCount_add_ascentCount (Nat.succ_pos m) ρ; omega)
    (descentTotalPoly ℝ) (fun n y ↦ descentTotalPoly_eq_sum ℝ (Nat.succ_pos n) y) hx

theorem hasDerivAt_ldaEgf_r {x y : ℝ} (hx : |x| < ldaEgfRadius y 1 1 1) :
    HasDerivAt (fun r : ℝ ↦ ldaEgf x y 1 1 r) (ascentTotalEgf x y) 1 := by
  have heq : (fun r : ℝ ↦ ldaEgf x y 1 1 r) = fun r : ℝ ↦ ∑' n : ℕ,
      (∑ ρ : InversionSequence (n + 1), r ^ ascentCount ρ * y ^ lastEntry (Nat.succ_pos n) ρ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext r; rw [ldaEgf_def]; congr 1; ext n; congr 2
    rw [ldaPoly_eq_sum ℝ (Nat.succ_pos n) y 1 1 r]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq]; exact hasDerivAt_ldaEgf_stat ascentCount
    (fun {n} ρ ↦ by cases n with | zero => simp | succ m =>
      have := levelCount_add_descentCount_add_ascentCount (Nat.succ_pos m) ρ; omega)
    (ascentTotalPoly ℝ) (fun n y ↦ ascentTotalPoly_eq_sum ℝ (Nat.succ_pos n) y) hx

private lemma harmonic_nonneg_real (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) :=
  Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma harmonic_le_nat (k : ℕ) : (harmonic k : ℝ) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    push_cast; linarith

private lemma hasSum_harmonic_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * t ^ (n + 1)) (-Real.log (1 - t) / (1 - t)) := by
  have ht1 : t < 1 := (abs_lt.mp ht).2; have h1t : 1 - t ≠ 0 := by linarith
  have hs_H : Summable fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * t ^ (n + 1) := by
    have hu1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |t| ^ (n + 1) := by
      convert (summable_nat_add_one_mul_geom (abs_nonneg t) ht).mul_left |t| using 1
      ext n; rw [pow_succ']; ring
    refine hu1.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg_real _), abs_pow]
    have := harmonic_le_nat (n + 1); push_cast at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  suffices hval : (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1)) =
      -Real.log (1 - t) / (1 - t) by rw [← hval]; exact hs_H.hasSum
  have hsplit := hs_H.tsum_eq_zero_add
  have h1 : (harmonic (0 + 1) : ℝ) * t ^ (0 + 1) = t := by simp
  have hmul : t * (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1)) =
      ∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 2) := by
    rw [← tsum_mul_left]; congr 1; ext n; rw [pow_succ']; ring
  have hs2 : Summable fun n : ℕ ↦ (harmonic (n + 2) : ℝ) * t ^ (n + 2) :=
    (summable_nat_add_iff 1).mpr hs_H
  have hs1 : Summable fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * t ^ (n + 2) :=
    (hs_H.mul_left t).congr fun n ↦ by rw [pow_succ']; ring
  have hdiff : (∑' n : ℕ, (harmonic (n + 2) : ℝ) * t ^ (n + 2)) -
      (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 2)) =
      ∑' n : ℕ, t ^ (n + 2) / ((n : ℝ) + 2) := by
    rw [← hs2.tsum_sub hs1]; congr 1; ext n
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]; push_cast; ring
  have hlog_split := (Real.hasSum_pow_div_log_of_abs_lt_one ht).summable.tsum_eq_zero_add
  rw [(Real.hasSum_pow_div_log_of_abs_lt_one ht).tsum_eq] at hlog_split
  have hlog_shift : (∑' b : ℕ, t ^ (b + 1 + 1) / ((b + 1 : ℕ) + 1 : ℝ)) =
      ∑' n : ℕ, t ^ (n + 2) / ((n : ℝ) + 2) := by congr 1; ext b; push_cast; ring
  rw [eq_div_iff h1t]; have h0 : t ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) = t := by simp
  calc (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1)) * (1 - t)
      = (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1)) -
          t * (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1)) := by ring
    _ = (t + ∑' n : ℕ, (harmonic (n + 2) : ℝ) * t ^ (n + 2)) -
          (∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 2)) := by rw [hmul, hsplit, h1]
    _ = t + ∑' n : ℕ, t ^ (n + 2) / ((n : ℝ) + 2) := by linarith [hdiff]
    _ = -Real.log (1 - t) := by linarith [hlog_split, hlog_shift, h0]

/-- Power series expansion $\frac{1}{2} \ln^2(1 - u) = \sum_{n \ge 0} \frac{H_{n+1}}{n+2} u^{n+2}$
for $|u| < 1$. -/
theorem hasSum_half_sq_log_one_sub {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * u ^ (n + 2))
      ((Real.log (1 - u)) ^ 2 / 2) := by
  have hs_term : ∀ t : ℝ, |t| < 1 →
      Summable fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * t ^ (n + 2) := by
    intro t ht
    refine (summable_geometric_of_lt_one (abs_nonneg t) ht).of_norm_bounded fun n ↦ ?_
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (harmonic (n + 1) : ℝ) ≤ (n : ℝ) + 2 := by
      have := harmonic_le_nat (n + 1); push_cast at this; linarith
    have hdiv : (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn2).mpr hle
    have hpow2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    have h2 : |t| ^ n * |t| ^ 2 ≤ |t| ^ n * 1 :=
      mul_le_mul_of_nonneg_left hpow2 (pow_nonneg (abs_nonneg t) n)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (harmonic_nonneg_real _),
      abs_of_pos hn2, abs_pow, pow_add]
    calc (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * (|t| ^ n * |t| ^ 2)
        ≤ 1 * (|t| ^ n * 1) := mul_le_mul hdiv h2 (by positivity) zero_le_one
      _ = |t| ^ n := by ring
  suffices hval : (∑' n : ℕ, (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * u ^ (n + 2)) =
      (Real.log (1 - u)) ^ 2 / 2 by rw [← hval]; exact (hs_term u hu).hasSum
  obtain ⟨r₀, hur₀, hr₀1⟩ := exists_between hu
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (abs_nonneg u) hur₀
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * t ^ (n + 2)
  let G : ℝ → ℝ := fun t ↦ (Real.log (1 - t)) ^ 2 / 2
  have hF_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r₀,
      HasDerivAt F (-Real.log (1 - t) / (1 - t)) t := by
    intro t ht
    have ht_lt : |t| < 1 := lt_trans (by simpa [Real.dist_eq] using ht) hr₀1
    have hu_dom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r₀ ^ (n + 1) := by
      convert (summable_nat_add_one_mul_geom hr₀_pos.le hr₀1).mul_left r₀ using 1
      ext n; rw [pow_succ']; ring
    have hd : ∀ (n : ℕ) (z : ℝ),
        HasDerivAt (fun s : ℝ ↦ (harmonic (n + 1) : ℝ) / ((n : ℝ) + 2) * s ^ (n + 2))
          ((harmonic (n + 1) : ℝ) * z ^ (n + 1)) z := fun n z ↦ by
      convert ((hasDerivAt_pow (n + 2) z).const_mul ((harmonic (n + 1) : ℝ) / ((n : ℝ) + 2)))
        using 1
      push_cast; have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hn2]
    have hb : ∀ (n : ℕ) (z : ℝ), z ∈ Metric.ball (0 : ℝ) r₀ →
        ‖(harmonic (n + 1) : ℝ) * z ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * r₀ ^ (n + 1) := by
      intro n z hz; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg_real _), abs_pow]
      exact mul_le_mul (by simpa using harmonic_le_nat (n + 1))
        (pow_le_pow_left₀ (abs_nonneg z) hz.le _) (by positivity) (by positivity)
    rw [← (hasSum_harmonic_pow ht_lt).tsum_eq]
    exact hasDerivAt_tsum_of_isPreconnected hu_dom Metric.isOpen_ball
      (convex_ball (0 : ℝ) r₀).isPreconnected (fun n z _ ↦ hd n z) hb
      (y₀ := (0 : ℝ)) (Metric.mem_ball.mpr (by simpa using hr₀_pos))
      (hs_term 0 (by simp)) ht
  have hG_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r₀,
      HasDerivAt G (-Real.log (1 - t) / (1 - t)) t := by
    intro t ht
    have ht_lt : |t| < 1 := lt_trans (by simpa [Real.dist_eq] using ht) hr₀1
    have ht1 : t < 1 := (abs_lt.mp ht_lt).2; have h1t : 1 - t ≠ 0 := by linarith
    have h1sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((h1sub.log h1t).pow 2).div_const 2 using 1
    field_simp [h1t]; ring
  have heqOn := Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ)
    (convex_ball (0 : ℝ) r₀).isPreconnected
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hF_deriv t ht).hasFDerivAt.fderiv, (hG_deriv t ht).hasFDerivAt.fderiv])
    (Metric.mem_ball_self hr₀_pos) (by simp [F, G])
  exact heqOn (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hur₀))

private lemma hasSum_log_tail {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n : ℝ) + 2)) (-Real.log (1 - u) - u) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hu)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  convert h using 1
  ext n; push_cast; ring

private lemma hasSum_pow_div_mul_sub_one {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ u ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (u + (1 - u) * Real.log (1 - u)) := by
  have hs1 := (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left u
  convert hs1.sub (hasSum_log_tail hu) using 1
  · ext n; have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [pow_succ']; field_simp [hn1, hn2]; ring
  · ring

private lemma hasSum_levelTotalEgf {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasSum (fun n : ℕ ↦ levelTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (x * y + (2 * (x * y - y - 1) * Real.log (1 - x * y) -
        2 * y * (x - 2) * Real.log (1 - x) -
        y * ((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2)) / (2 * (1 - y))) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have ha1 := (hasSum_pow_div_mul_sub_one hx).mul_left y
  have ha2 := hasSum_pow_div_mul_sub_one hxy
  have hb1 := (hasSum_log_tail hx).mul_left y
  have hb2 := (hasSum_log_tail hxy).mul_left y
  have hc1 := (hasSum_half_sq_log_one_sub hx).mul_left y
  have hc2 := (hasSum_half_sq_log_one_sub hxy).mul_left y
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h0 : levelTotalPoly ℝ 1 y = 0 := by rw [levelTotalPoly_eq_sum ℝ zero_lt_one y]; simp
  simp only [Finset.sum_range_one, zero_add, h0, zero_mul, zero_div, sub_zero]
  convert (((ha1.sub ha2).sub (hb1.sub hb2)).add (hc1.sub hc2)).mul_left (1 - y)⁻¹ using 1
  · ext n; rw [levelTotalPoly_eq (by omega : 2 ≤ n + 2) hy]
    have hsub1 : n + 2 - 1 = n + 1 := rfl; have hsub2 : n + 2 - 2 = n := rfl
    rw [hsub1, hsub2, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, mul_pow]
    push_cast
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1y, hfact, hn1, hn2]; ring
  · field_simp [h1y]; ring

private lemma hasSum_ascentTotalEgf {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasSum (fun n : ℕ ↦ ascentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (x * y / (2 * (1 - y)) * ((2 - x) / (1 - x) - x * y ^ 2 / (1 - x * y)) +
        y * (1 - x * y) / (1 - y) ^ 2 * Real.log ((1 - x) / (1 - x * y))) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx_lt : x < 1 := (abs_lt.mp hx).2; have hxy_lt : x * y < 1 := (abs_lt.mp hxy).2
  have ha1 := (hasSum_pow_div_mul_sub_one hx).mul_left (y ^ 2)
  have ha2 := (hasSum_pow_div_mul_sub_one hxy).mul_left y
  have hb := (hasSum_log_tail hxy).mul_left y
  have hc1_geom : HasSum (fun n : ℕ ↦ x ^ (n + 2)) (x ^ 2 / (1 - x)) := by
    convert (hasSum_geometric_of_abs_lt_one hx).mul_left (x ^ 2) using 1
    · ext n; ring
    · ring
  have hc2_geom : HasSum (fun n : ℕ ↦ (x * y) ^ (n + 2)) ((x * y) ^ 2 / (1 - x * y)) := by
    convert (hasSum_geometric_of_abs_lt_one hxy).mul_left ((x * y) ^ 2) using 1
    · ext n; ring
    · ring
  have hd1 := (hasSum_log_tail hx).mul_left y
  have hd2 := (hasSum_log_tail hxy).mul_left y
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h0 : ascentTotalPoly ℝ 1 y = 0 := by rw [ascentTotalPoly_eq_sum ℝ zero_lt_one y]; simp
  simp only [Finset.sum_range_one, zero_add, h0, zero_mul, zero_div, sub_zero]
  convert ((((ha1.sub ha2).mul_left ((1 - y)⁻¹)).sub hb).add
    (((hc1_geom.sub hc2_geom).mul_left (y / 2)).sub (hd1.sub hd2))).mul_left (1 - y)⁻¹ using 1
  · ext n; rw [ascentTotalPoly_eq (by omega : 2 ≤ n + 2) hy]
    have hsub1 : n + 2 - 1 = n + 1 := rfl; have hsub2 : n + 2 - 2 = n := rfl
    rw [hsub1, hsub2, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, mul_pow]
    push_cast
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1y, hfact, hn1, hn2]; ring
  · have h1x : 1 - x ≠ 0 := by linarith
    have h1xy : 1 - x * y ≠ 0 := by linarith
    rw [Real.log_div h1x h1xy]
    field_simp [h1y, h1x, h1xy]; ring

/-- **Theorem 3.4, Equation (`\label{tote1}`)**: refined level totals EGF on $I_{n,j}$. -/
theorem levelTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    levelTotalEgf x y =
      x * y + (2 * (x * y - y - 1) * Real.log (1 - x * y) -
        2 * y * (x - 2) * Real.log (1 - x) -
        y * ((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2)) / (2 * (1 - y)) :=
  (hasSum_levelTotalEgf hy hx hxy).tsum_eq

/-- **Theorem 3.4, Equation (`\label{tote3}`)**: refined ascent totals EGF on $I_{n,j}$. -/
theorem ascentTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    ascentTotalEgf x y =
      x * y / (2 * (1 - y)) * ((2 - x) / (1 - x) - x * y ^ 2 / (1 - x * y)) +
        y * (1 - x * y) / (1 - y) ^ 2 * Real.log ((1 - x) / (1 - x * y)) :=
  (hasSum_ascentTotalEgf hy hx hxy).tsum_eq

/-- **Theorem 3.4, Equation (`\label{tote2}`)**: refined descent totals EGF on $I_{n,j}$. -/
theorem descentTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    descentTotalEgf x y =
      x * y / (2 * (1 - y)) * ((3 * x - 2) / (1 - x) - x * y ^ 2 / (1 - x * y)) +
        ((1 - x * y) * Real.log (1 - x * y) - y * (2 - x - y) * Real.log (1 - x)) /
          (1 - y) ^ 2 +
        y * ((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2) / (2 * (1 - y)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h1y2 : (1 - y) ^ 2 ≠ 0 := pow_ne_zero 2 h1y
  have hx_lt : x < 1 := (abs_lt.mp hx).2; have hxy_lt : x * y < 1 := (abs_lt.mp hxy).2
  have h1x : 1 - x ≠ 0 := by linarith
  have h1xy : 1 - x * y ≠ 0 := by linarith
  have hg1 : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hx).mul_left x
  have hg2 : HasSum (fun n : ℕ ↦ (x * y) ^ (n + 1)) (x * y / (1 - x * y)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hxy).mul_left (x * y)
  have hcomb := ((hg1.sub hg2).sub
    ((Real.hasSum_pow_div_log_of_abs_lt_one hx).sub
      (Real.hasSum_pow_div_log_of_abs_lt_one hxy))).mul_left (y / (1 - y))
  have hterm :
      (fun n : ℕ ↦ y / (1 - y) * ((x ^ (n + 1) - (x * y) ^ (n + 1)) -
        (x ^ (n + 1) / ((n : ℝ) + 1) - (x * y) ^ (n + 1) / ((n : ℝ) + 1)))) =
        fun n : ℕ ↦ (levelTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ) +
          descentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)) +
          ascentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext n
    have hpart := levelTotalPoly_add_descentTotalPoly_add_ascentTotalPoly ℝ (Nat.succ_pos n) y
    have hsub : n + 1 - 1 = n := rfl
    rw [hsub, ldaPoly_one_one_one_of_ne ℝ (Nat.succ_pos n) hy, hsub] at hpart
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc y / (1 - y) * ((x ^ (n + 1) - (x * y) ^ (n + 1)) -
          (x ^ (n + 1) / ((n : ℝ) + 1) - (x * y) ^ (n + 1) / ((n : ℝ) + 1)))
        = ((n : ℝ) * (y * (1 - y ^ (n + 1)) / (1 - y) * (n.factorial : ℝ))) *
            x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast
          field_simp [h1y, hfact, hn1]; ring
      _ = _ := by rw [← hpart]; ring
  have hsL := (hasSum_levelTotalEgf hy hx hxy).summable
  have hsA := (hasSum_ascentTotalEgf hy hx hxy).summable
  have hsD : Summable fun n : ℕ ↦
      descentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have h_all : Summable fun n : ℕ ↦
        (levelTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ) +
          descentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ)) +
          ascentTotalPoly ℝ (n + 1) y * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [← hterm]; exact hcomb.summable
    convert (h_all.sub hsA).sub hsL using 1; ext n; ring
  have hsum_all := hcomb.tsum_eq
  rw [hterm, (hsL.add hsD).tsum_add hsA, hsL.tsum_add hsD, ← levelTotalEgf, ← descentTotalEgf,
    ← ascentTotalEgf, levelTotalEgf_eq hy hx hxy, ascentTotalEgf_eq hy hx hxy,
    Real.log_div (by linarith) (by linarith)] at hsum_all
  calc descentTotalEgf x y
      = y / (1 - y) * (x / (1 - x) - x * y / (1 - x * y) -
          (-Real.log (1 - x) - -Real.log (1 - x * y))) -
          (x * y + (2 * (x * y - y - 1) * Real.log (1 - x * y) -
            2 * y * (x - 2) * Real.log (1 - x) -
            y * ((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2)) / (2 * (1 - y))) -
          (x * y / (2 * (1 - y)) * ((2 - x) / (1 - x) - x * y ^ 2 / (1 - x * y)) +
            y * (1 - x * y) / (1 - y) ^ 2 * (Real.log (1 - x) - Real.log (1 - x * y))) := by
        linarith
    _ = _ := by
        have h1yx : 1 - y * x ≠ 0 := by linarith
        field_simp [h1y, h1y2, h1x, h1xy, h1yx]; ring

/-- Closed form of `levelTotalEgf x 1` for `|x| < 1`. -/
theorem levelTotalEgf_one_eq {x : ℝ} (hx : |x| < 1) :
    levelTotalEgf x 1 = -(x + Real.log (1 - x)) / (1 - x) := by
  have hx1 : x < 1 := (abs_lt.mp hx).2; have h1x : 1 - x ≠ 0 := by linarith
  have hg : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hx).mul_left x
  have hterm : (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * x ^ (n + 1) - x ^ (n + 1)) =
      fun n : ℕ ↦ levelTotalPoly ℝ (n + 1) 1 * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext n; rw [levelTotalPoly_eq_sum ℝ (Nat.succ_pos n) 1]; simp only [one_pow, mul_one]
    have htot : (∑ ρ : InversionSequence (n + 1), (levelCount ρ : ℝ)) =
        ((n + 1).factorial : ℝ) * ((harmonic (n + 1) : ℝ) - 1) := by
      exact_mod_cast totalLevelCount_eq (Nat.succ_pos n)
    rw [htot]; have hfact : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp [hfact]
  rw [levelTotalEgf, ← hterm, ((hasSum_harmonic_pow hx).sub hg).tsum_eq]
  field_simp [h1x]; ring

/-- **ODE `\label{hxye1}` (line 363)** for $h(x, y) = \mathrm{levelTotalEgf}(x, y)$ on
`y ≠ 1`, `|x| < 1`, `|x * y| < 1`. -/
theorem hasDerivAt_levelTotalEgf {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun t : ℝ ↦ levelTotalEgf t y)
      (ldaEgf x y 1 1 1 + y / (1 - y) * levelTotalEgf x 1 -
        y ^ 2 / (1 - y) * levelTotalEgf (x * y) 1) x := by
  have hx1 : x < 1 := (abs_lt.mp hx).2; have hxy1 : x * y < 1 := (abs_lt.mp hxy).2
  have h1x : 1 - x ≠ 0 := by linarith
  have h1xy : 1 - x * y ≠ 0 := by linarith
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  let Φ : ℝ → ℝ := fun t ↦
    t * y + (2 * (t * y - y - 1) * Real.log (1 - t * y) -
      2 * y * (t - 2) * Real.log (1 - t) -
      y * ((Real.log (1 - t * y)) ^ 2 - (Real.log (1 - t)) ^ 2)) / (2 * (1 - y))
  have hev : (fun t ↦ levelTotalEgf t y) =ᶠ[nhds x] Φ := by
    have hopen : IsOpen {t : ℝ | |t| < 1 ∧ |t * y| < 1} :=
      (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_id.mul continuous_const)) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hx, hxy⟩] with t ⟨ht, hty⟩
    exact levelTotalEgf_eq hy ht hty
  have hd_ty : HasDerivAt (fun t : ℝ ↦ t * y) y x := by simpa using (hasDerivAt_id x).mul_const y
  have hd_1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hd_1ty : HasDerivAt (fun t : ℝ ↦ 1 - t * y) (-y) x := by simpa using hd_ty.const_sub 1
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x := hd_1t.log h1x
  have hd_log2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t * y)) ((-y) / (1 - x * y)) x :=
    hd_1ty.log h1xy
  have hd_num : HasDerivAt
      (fun t : ℝ ↦ 2 * (t * y - y - 1) * Real.log (1 - t * y) -
        2 * y * (t - 2) * Real.log (1 - t) -
        y * ((Real.log (1 - t * y)) ^ 2 - (Real.log (1 - t)) ^ 2))
      ((2 * y * Real.log (1 - x * y) + 2 * (x * y - y - 1) * ((-y) / (1 - x * y))) -
        (2 * y * Real.log (1 - x) + 2 * y * (x - 2) * ((-1) / (1 - x))) -
        y * (2 * Real.log (1 - x * y) * ((-y) / (1 - x * y)) -
          2 * Real.log (1 - x) * ((-1) / (1 - x)))) x := by
    convert ((((hd_ty.sub_const y).sub_const 1).const_mul 2 |>.mul hd_log2).sub
      (((hasDerivAt_id' x).sub_const 2 |>.const_mul (2 * y)).mul hd_log1)).sub
      (((hd_log2.pow 2).sub (hd_log1.pow 2)).const_mul y) using 1
    norm_num
  refine ((hd_ty.add (hd_num.div_const (2 * (1 - y)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ldaEgf_one_one_one hy hx hxy, levelTotalEgf_one_eq hx, levelTotalEgf_one_eq hxy,
    Real.log_div (by linarith) (by linarith)]
  have h1yx : 1 - y * x ≠ 0 := by linarith
  field_simp [h1y, h1x, h1xy, h1yx]; ring

/-- Limit formula (line 366): $\lim_{z \to 1} \frac{\ln^2(1 - xz) - \ln^2(1 - x)}{1 - z} =
\frac{2x\ln(1 - x)}{1 - x}$. -/
theorem tendsto_sq_log_div_one_sub {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun z : ℝ ↦ ((Real.log (1 - x * z)) ^ 2 - (Real.log (1 - x)) ^ 2) / (1 - z))
      (nhdsWithin 1 {1}ᶜ) (nhds (2 * x * Real.log (1 - x) / (1 - x))) := by
  have hx1 : x < 1 := (abs_lt.mp hx).2; have h1x : 1 - x ≠ 0 := by linarith
  have h1xz : HasDerivAt (fun z : ℝ ↦ 1 - x * z) (-x) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul x).const_sub 1
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 - x * z)) ((-x) / (1 - x * 1)) 1 :=
    h1xz.log (by simpa using h1x)
  have hd : HasDerivAt (fun z : ℝ ↦ (Real.log (1 - x * z)) ^ 2)
      (-(2 * x * Real.log (1 - x) / (1 - x))) 1 := by
    convert hlog.pow 2 using 1
    simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [h1x]
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hslope : slope (fun z : ℝ ↦ (Real.log (1 - x * z)) ^ 2) 1 =
      fun z : ℝ ↦ -(((Real.log (1 - x * z)) ^ 2 - (Real.log (1 - x)) ^ 2) / (1 - z)) := by
    ext z; rw [slope_def_field]; simp only [mul_one]
    by_cases hz : z = 1
    · subst hz; simp
    · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp [h1z, hz1]; ring
  rw [hslope] at hd; simpa using hd.neg

/-- Limit formula (line 368): $\lim_{z \to 1} \frac{(1 + z - xz)\ln(1 - xz) -
z(2 - x)\ln(1 - x)}{1 - z} = \ln(1 - x) + \frac{x(2 - x)}{1 - x}$. -/
theorem tendsto_lin_log_div_one_sub {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun z : ℝ ↦ ((1 + z - x * z) * Real.log (1 - x * z) -
        z * (2 - x) * Real.log (1 - x)) / (1 - z))
      (nhdsWithin 1 {1}ᶜ) (nhds (Real.log (1 - x) + x * (2 - x) / (1 - x))) := by
  have hx1 : x < 1 := (abs_lt.mp hx).2; have h1x : 1 - x ≠ 0 := by linarith
  let ψ : ℝ → ℝ := fun z ↦ (1 + z - x * z) * Real.log (1 - x * z) - z * (2 - x) * Real.log (1 - x)
  have hlin1 : HasDerivAt (fun z : ℝ ↦ 1 + z - x * z) (1 - x) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).const_add 1).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul x) using 1
    · ext z; simp
    · ring
  have h1xz : HasDerivAt (fun z : ℝ ↦ 1 - x * z) (-x) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul x).const_sub 1
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 - x * z)) ((-x) / (1 - x * 1)) 1 :=
    h1xz.log (by simpa using h1x)
  have hd : HasDerivAt ψ (-(Real.log (1 - x) + x * (2 - x) / (1 - x))) 1 := by
    convert (hlin1.mul hlog).sub
      (by simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (2 - x)).mul_const (Real.log (1 - x)))
      using 1
    have h1x1 : 1 - x * 1 ≠ 0 := by linarith
    field_simp [h1x, h1x1]; ring
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hslope : slope ψ 1 =
      fun z : ℝ ↦ -(((1 + z - x * z) * Real.log (1 - x * z) -
        z * (2 - x) * Real.log (1 - x)) / (1 - z)) := by
    ext z; rw [slope_def_field]; simp only [ψ]
    have hψ1 : (1 + 1 - x * 1) * Real.log (1 - x * 1) - 1 * (2 - x) * Real.log (1 - x) = 0 := by
      simp only [mul_one]; ring
    rw [hψ1, sub_zero]
    by_cases hz : z = 1
    · subst hz; simp
    · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp [h1z, hz1]; ring
  rw [hslope] at hd; simpa using hd.neg

/-- Continuity limit $\lim_{y \to 1} \mathrm{levelTotalEgf}(x, y) = \mathrm{levelTotalEgf}(x, 1)$
for `|x| < 1`. -/
theorem tendsto_levelTotalEgf_one {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦ levelTotalEgf x y) (nhdsWithin 1 {1}ᶜ) (nhds (levelTotalEgf x 1)) := by
  have hx1 : x < 1 := (abs_lt.mp hx).2; have h1x : 1 - x ≠ 0 := by linarith
  have h_open : {y : ℝ | |x * y| < 1} ∈ nhdsWithin (1 : ℝ) {1}ᶜ :=
    nhdsWithin_le_nhds ((isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id))
      continuous_const).mem_nhds (by simpa using hx))
  have hcongr : (fun y : ℝ ↦
      x * y - ((1 + y - x * y) * Real.log (1 - x * y) -
        y * (2 - x) * Real.log (1 - x)) / (1 - y) -
        y / 2 * (((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2) / (1 - y))) =ᶠ[
          nhdsWithin 1 {1}ᶜ]
      fun y : ℝ ↦ levelTotalEgf x y := by
    filter_upwards [self_mem_nhdsWithin, h_open] with y hy hxy
    rw [levelTotalEgf_eq hy hx hxy]
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy); field_simp [h1y]; ring
  have hlim : Tendsto (fun y : ℝ ↦
      x * y - ((1 + y - x * y) * Real.log (1 - x * y) -
        y * (2 - x) * Real.log (1 - x)) / (1 - y) -
        y / 2 * (((Real.log (1 - x * y)) ^ 2 - (Real.log (1 - x)) ^ 2) / (1 - y)))
      (nhdsWithin 1 {1}ᶜ)
      (nhds (x * 1 - (Real.log (1 - x) + x * (2 - x) / (1 - x)) -
        (1 / 2) * (2 * x * Real.log (1 - x) / (1 - x)))) :=
    (((continuous_const.mul continuous_id).continuousWithinAt.tendsto).sub
      (tendsto_lin_log_div_one_sub hx)).sub
      (((continuous_id.div_const 2).continuousWithinAt.tendsto).mul
        (tendsto_sq_log_div_one_sub hx))
  have hlim' := hlim.congr' hcongr
  convert hlim' using 2
  rw [levelTotalEgf_one_eq hx]; field_simp [h1x]; ring

end RefinedTotalsEgf

end Papers.arxiv_2203_07532
