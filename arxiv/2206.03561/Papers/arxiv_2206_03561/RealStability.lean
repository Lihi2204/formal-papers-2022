module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stability of the Generalized Reciprocal Equation in Non-Zero Real Numbers

This module formalizes Section 3 (`Theorem \ref{theo1}`, `main.tex` lines 159–224) of Idir
Sadani, *"Stability of a new generalized reciprocal type functional equation"*
(`arXiv:2206.03561`), together with forward-iteration counterparts. Non-degenerate real
witnesses and an explicit vanishing-support counterexample documenting the exact uniqueness
hypothesis required on $\mathbb{R}^*$ live in `Papers.arxiv_2206_03561.RealExamples`.

## Main declarations

- `Papers.arxiv_2206_03561.continuousAt_realRatPow_of_nonneg`:
  continuity of $t \mapsto t^{p/l}$ at any $u \ge 0$ for all $l, p \ge 1$.
- `Papers.arxiv_2206_03561.real_stability_general_of_not_four_dvd`,
  `Papers.arxiv_2206_03561.real_stability_general_of_pos`,
  `Papers.arxiv_2206_03561.real_stability_unique_of_ne_zero`,
  `Papers.arxiv_2206_03561.real_stability_forward_of_not_four_dvd`,
  `Papers.arxiv_2206_03561.real_stability_forward_of_pos`:
  generalized Hyers–Ulam stability (`Theorem \ref{theo1}`) and its forward-scaling counterpart on
  $\mathbb{R}^*$ in both the $\neg (4 \mid l)$ and strictly positive regimes, guarded on the
  genuine well-defined domain of $\Lambda(x, y)$ and including the explicit limit formula.
- `Papers.arxiv_2206_03561.counterexample_sec3_theo1_vanishing`
  (in `Papers.arxiv_2206_03561.RealExamples`):
  complete counterexample to unrestricted uniqueness in Section 3 (`Theorem \ref{theo1}`) even
  when $l = 2$ ($\neg (4 \mid 2)$) and $0 < f$: if solutions with zeros are permitted, two
  distinct solutions $g_1 \equiv 0$ and $g_2$ satisfy `IsReciprocalEqReal 2` and the exact series
  bound for a summable control $Q$, while $g_2$ violates $g(3x) = 3^{-2} g(x)$.
- `Papers.arxiv_2206_03561.piecewiseQuadWitness_stability_witness`
  (in `Papers.arxiv_2206_03561.RealExamples`):
  non-vacuous instantiation invoking `real_stability_general_of_not_four_dvd` on
  `piecewiseQuadWitness` to obtain its unique reciprocal limit $1 / x^2$.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`), Section 3:
  - `Theorem \ref{theo1}` (lines 159–170): `real_stability_general_of_not_four_dvd`,
    `real_stability_general_of_pos`, `real_stability_unique_of_ne_zero`,
    `real_stability_forward_of_not_four_dvd`, `real_stability_forward_of_pos`, and
    `counterexample_sec3_theo1_vanishing` (in `Papers.arxiv_2206_03561.RealExamples`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` for details on the domain,
sign, and uniqueness conditions in Section 3 `Theorem \ref{theo1}`.
-/

public section

namespace Papers.arxiv_2206_03561

open Finset Filter Topology

/-! ### Continuity and Iteration Infrastructure -/

/-- Continuity of `t ↦ realRatPow t p l` at any nonnegative real `u ≥ 0` for all
positive integers `l > 0` and `p > 0`. -/
theorem continuousAt_realRatPow_of_nonneg {l p : ℕ} (hl : 0 < l) (hp : 0 < p) {u : ℝ}
    (hu : 0 ≤ u) :
    ContinuousAt (fun t ↦ realRatPow t p l) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · set r : ℝ := (p : ℝ) / (l : ℝ)
    have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hl)
    have h0 : realRatPow 0 p l = 0 := by
      rw [realRatPow_of_nonneg le_rfl]
      exact Real.zero_rpow hr_pos.ne'
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ t : ℝ, ‖realRatPow t p l‖ ≤ |t| ^ r := by
      intro t
      rw [Real.norm_eq_abs]
      by_cases ht : 0 ≤ t
      · rw [realRatPow_of_nonneg ht, abs_of_nonneg ht,
          abs_of_nonneg (Real.rpow_nonneg ht r)]
      · have ht_neg : t < 0 := lt_of_not_ge ht
        have habs : |t| = -t := abs_of_neg ht_neg
        rw [realRatPow_def]
        dsimp only
        rw [ite_eq_right ht]
        split_ifs
        · rw [habs, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht_neg.le) r)]
        · rw [abs_neg, habs, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht_neg.le) r)]
        · rw [abs_zero]
          exact Real.rpow_nonneg (abs_nonneg t) r
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ r) (nhds 0) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 (Real.rpow_pos_of_pos hε r⁻¹)) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]
      calc
        |t| ^ r < (ε ^ r⁻¹) ^ r := Real.rpow_lt_rpow (abs_nonneg t) ht hr_pos
        _ = ε := Real.rpow_inv_rpow hε.le hr_pos.ne'
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend
  · exact continuousAt_realRatPow_of_pos hu_pos p l

/-- Shared uniqueness helper from scaling compatibility `h (u * x) = c⁻¹ * h x` and a summable
majorant `H`. -/
private theorem unique_of_series_bound (u : ℝˣ) {c : ℝ} (hc : c ≠ 0) (f g g' : ℝˣ → ℝ)
    (H : ℕ → ℝˣ → ℝ) (hH_sum : ∀ x : ℝˣ, Summable (fun k : ℕ ↦ H k x))
    (hH_scale : ∀ (n k : ℕ) (x : ℝˣ), |c| ^ n * H k (u ^ n * x) = H (n + k) x)
    (hg_scale : ∀ x : ℝˣ, g (u * x) = c⁻¹ * g x)
    (hg'_scale : ∀ x : ℝˣ, g' (u * x) = c⁻¹ * g' x)
    (hg_bound : ∀ x : ℝˣ, |f x - g x| ≤ ∑' k : ℕ, H k x)
    (hg'_bound : ∀ x : ℝˣ, |f x - g' x| ≤ ∑' k : ℕ, H k x) :
    g' = g := by
  have hiter : ∀ (h : ℝˣ → ℝ) (hh : ∀ z : ℝˣ, h (u * z) = c⁻¹ * h z) (n : ℕ) (z : ℝˣ),
      h z = c ^ n * h (u ^ n * z) := by
    intro h hh n z
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      have hu : u ^ (n + 1) * z = u * (u ^ n * z) := by rw [pow_succ', mul_assoc]
      rw [hu, hh (u ^ n * z), pow_succ, mul_assoc (c ^ n) c _, mul_inv_cancel_left₀ hc]
      exact ih z
  ext x
  have hdiff_le : ∀ n : ℕ, |g' x - g x| ≤ 2 * ∑' k : ℕ, H (n + k) x := by
    intro n
    rw [hiter g' hg'_scale n x, hiter g hg_scale n x, ← mul_sub, abs_mul, abs_pow]
    have htri : |g' (u ^ n * x) - g (u ^ n * x)| ≤
        |f (u ^ n * x) - g' (u ^ n * x)| + |f (u ^ n * x) - g (u ^ n * x)| := by
      have hsplit : g' (u ^ n * x) - g (u ^ n * x) =
          -(f (u ^ n * x) - g' (u ^ n * x)) + (f (u ^ n * x) - g (u ^ n * x)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hsum_le : |g' (u ^ n * x) - g (u ^ n * x)| ≤ 2 * ∑' k : ℕ, H k (u ^ n * x) := by
      linarith [hg'_bound (u ^ n * x), hg_bound (u ^ n * x)]
    calc
      |c| ^ n * |g' (u ^ n * x) - g (u ^ n * x)|
          ≤ |c| ^ n * (2 * ∑' k : ℕ, H k (u ^ n * x)) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (abs_nonneg c) n)
      _ = 2 * (|c| ^ n * ∑' k : ℕ, H k (u ^ n * x)) := by ring
      _ = 2 * ∑' k : ℕ, (|c| ^ n * H k (u ^ n * x)) := by rw [← tsum_mul_left]
      _ = 2 * ∑' k : ℕ, H (n + k) x := by congr 1; exact tsum_congr fun k ↦ hH_scale n k x
  have htail : Tendsto (fun n : ℕ ↦ 2 * ∑' k : ℕ, H (n + k) x) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ 2 * ∑' k : ℕ, H (n + k) x) =
        fun n : ℕ ↦ 2 * ((∑' k : ℕ, H k x) - ∑ k ∈ Finset.range n, H k x) := by
      ext n
      have hadd := (hH_sum x).sum_add_tsum_nat_add n
      simp only [add_comm _ n] at hadd
      congr 1
      linarith
    have hsub : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, H k x) - ∑ k ∈ Finset.range n, H k x)
        atTop (nhds ((∑' k : ℕ, H k x) - ∑' k : ℕ, H k x)) :=
      tendsto_const_nhds.sub (hH_sum x).hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    rw [heq]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hsub
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htail (Eventually.of_forall hdiff_le)))

/-- Abstract real iteration, series bound, and uniqueness engine shared across backward and
forward stability theorems on `ℝˣ`. -/
private theorem real_iter_limit (u : ℝˣ) {c : ℝ} (hc : c ≠ 0) (f : ℝˣ → ℝ) (H : ℕ → ℝˣ → ℝ)
    (hH_sum : ∀ x : ℝˣ, Summable (fun k : ℕ ↦ H k x))
    (hH_scale : ∀ (n k : ℕ) (x : ℝˣ), |c| ^ n * H k (u ^ n * x) = H (n + k) x)
    (hstep : ∀ (m : ℕ) (x : ℝˣ),
      |c ^ m * f (u ^ m * x) - c ^ (m + 1) * f (u ^ (m + 1) * x)| ≤ H m x) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦ c ^ m * f (u ^ m * x)) atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, g (u * x) = c⁻¹ * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' k : ℕ, H k x) ∧
      (∀ g' : ℝˣ → ℝ,
        (∀ x : ℝˣ, g' (u * x) = c⁻¹ * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' k : ℕ, H k x) →
        g' = g) := by
  let s : ℕ → ℝˣ → ℝ := fun m x ↦ c ^ m * f (u ^ m * x)
  have hdiff_fin : ∀ (m d : ℕ) (x : ℝˣ),
      |s m x - s (m + d) x| ≤ ∑ j ∈ Finset.range d, H (m + j) x := by
    intro m d x
    induction d with
    | zero => simp [s]
    | succ d ih =>
      have hsplit : s m x - s (m + (d + 1)) x =
          (s m x - s (m + d) x) + (s (m + d) x - s (m + d + 1) x) := by rw [← add_assoc]; ring
      rw [hsplit, Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add ih (hstep (m + d) x))
  have hcauchy : ∀ x : ℝˣ, CauchySeq (fun m : ℕ ↦ s m x) := by
    intro x
    have hS : CauchySeq (fun n : ℕ ↦ ∑ j ∈ Finset.range n, H j x) :=
      (hH_sum x).hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hS ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hS ε hε
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [dist_comm]
      exact this q hq p hp (le_of_not_ge hpq)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    rw [Real.dist_eq]
    have hsum_eq : ∑ j ∈ Finset.range d, H (p + j) x =
        (∑ j ∈ Finset.range (p + d), H j x) - ∑ j ∈ Finset.range p, H j x := by
      linarith [Finset.sum_range_add (fun j ↦ H j x) p d]
    have hdist := hN (p + d) (by omega) p hp
    rw [Real.dist_eq] at hdist
    exact (hdiff_fin p d x).trans_lt (hsum_eq ▸ (le_abs_self _).trans_lt hdist)
  let g : ℝˣ → ℝ := fun x ↦ Classical.choose (cauchySeq_tendsto_of_complete (hcauchy x))
  have hg_lim : ∀ x : ℝˣ, Tendsto (fun m : ℕ ↦ s m x) atTop (nhds (g x)) :=
    fun x ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy x))
  have hg_scale : ∀ x : ℝˣ, g (u * x) = c⁻¹ * g x := by
    intro x
    have h1 : Tendsto (fun m : ℕ ↦ s (m + 1) x) atTop (nhds (g x)) :=
      (hg_lim x).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ c * s m (u * x)) atTop (nhds (c * g (u * x))) :=
      tendsto_const_nhds.mul (hg_lim (u * x))
    have heq : (fun m : ℕ ↦ s (m + 1) x) = fun m : ℕ ↦ c * s m (u * x) := by
      ext m
      simp only [s, pow_succ', mul_assoc, mul_left_comm u (u ^ m) x]
    rw [heq] at h1
    have hgc : c * g (u * x) = g x := tendsto_nhds_unique h2 h1
    rw [← hgc, inv_mul_cancel_left₀ hc]
  have hg_bound : ∀ x : ℝˣ, |f x - g x| ≤ ∑' k : ℕ, H k x := by
    intro x
    have hle : ∀ d : ℕ, |f x - s d x| ≤ ∑ j ∈ Finset.range d, H j x := fun d ↦ by
      have hs0 : s 0 x = f x := by simp [s]
      simpa only [hs0, zero_add] using hdiff_fin 0 d x
    exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hg_lim x)).abs)
      (hH_sum x).hasSum.tendsto_sum_nat (Eventually.of_forall hle)
  exact ⟨g, hg_lim, hg_scale, hg_bound, fun g' hg'_scale hg'_bound ↦
    unique_of_series_bound u hc f g g' H hH_sum hH_scale hg_scale hg'_scale hg_bound hg'_bound⟩

/-- Non-vanishing of `realRatPow u 2 l` when `u ≠ 0` and either `¬ 4 ∣ l` or `0 < u`. -/
private theorem realRatPow_two_ne_zero {l : ℕ} {u : ℝ} (hu : u ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ 0 < u) :
    realRatPow u 2 l ≠ 0 := by
  by_cases hupos : 0 < u
  · rw [realRatPow_of_pos hupos]
    exact (Real.rpow_pos_of_pos hupos _).ne'
  · have huneg : u < 0 := lt_of_le_of_ne (le_of_not_gt hupos) hu
    have h4 : ¬ 4 ∣ l := hdom.resolve_right hupos
    have hodd : Odd (l / Nat.gcd 2 l) := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      have hdvd : Nat.gcd 2 l * (l / Nat.gcd 2 l) = l :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 l)
      have h2l : 2 ∣ l := ⟨Nat.gcd 2 l * k, by nlinarith⟩
      obtain ⟨g0, hg0⟩ := Nat.dvd_gcd dvd_rfl h2l
      exact h4 ⟨g0 * k, by nlinarith⟩
    rw [realRatPow_def]
    dsimp only
    rw [ite_eq_right (not_le.mpr huneg), ite_eq_left hodd]
    have hrpos : 0 < (-u) ^ ((2 : ℝ) / (l : ℝ)) :=
      Real.rpow_pos_of_pos (neg_pos.mpr huneg) _
    split_ifs
    · exact hrpos.ne'
    · exact (neg_lt_zero.mpr hrpos).ne

/-- Positive scaling of `realRatPow`. -/
private theorem realRatPow_pos_mul {c : ℝ} (hc : 0 < c) (u : ℝ) (p q : ℕ) :
    realRatPow (c * u) p q = c ^ ((p : ℝ) / (q : ℝ)) * realRatPow u p q := by
  rw [realRatPow_def, realRatPow_def]
  dsimp only
  have hcu : 0 ≤ c * u ↔ 0 ≤ u := mul_nonneg_iff_of_pos_left hc
  by_cases hu : 0 ≤ u
  · have hcu' : 0 ≤ c * u := hcu.mpr hu
    rw [ite_eq_left hcu', ite_eq_left hu, Real.mul_rpow hc.le hu]
  · have hcu' : ¬ 0 ≤ c * u := fun h ↦ hu (hcu.mp h)
    rw [ite_eq_right hcu', ite_eq_right hu]
    split_ifs
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
      ring
    · ring

/-- Non-vanishing of the diagonal denominator `4 * (f z)^(2/l) - (f z)^(2/l)`. -/
private theorem diag_den_ne_zero {l : ℕ} (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x) (z : ℝˣ) :
    4 * realRatPow (f z) 2 l - realRatPow (f z) 2 l ≠ 0 := by
  have h3 : 4 * realRatPow (f z) 2 l - realRatPow (f z) 2 l = 3 * realRatPow (f z) 2 l := by
    ring
  rw [h3]
  exact mul_ne_zero (by norm_num)
    (realRatPow_two_ne_zero (hf_ne z) (hdom.imp id fun hpx ↦ hpx z))

private theorem scale_two_mul_add_ne_zero (w x y : ℝˣ) (h : 2 * (x : ℝ) + (y : ℝ) ≠ 0) :
    2 * ((w * x : ℝˣ) : ℝ) + ((w * y : ℝˣ) : ℝ) ≠ 0 := by
  have heq : 2 * ((w * x : ℝˣ) : ℝ) + ((w * y : ℝˣ) : ℝ) =
      (w : ℝ) * (2 * (x : ℝ) + (y : ℝ)) := by
    simp only [Units.val_mul]
    ring
  rw [heq]
  exact mul_ne_zero w.ne_zero h

private theorem scale_two_mul_sub_ne_zero (w x y : ℝˣ) (h : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    2 * ((w * x : ℝˣ) : ℝ) - ((w * y : ℝˣ) : ℝ) ≠ 0 := by
  have heq : 2 * ((w * x : ℝˣ) : ℝ) - ((w * y : ℝˣ) : ℝ) =
      (w : ℝ) * (2 * (x : ℝ) - (y : ℝ)) := by
    simp only [Units.val_mul]
    ring
  rw [heq]
  exact mul_ne_zero w.ne_zero h

/-- Eventual non-vanishing of `4 * f(w_m y)^(2/l) - f(w_m x)^(2/l)` when `c_m * f(w_m z) → g z`
with `c_m > 0` and `4 * g(y)^(2/l) - g(x)^(2/l) ≠ 0`. -/
private theorem eventually_den_ne_zero_of_tendsto {l : ℕ} (hl : 0 < l)
    (c : ℕ → ℝ) (hc_pos : ∀ m : ℕ, 0 < c m) (w : ℕ → ℝˣ)
    (f g : ℝˣ → ℝ)
    (hdom : ¬ 4 ∣ l ∨ ∀ z : ℝˣ, 0 ≤ g z)
    (hs_lim : ∀ z : ℝˣ, Tendsto (fun m : ℕ ↦ c m * f (w m * z)) atTop (nhds (g z)))
    {x y : ℝˣ} (hden : 4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l ≠ 0) :
    ∀ᶠ m : ℕ in atTop,
      4 * realRatPow (f (w m * y)) 2 l - realRatPow (f (w m * x)) 2 l ≠ 0 := by
  have hpow_lim : ∀ z : ℝˣ,
      Tendsto (fun m : ℕ ↦ realRatPow (c m * f (w m * z)) 2 l) atTop
        (nhds (realRatPow (g z) 2 l)) := fun z ↦ by
    rcases hdom with h4 | hg_nonneg
    · exact (continuousAt_realRatPow_of_not_four_dvd hl h4 (Or.inl even_two)
        (g z)).tendsto.comp (hs_lim z)
    · exact (continuousAt_realRatPow_of_nonneg hl (by norm_num)
        (hg_nonneg z)).tendsto.comp (hs_lim z)
  have hden_lim : Tendsto (fun m : ℕ ↦
      4 * realRatPow (c m * f (w m * y)) 2 l - realRatPow (c m * f (w m * x)) 2 l)
      atTop (nhds (4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l)) :=
    (tendsto_const_nhds.mul (hpow_lim y)).sub (hpow_lim x)
  filter_upwards [hden_lim.eventually_ne hden] with m hm
  rw [realRatPow_pos_mul (hc_pos m), realRatPow_pos_mul (hc_pos m)] at hm
  intro h0
  apply hm
  calc
    4 * (c m ^ ((2 : ℝ) / (l : ℝ)) * realRatPow (f (w m * y)) 2 l) -
        c m ^ ((2 : ℝ) / (l : ℝ)) * realRatPow (f (w m * x)) 2 l
        = c m ^ ((2 : ℝ) / (l : ℝ)) *
            (4 * realRatPow (f (w m * y)) 2 l - realRatPow (f (w m * x)) 2 l) := by ring
    _ = 0 := by rw [h0, mul_zero]

/-- Every nowhere-zero solution `h : ℝˣ → ℝ` of `IsReciprocalEqReal l h` (with `¬ 4 ∣ l`
or `0 < h`) satisfies `h (u3 * x) = (1 / 3 ^ l) * h x` for all `x : ℝˣ`. -/
private theorem eq0_scale_of_ne_zero {l : ℕ} (hl : 0 < l) (h : ℝˣ → ℝ)
    (hh : IsReciprocalEqReal l h) (hh_ne : ∀ x : ℝˣ, h x ≠ 0)
    (hh_dom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < h x) (x : ℝˣ) :
    h (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * h x := by
  have hp : 2 * (x : ℝ) + (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) + (x : ℝ) = 3 * (x : ℝ) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) x.ne_zero
  have hm : 2 * (x : ℝ) - (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) - (x : ℝ) = (x : ℝ) := by ring
    rw [this]
    exact x.ne_zero
  have h0 := hh x x hp hm (diag_den_ne_zero h hh_ne hh_dom x)
  rcases hh_dom with h4 | hpx
  · rw [diffOpReal_self_of_not_four_dvd hl h4 h x, sub_eq_zero] at h0
    exact h0
  · rw [diffOpReal_self_of_pos hl h (hpx x), sub_eq_zero] at h0
    exact h0

private theorem tendsto_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Passage to the limit in `IsReciprocalEqReal l g`. -/
private theorem diffOpReal_tendsto {l : ℕ} (hl : 0 < l)
    (s : ℕ → ℝˣ → ℝ) (g : ℝˣ → ℝ)
    (hdom : ¬ 4 ∣ l ∨ ∀ z : ℝˣ, 0 ≤ g z)
    (hs_lim : ∀ z : ℝˣ, Tendsto (fun m : ℕ ↦ s m z) atTop (nhds (g z)))
    (hdiff_lim : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l ≠ 0 →
      Tendsto (fun m : ℕ ↦ diffOpReal l (s m) x y) atTop (nhds 0)) :
    IsReciprocalEqReal l g := by
  have hpow_lim : ∀ (z : ℝˣ) {p : ℕ}, Even p ∨ Odd l →
      Tendsto (fun m : ℕ ↦ realRatPow (s m z) p l) atTop (nhds (realRatPow (g z) p l)) := by
    intro z p hpl
    rcases hdom with h4 | hg_nonneg
    · exact (continuousAt_realRatPow_of_not_four_dvd hl h4 hpl (g z)).tendsto.comp (hs_lim z)
    · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · simp [realRatPow_zero_left _ hl]
      · exact (continuousAt_realRatPow_of_nonneg hl hp_pos (hg_nonneg z)).tendsto.comp (hs_lim z)
  rw [isReciprocalEqReal_def]
  intro x y hplus hminus hden
  have heq : (fun m : ℕ ↦ diffOpReal l (s m) x y) = fun m : ℕ ↦
      s m (nzReal (2 * (x : ℝ) + (y : ℝ)) hplus) +
        s m (nzReal (2 * (x : ℝ) - (y : ℝ)) hminus) -
        (2 * s m x * s m y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (s m x) k l * realRatPow (s m y) (l - k) l) /
          (4 * realRatPow (s m y) 2 l - realRatPow (s m x) 2 l) ^ l := by
    ext m
    exact diffOpReal_eq_of_ne l (s m) hplus hminus
  have hsum_lim : Tendsto (fun m : ℕ ↦
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow (s m x) k l * realRatPow (s m y) (l - k) l)
      atTop
      (nhds (∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow (g x) k l * realRatPow (g y) (l - k) l)) := by
    refine tendsto_finset_sum' _ fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hlk : Even (l - k) ∨ Odd l := by
      by_cases hl_even : Even l
      · exact Or.inl ((Nat.even_sub (Nat.lt_succ_iff.mp hk.1)).mpr (iff_of_true hl_even hk.2))
      · exact Or.inr (Nat.not_even_iff_odd.mp hl_even)
    exact ((tendsto_const_nhds.mul (hpow_lim x (Or.inl hk.2))).mul (hpow_lim y hlk))
  have hnum_lim :=
    (((tendsto_const_nhds (x := (2 : ℝ)).mul (hs_lim x)).mul (hs_lim y)).mul hsum_lim)
  have hden_lim : Tendsto (fun m : ℕ ↦
      (4 * realRatPow (s m y) 2 l - realRatPow (s m x) 2 l) ^ l)
      atTop (nhds ((4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l) ^ l)) :=
    ((tendsto_const_nhds.mul (hpow_lim y (Or.inl even_two))).sub
      (hpow_lim x (Or.inl even_two))).pow l
  have hlim : Tendsto (fun m : ℕ ↦ diffOpReal l (s m) x y) atTop (nhds (diffOpReal l g x y)) := by
    rw [heq, diffOpReal_eq_of_ne l g hplus hminus]
    exact ((hs_lim _).add (hs_lim _)).sub (hnum_lim.div hden_lim (pow_ne_zero l hden))
  exact tendsto_nhds_unique hlim (hdiff_lim x y hplus hminus hden)

/-- Shared backward-iteration convergence and series-bound builder. -/
private theorem real_bwd_limit_core {l : ℕ}
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)))
    (f : ℝˣ → ℝ)
    (hdiag : ∀ z : ℝˣ,
      diffOpReal l f z z = f (nzReal 3 (by norm_num) * z) - (1 / (3 : ℝ) ^ l) * f z)
    (hf_den_diag : ∀ z : ℝˣ, 4 * realRatPow (f z) 2 l - realRatPow (f z) 2 l ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (1 / (3 : ℝ) ^ (l * s)) *
          Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
            ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (1 / (3 : ℝ) ^ (l * s)) *
            Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
              ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) →
        g' = g) := by
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set u : ℝˣ := u3⁻¹
  set c : ℝ := 1 / (3 : ℝ) ^ l
  have hc : c ≠ 0 := by positivity
  let H : ℕ → ℝˣ → ℝ := fun k x ↦ (1 / (3 : ℝ) ^ (l * k)) * Q (u ^ (k + 1) * x) (u ^ (k + 1) * x)
  have hH_scale : ∀ (n k : ℕ) (x : ℝˣ), |c| ^ n * H k (u ^ n * x) = H (n + k) x := by
    intro n k x
    simp only [H, c, abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ l)]
    have hu : u ^ (k + 1) * (u ^ n * x) = u ^ (n + k + 1) * x := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    rw [hu, one_div_pow, ← pow_mul, ← mul_assoc, one_div_mul_one_div, ← pow_add, ← mul_add]
  have hstep : ∀ (m : ℕ) (x : ℝˣ),
      |c ^ m * f (u ^ m * x) - c ^ (m + 1) * f (u ^ (m + 1) * x)| ≤ H m x := by
    intro m x
    set z : ℝˣ := u ^ (m + 1) * x
    have hdz := hdiag z
    have huz : u3 * z = u ^ m * x := by
      simp only [z, u, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
    rw [huz] at hdz
    have hmul : c ^ m * f (u ^ m * x) - c ^ (m + 1) * f (u ^ (m + 1) * x) =
        c ^ m * diffOpReal l f z z := by rw [hdz, pow_succ, mul_assoc, mul_sub]
    have hcm_eq : |c ^ m| = 1 / (3 : ℝ) ^ (l * m) := by
      rw [abs_of_nonneg (by positivity), one_div_pow, ← pow_mul]
    have hpz : 2 * (z : ℝ) + (z : ℝ) ≠ 0 := by
      have : 2 * (z : ℝ) + (z : ℝ) = 3 * (z : ℝ) := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) z.ne_zero
    have hmz : 2 * (z : ℝ) - (z : ℝ) ≠ 0 := by
      have : 2 * (z : ℝ) - (z : ℝ) = (z : ℝ) := by ring
      rw [this]
      exact z.ne_zero
    rw [hmul, abs_mul, hcm_eq]
    exact mul_le_mul_of_nonneg_left (hf z z hpz hmz (hf_den_diag z)) (by positivity)
  obtain ⟨g, hg_lim, hg_scale_u, hg_bound, hg_unique⟩ :=
    real_iter_limit u hc f H (fun x ↦ hQ x x) hH_scale hstep
  have hg_lim' : ∀ x : ℝˣ, Tendsto (fun m : ℕ ↦ (1 / (3 : ℝ) ^ (l * m)) * f (u ^ m * x))
      atTop (nhds (g x)) := fun x ↦ by
    simpa only [c, one_div_pow, ← pow_mul] using hg_lim x
  have hg_scale : ∀ x : ℝˣ, g (u3 * x) = c * g x := fun x ↦ by
    have h1 := hg_scale_u (u3 * x)
    simp only [u, ← mul_assoc, inv_mul_cancel, one_mul] at h1
    rw [h1, mul_inv_cancel_left₀ hc]
  refine ⟨g, hg_lim', hg_scale, hg_bound, fun g' hg'_scale hg'_bound ↦
    hg_unique g' (fun x ↦ ?_) hg'_bound⟩
  have h1 := hg'_scale (u * x)
  simp only [u, ← mul_assoc, mul_inv_cancel, one_mul] at h1
  rw [h1, inv_mul_cancel_left₀ hc]

/-- Shared backward-iteration limit `IsReciprocalEqReal` builder. -/
private theorem real_bwd_recip_of_core {l : ℕ} (hl : 0 < l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)))
    (f g : ℝˣ → ℝ)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y)
    (hdom : ¬ 4 ∣ l ∨ ∀ z : ℝˣ, 0 ≤ g z)
    (hg_lim : ∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
      (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
      atTop (nhds (g x))) :
    IsReciprocalEqReal l g := by
  set u : ℝˣ := (nzReal 3 (by norm_num))⁻¹
  let s : ℕ → ℝˣ → ℝ := fun m x ↦ (1 / (3 : ℝ) ^ (l * m)) * f (u ^ m * x)
  have hdiff_lim : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l ≠ 0 →
      Tendsto (fun m : ℕ ↦ diffOpReal l (s m) x y) atTop (nhds 0) := by
    intro x y hplus hminus hden
    have heq_m : ∀ m : ℕ, diffOpReal l (s m) x y =
        (1 / (3 : ℝ) ^ (l * m)) * diffOpReal l f (u ^ m * x) (u ^ m * y) := fun m ↦
      (three_neg_pow_mul_diffOpReal hl f m x y).symm
    have hev_den := eventually_den_ne_zero_of_tendsto hl
      (fun m ↦ 1 / (3 : ℝ) ^ (l * m)) (fun _ ↦ by positivity) (fun m ↦ u ^ m)
      f g hdom hg_lim hden
    have hnorm_le : ∀ᶠ m : ℕ in atTop, ‖diffOpReal l (s m) x y‖ ≤
        (1 / (3 : ℝ) ^ (l * m)) * Q (u ^ m * x) (u ^ m * y) := by
      filter_upwards [hev_den] with m hden_m
      rw [Real.norm_eq_abs, heq_m m, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ (l * m))]
      exact mul_le_mul_of_nonneg_left
        (hf _ _ (scale_two_mul_add_ne_zero (u ^ m) x y hplus)
          (scale_two_mul_sub_ne_zero (u ^ m) x y hminus) hden_m)
        (by positivity)
    have hbound_lim : Tendsto
        (fun m : ℕ ↦ (1 / (3 : ℝ) ^ (l * m)) * Q (u ^ m * x) (u ^ m * y)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (1 / (3 : ℝ) ^ l) * ((1 / (3 : ℝ) ^ (l * m)) *
            Q (u ^ (m + 1) * x) (u ^ (m + 1) * y))) atTop (nhds ((1 / (3 : ℝ) ^ l) * 0)) :=
        tendsto_const_nhds.mul (hQ x y).tendsto_atTop_zero
      rw [mul_zero] at h1
      have heq1 : (fun m : ℕ ↦
          (1 / (3 : ℝ) ^ l) * ((1 / (3 : ℝ) ^ (l * m)) *
            Q (u ^ (m + 1) * x) (u ^ (m + 1) * y))) =
          fun m : ℕ ↦ (1 / (3 : ℝ) ^ (l * (m + 1))) *
            Q (u ^ (m + 1) * x) (u ^ (m + 1) * y) := by
        ext m
        rw [← mul_assoc, one_div_mul_one_div, ← pow_add, mul_add, mul_one, add_comm l (l * m)]
      rw [heq1] at h1
      exact (tendsto_add_atTop_iff_nat 1).mp h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hbound_lim
  exact diffOpReal_tendsto hl s g hdom hg_lim hdiff_lim

/-- Shared forward-iteration convergence, series-bound, and `IsReciprocalEqReal` builder. -/
private theorem real_fwd_limit_core {l : ℕ} (hl : 0 < l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * y)))
    (f : ℝˣ → ℝ)
    (hdiag : ∀ z : ℝˣ,
      diffOpReal l f z z = f (nzReal 3 (by norm_num) * z) - (1 / (3 : ℝ) ^ l) * f z)
    (hf_den_diag : ∀ z : ℝˣ, 4 * realRatPow (f z) 2 l - realRatPow (f z) 2 l ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (3 : ℝ) ^ (l * m) * f (nzReal 3 (by norm_num) ^ m * x))
        atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (3 : ℝ) ^ (l * (s + 1)) *
          Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) ∧
      ((¬ 4 ∣ l ∨ ∀ z : ℝˣ, 0 ≤ g z) → IsReciprocalEqReal l g) ∧
      (∀ g' : ℝˣ → ℝ,
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (3 : ℝ) ^ (l * (s + 1)) *
            Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) →
        g' = g) := by
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set c : ℝ := (3 : ℝ) ^ l
  have hc : c ≠ 0 := by positivity
  let H : ℕ → ℝˣ → ℝ := fun k x ↦ (3 : ℝ) ^ (l * (k + 1)) * Q (u3 ^ k * x) (u3 ^ k * x)
  have hH_scale : ∀ (n k : ℕ) (x : ℝˣ), |c| ^ n * H k (u3 ^ n * x) = H (n + k) x := by
    intro n k x
    simp only [H, c, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ l)]
    have hu : u3 ^ k * (u3 ^ n * x) = u3 ^ (n + k) * x := by
      rw [← mul_assoc, ← pow_add, add_comm k n]
    rw [hu, ← pow_mul, ← mul_assoc, ← pow_add, ← mul_add, add_assoc]
  have hstep : ∀ (m : ℕ) (x : ℝˣ),
      |c ^ m * f (u3 ^ m * x) - c ^ (m + 1) * f (u3 ^ (m + 1) * x)| ≤ H m x := by
    intro m x
    set z : ℝˣ := u3 ^ m * x
    have hdz := hdiag z
    have huz : u3 * z = u3 ^ (m + 1) * x := by simp only [z, pow_succ', mul_assoc]
    rw [huz] at hdz
    have hmul : c ^ m * f (u3 ^ m * x) - c ^ (m + 1) * f (u3 ^ (m + 1) * x) =
        -(3 : ℝ) ^ (l * (m + 1)) * diffOpReal l f z z := by
      rw [hdz]
      simp only [c, z, ← pow_mul, mul_add, mul_one, pow_add]
      have h3ne : (3 : ℝ) ^ (l * m) ≠ 0 := by positivity
      field_simp
      ring
    have hpz : 2 * (z : ℝ) + (z : ℝ) ≠ 0 := by
      have : 2 * (z : ℝ) + (z : ℝ) = 3 * (z : ℝ) := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) z.ne_zero
    have hmz : 2 * (z : ℝ) - (z : ℝ) ≠ 0 := by
      have : 2 * (z : ℝ) - (z : ℝ) = (z : ℝ) := by ring
      rw [this]
      exact z.ne_zero
    rw [hmul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (l * (m + 1)))]
    exact mul_le_mul_of_nonneg_left (hf z z hpz hmz (hf_den_diag z)) (by positivity)
  obtain ⟨g, hg_lim, hg_scale_u, hg_bound, hg_unique⟩ :=
    real_iter_limit u3 hc f H (fun x ↦ hQ x x) hH_scale hstep
  have hg_scale : ∀ x : ℝˣ, g (u3 * x) = (1 / (3 : ℝ) ^ l) * g x := fun x ↦ by
    rw [hg_scale_u x, one_div]
  have hg_lim' : ∀ x : ℝˣ,
      Tendsto (fun m : ℕ ↦ (3 : ℝ) ^ (l * m) * f (u3 ^ m * x)) atTop (nhds (g x)) := fun x ↦ by
    simpa only [c, ← pow_mul] using hg_lim x
  refine ⟨g, hg_lim', hg_scale, hg_bound, fun hdom ↦ ?_,
    fun g' hg'_sc hg'_bnd ↦ hg_unique g' (fun x ↦ by rw [hg'_sc x, one_div]) hg'_bnd⟩
  let s : ℕ → ℝˣ → ℝ := fun m x ↦ (3 : ℝ) ^ (l * m) * f (u3 ^ m * x)
  have hdiff_lim : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (g y) 2 l - realRatPow (g x) 2 l ≠ 0 →
      Tendsto (fun m : ℕ ↦ diffOpReal l (s m) x y) atTop (nhds 0) := by
    intro x y hplus hminus hden
    have heq_m : ∀ m : ℕ, diffOpReal l (s m) x y =
        (3 : ℝ) ^ (l * m) * diffOpReal l f (u3 ^ m * x) (u3 ^ m * y) := fun m ↦
      (three_pow_mul_diffOpReal hl f m x y).symm
    have hev_den := eventually_den_ne_zero_of_tendsto hl
      (fun m ↦ (3 : ℝ) ^ (l * m)) (fun _ ↦ by positivity) (fun m ↦ u3 ^ m)
      f g hdom hg_lim' hden
    have hnorm_le : ∀ᶠ m : ℕ in atTop, ‖diffOpReal l (s m) x y‖ ≤
        (3 : ℝ) ^ (l * m) * Q (u3 ^ m * x) (u3 ^ m * y) := by
      filter_upwards [hev_den] with m hden_m
      rw [Real.norm_eq_abs, heq_m m, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (l * m))]
      exact mul_le_mul_of_nonneg_left
        (hf _ _ (scale_two_mul_add_ne_zero (u3 ^ m) x y hplus)
          (scale_two_mul_sub_ne_zero (u3 ^ m) x y hminus) hden_m)
        (by positivity)
    have hbound_lim : Tendsto
        (fun m : ℕ ↦ (3 : ℝ) ^ (l * m) * Q (u3 ^ m * x) (u3 ^ m * y)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (1 / (3 : ℝ) ^ l) * ((3 : ℝ) ^ (l * (m + 1)) * Q (u3 ^ m * x) (u3 ^ m * y)))
          atTop (nhds ((1 / (3 : ℝ) ^ l) * 0)) :=
        tendsto_const_nhds.mul (hQ x y).tendsto_atTop_zero
      rw [mul_zero] at h1
      have heq1 : (fun m : ℕ ↦
          (1 / (3 : ℝ) ^ l) * ((3 : ℝ) ^ (l * (m + 1)) * Q (u3 ^ m * x) (u3 ^ m * y))) =
          fun m : ℕ ↦ (3 : ℝ) ^ (l * m) * Q (u3 ^ m * x) (u3 ^ m * y) := by
        ext m
        have hpow : (3 : ℝ) ^ (l * (m + 1)) = (3 : ℝ) ^ l * (3 : ℝ) ^ (l * m) := by
          rw [mul_add, mul_one, pow_add]
          ring
        rw [hpow]
        have h3ne : (3 : ℝ) ^ l ≠ 0 := by positivity
        field_simp
      rw [heq1] at h1
      exact h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hbound_lim
  exact diffOpReal_tendsto hl s g hdom hg_lim' hdiff_lim

/-! ### Section 3 Theorem 1 (`\ref{theo1}`) and Forward Stability -/

/-- Any two nowhere-vanishing solutions `g₁, g₂ : ℝˣ → ℝ` of `IsReciprocalEqReal l`
(with `¬ 4 ∣ l` or `0 < gᵢ`) within the backward series bound of `f` coincide. -/
theorem real_stability_unique_of_ne_zero {l : ℕ} (hl : 0 < l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)))
    (f g₁ g₂ : ℝˣ → ℝ)
    (hg₁ : IsReciprocalEqReal l g₁) (hg₁_ne : ∀ x : ℝˣ, g₁ x ≠ 0)
    (hg₂ : IsReciprocalEqReal l g₂) (hg₂_ne : ∀ x : ℝˣ, g₂ x ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ ((∀ x : ℝˣ, 0 < g₁ x) ∧ (∀ x : ℝˣ, 0 < g₂ x)))
    (hg₁_bound : ∀ x : ℝˣ, |f x - g₁ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x))
    (hg₂_bound : ∀ x : ℝˣ, |f x - g₂ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) :
    g₁ = g₂ := by
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set u : ℝˣ := u3⁻¹
  set c : ℝ := 1 / (3 : ℝ) ^ l
  have hc : c ≠ 0 := by positivity
  have hinv_sc : ∀ (h : ℝˣ → ℝ), (∀ x : ℝˣ, h (u3 * x) = c * h x) →
      ∀ x : ℝˣ, h (u * x) = c⁻¹ * h x := fun h hh x ↦ by
    have h1 := hh (u * x)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
    rw [h1, inv_mul_cancel_left₀ hc]
  let H : ℕ → ℝˣ → ℝ := fun k x ↦ (1 / (3 : ℝ) ^ (l * k)) * Q (u ^ (k + 1) * x) (u ^ (k + 1) * x)
  have hH_scale : ∀ (n k : ℕ) (x : ℝˣ), |c| ^ n * H k (u ^ n * x) = H (n + k) x := by
    intro n k x
    simp only [H, c, abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ l)]
    have hu : u ^ (k + 1) * (u ^ n * x) = u ^ (n + k + 1) * x := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    rw [hu, one_div_pow, ← pow_mul, ← mul_assoc, one_div_mul_one_div, ← pow_add, ← mul_add]
  exact unique_of_series_bound u hc f g₂ g₁ H (fun x ↦ hQ x x) hH_scale
    (hinv_sc g₂ (eq0_scale_of_ne_zero hl g₂ hg₂ hg₂_ne (hdom.imp id And.right)))
    (hinv_sc g₁ (eq0_scale_of_ne_zero hl g₁ hg₁ hg₁_ne (hdom.imp id And.left)))
    hg₂_bound hg₁_bound

/-- Hyers–Ulam–Rassias stability of `IsReciprocalEqReal l` for `¬ 4 ∣ l` and nowhere-zero
`f : ℝˣ → ℝ`, producing the unique scaling-compatible reciprocal limit `g(x) =
  lim 3^(-lm) f(x/3^m)`. -/
theorem real_stability_general_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)))
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (1 / (3 : ℝ) ^ (l * s)) *
          Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
            ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (1 / (3 : ℝ) ^ (l * s)) *
            Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
              ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) →
        g' = g) := by
  obtain ⟨g, hg_lim, hg_scale, hg_bound, hg_uniq⟩ :=
    real_bwd_limit_core Q hQ f (diffOpReal_self_of_not_four_dvd hl h4 f)
      (diag_den_ne_zero f hf_ne (Or.inl h4)) hf
  exact ⟨g, hg_lim, real_bwd_recip_of_core hl Q hQ f g hf (Or.inl h4) hg_lim,
    hg_scale, hg_bound, fun g' _ hg'_scale hg'_bound ↦ hg_uniq g' hg'_scale hg'_bound⟩

/-- Hyers–Ulam–Rassias stability of `IsReciprocalEqReal l` for all `l ≥ 1` (including `4 ∣ l`)
when `∀ x : ℝˣ, 0 < f x`. -/
theorem real_stability_general_of_pos {l : ℕ} (hl : 0 < l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)))
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (1 / (3 : ℝ) ^ (l * s)) *
          Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
            ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (1 / (3 : ℝ) ^ (l * s)) *
            Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
              ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (1 / (3 : ℝ) ^ (l * s)) *
            Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
              ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  obtain ⟨g, hg_lim, hg_scale, hg_bound, hg_uniq⟩ :=
    real_bwd_limit_core Q hQ f (fun z ↦ diffOpReal_self_of_pos hl f (hf_pos z))
      (diag_den_ne_zero f (fun x ↦ (hf_pos x).ne') (Or.inr hf_pos)) hf
  have hg_nonneg : ∀ x : ℝˣ, 0 ≤ g x := fun x ↦
    ge_of_tendsto (hg_lim x) (Eventually.of_forall fun m ↦
      mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (l * m)))
        (hf_pos _).le)
  refine ⟨g, hg_lim, hg_nonneg, real_bwd_recip_of_core hl Q hQ f g hf (Or.inr hg_nonneg) hg_lim,
    hg_scale, hg_bound, fun g' _ hg'_sc hg'_bnd ↦ hg_uniq g' hg'_sc hg'_bnd,
    fun g' hg'_rec hg'_bnd hdom' hg'_ne ↦
      hg_uniq g' (eq0_scale_of_ne_zero hl g' hg'_rec hg'_ne hdom') hg'_bnd⟩

/-- Forward-scaling stability on `ℝˣ` (`g(x) = lim_{m→∞} 3^(l*m) * f(3^m * x)`) when `¬ 4 ∣ l`. -/
theorem real_stability_forward_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * y)))
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (3 : ℝ) ^ (l * m) * f (nzReal 3 (by norm_num) ^ m * x))
        atTop (nhds (g x))) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (3 : ℝ) ^ (l * (s + 1)) *
          Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (3 : ℝ) ^ (l * (s + 1)) *
            Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) →
        g' = g) := by
  obtain ⟨g, hg_lim, hg_scale, hg_bound, hg_rec, hg_uniq⟩ :=
    real_fwd_limit_core hl Q hQ f (diffOpReal_self_of_not_four_dvd hl h4 f)
      (diag_den_ne_zero f hf_ne (Or.inl h4)) hf
  exact ⟨g, hg_lim, hg_rec (Or.inl h4), hg_scale, hg_bound,
    fun g' _ hg'_scale hg'_bound ↦ hg_uniq g' hg'_scale hg'_bound⟩

/-- Forward-scaling stability on `ℝˣ` for all `l ≥ 1` (including `4 ∣ l`) when
`∀ x : ℝˣ, 0 < f x`. -/
theorem real_stability_forward_of_pos {l : ℕ} (hl : 0 < l)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * y)))
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (3 : ℝ) ^ (l * m) * f (nzReal 3 (by norm_num) ^ m * x))
        atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ∑' s : ℕ,
        (3 : ℝ) ^ (l * (s + 1)) *
          Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (3 : ℝ) ^ (l * (s + 1)) *
            Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤ ∑' s : ℕ,
          (3 : ℝ) ^ (l * (s + 1)) *
            Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  obtain ⟨g, hg_lim, hg_scale, hg_bound, hg_rec, hg_uniq⟩ :=
    real_fwd_limit_core hl Q hQ f (fun z ↦ diffOpReal_self_of_pos hl f (hf_pos z))
      (diag_den_ne_zero f (fun x ↦ (hf_pos x).ne') (Or.inr hf_pos)) hf
  have hg_nonneg : ∀ x : ℝˣ, 0 ≤ g x := fun x ↦
    ge_of_tendsto (hg_lim x) (Eventually.of_forall fun m ↦
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (l * m)) (hf_pos _).le)
  exact ⟨g, hg_lim, hg_nonneg, hg_rec (Or.inr hg_nonneg), hg_scale, hg_bound,
    fun g' _ hg'_sc hg'_bnd ↦ hg_uniq g' hg'_sc hg'_bnd,
    fun g' hg'_rec hg'_bnd hdom' hg'_ne ↦
      hg_uniq g' (eq0_scale_of_ne_zero hl g' hg'_rec hg'_ne hdom') hg'_bnd⟩

end Papers.arxiv_2206_03561
