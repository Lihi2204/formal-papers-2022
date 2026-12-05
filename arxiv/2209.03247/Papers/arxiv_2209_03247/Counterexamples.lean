module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Some extensions of
   Krasnoselskii's fixed point result for real functions", arXiv:2209.03247,
   https://arxiv.org/abs/2209.03247. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.RealKrasnoselskii

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Counterexamples for Source Discrepancies in arXiv:2209.03247

This module formalizes compiling counterexamples on `ℝ` and `Set.Icc` demonstrating the necessity
of missing or misstated hypotheses in `arXiv:2209.03247v1`. Each example satisfies all remaining
assumptions of the corresponding statement in the manuscript while falsifying the stated
conclusion.

## Main declarations

- `counterexample_krasnoselskii_at_one`: failure of convergence to a fixed point when the step
  parameter $t = 1$ is permitted in Krasnoselskii's iteration $x_{n+1} = t x_n + (1 - t) h(x_n)$.
- `counterexample_hillam_eq_krsequence`: oscillation of $x_{n+1} = t x_n + (1 - t) h(x_n)$ when
  $0 < t \le \frac{1}{1 + L}$ is combined with the unreversed averaging convention.
- `counterexample_real_dichotomy_without_step_bound`: oscillation on $\mathbb{R}$ when $0 < t$ is
  not bounded above by $\frac{1}{1 + L}$.
- `counterexample_real_dichotomy_index_ge_one`: non-monotonicity when the recurrence
  $x_{n+1} = (1 - t) x_n + t h(x_n)$ is only imposed for $n \ge 1$.
- `counterexample_Icc_dichotomy_without_step_bound`: bounded oscillation inside $[a, b]$ when the
  step bound $t \le \frac{1}{1 + L}$ is omitted from the compact-interval dichotomy.
- `counterexample_lower_lipschitz_without_continuity`: convergence to a non-fixed point when
  continuity is omitted and only the one-sided lower-Lipschitz condition is assumed.

## Source correspondence

Anchored to `arXiv:2209.03247v1`:
- Section 1, Definition 1.2 and Theorem 1.1 (Krasnoselskii's theorem):
  `counterexample_krasnoselskii_at_one`
- Section 1, Theorem 1.2, Section 2, Theorem 2.2, and Equation (1):
  `counterexample_hillam_eq_krsequence`
- Section 2, Theorem 2.1 (Equation (7)):
  `counterexample_real_dichotomy_without_step_bound`,
  `counterexample_real_dichotomy_index_ge_one`
- Section 2, Corollary 2.1 (Equation (8)):
  `counterexample_Icc_dichotomy_without_step_bound`
- Section 2, Remark 2.1 (lower-Lipschitz mappings without continuity):
  `counterexample_lower_lipschitz_without_continuity`

## Formalization notes

All six statements above record concrete counterexamples to unamended statements in
`arXiv:2209.03247v1` on `ℝ` and `Set.Icc`, with every remaining local and standing hypothesis
satisfied.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2209_03247

/-- Auxiliary helper: any `ℕ → ℝ` sequence taking values `a` on even indices and `b` on odd
indices with `a ≠ b` has no limit in `ℝ`. -/
private theorem not_tendsto_of_even_odd_ne {x : ℕ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (heven : ∀ k, x (2 * k) = a) (hodd : ∀ k, x (2 * k + 1) = b) :
    ¬ ∃ p, Tendsto x atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hpa : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 p) :=
    (hp.comp h2).congr fun k ↦ heven k
  have hpb : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 p) :=
    (hp.comp h21).congr fun k ↦ hodd k
  exact hab ((tendsto_nhds_unique tendsto_const_nhds hpa).trans
    (tendsto_nhds_unique hpb tendsto_const_nhds))

/-- Counterexample for $t = 1$ in Krasnoselskii's theorem with the convention
$x_{n+1} = t x_n + (1 - t) h(x_n)$: on $A = [-1, 1] \subseteq \mathbb{R}$, $h(x) = -x$ is a
nonexpansive self-map, $t = 1 \in (0, 1]$, and starting from $x_0 = 1 \in A$ gives the constant
sequence $x_n = 1$, which does not converge to a fixed point of $h$. -/
theorem counterexample_krasnoselskii_at_one :
    let A : Set ℝ := Icc (-1) 1
    let h : ℝ → ℝ := fun x ↦ -x
    let t : ℝ := 1
    let x : ℕ → ℝ := Nat.rec 1 fun _ u ↦ t * u + (1 - t) * h u
    IsCompact A ∧ Convex ℝ A ∧ A.Nonempty ∧ MapsTo h A A ∧ IsNonexpansiveOn A h ∧
      t ∈ Ioc (0 : ℝ) 1 ∧ x 0 ∈ A ∧ (∀ n, x (n + 1) = t * x n + (1 - t) * h (x n)) ∧
      ¬ ∃ p, h p = p ∧ Tendsto x atTop (𝓝 p) := by
  intro A h t x
  have hmaps : MapsTo h A A := fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hne : IsNonexpansiveOn A h := by
    intro u _ v _
    dsimp [h]
    rw [show -u - -v = -(u - v) by ring, abs_neg]
  have hx_eq : ∀ n, x n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change t * x n + (1 - t) * h (x n) = 1
      rw [ih]
      norm_num [t, h]
  have htend : Tendsto x atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (hx_eq n).symm
  have hnot : ¬ ∃ p, h p = p ∧ Tendsto x atTop (𝓝 p) := by
    rintro ⟨p, hfp, hp⟩
    have hp1 : p = 1 := tendsto_nhds_unique hp htend
    rw [hp1] at hfp
    norm_num [h] at hfp
  refine ⟨isCompact_Icc, convex_Icc (-1) 1, ⟨0, by norm_num [A]⟩, hmaps, hne,
    ⟨zero_lt_one, le_rfl⟩, ?_, fun _ ↦ rfl, hnot⟩
  change (1 : ℝ) ∈ Icc (-1) 1
  norm_num

/-- Counterexample for Hillam's statement using the unreversed recurrence
$x_{n+1} = t x_n + (1 - t) h(x_n)$ with $0 < t \le \frac{1}{1 + L}$: for $a = -1 < 1 = b$,
$L = 3$, $h(x) = \max(-1, \min(1, -3x))$, $t = 1/4$, and $x_0 = 3/5$, the sequence satisfies
$x_n = (-1)^n (3/5)$, which is neither monotone nor antitone and does not converge. -/
theorem counterexample_hillam_eq_krsequence :
    let a : ℝ := -1
    let b : ℝ := 1
    let L : ℝ≥0 := 3
    let h : ℝ → ℝ := fun x ↦ max (-1) (min 1 (-3 * x))
    let t : ℝ := 1 / 4
    let x : ℕ → ℝ := Nat.rec (3 / 5) fun _ u ↦ t * u + (1 - t) * h u
    a < b ∧ (0 : ℝ) < L ∧ MapsTo h (Icc a b) (Icc a b) ∧ LipschitzOnWith L h (Icc a b) ∧
      0 < t ∧ t ≤ 1 / (1 + (L : ℝ)) ∧ x 0 ∈ Icc a b ∧
      (∀ n, x (n + 1) = t * x n + (1 - t) * h (x n)) ∧
      ¬ Monotone x ∧ ¬ Antitone x ∧ ¬ ∃ p, Tendsto x atTop (𝓝 p) := by
  intro a b L h t x
  have hmaps : MapsTo h (Icc a b) (Icc a b) := fun u _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hlip : LipschitzOnWith L h (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ v _
    rw [Real.dist_eq, Real.dist_eq]
    have hmax : ∀ c p q : ℝ, |max c p - max c q| ≤ |p - q| := fun c p q ↦ by
      have hpq : max c p ≤ max c q + |p - q| := max_le
        (le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _))
        (by linarith [le_max_right c q, le_abs_self (p - q)])
      have hqp : max c q ≤ max c p + |p - q| := max_le
        (le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _))
        (by linarith [le_max_right c p, neg_abs_le (p - q)])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmin : ∀ c p q : ℝ, |min c p - min c q| ≤ |p - q| := fun c p q ↦ by
      have hpq : min c p - |p - q| ≤ min c q := le_min
        (by linarith [min_le_left c p, abs_nonneg (p - q)])
        (by linarith [min_le_right c p, le_abs_self (p - q)])
      have hqp : min c q - |p - q| ≤ min c p := le_min
        (by linarith [min_le_left c q, abs_nonneg (p - q)])
        (by linarith [min_le_right c q, neg_le_abs (p - q)])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |h u - h v| ≤ |min 1 (-3 * u) - min 1 (-3 * v)| := hmax (-1) _ _
    have h2 : |min 1 (-3 * u) - min 1 (-3 * v)| ≤ |(-3 * u) - (-3 * v)| := hmin 1 _ _
    have h3 : |(-3 * u) - (-3 * v)| = (L : ℝ) * |u - v| := by
      rw [show (-3 * u) - (-3 * v) = -3 * (u - v) by ring, abs_mul]
      norm_num [L]
    exact h1.trans (h2.trans h3.le)
  have hx_eq : ∀ n, x n = (-1 : ℝ) ^ n * (3 / 5) := by
    intro n
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      change t * x n + (1 - t) * h (x n) = (-1 : ℝ) ^ (n + 1) * (3 / 5)
      rw [ih]
      rcases neg_one_pow_eq_or ℝ n with hpow | hpow
      · rw [hpow, pow_succ, hpow]
        norm_num [t, h]
      · rw [hpow, pow_succ, hpow]
        norm_num [t, h]
  have hx0 : x 0 = 3 / 5 := by simp [hx_eq 0]
  have hx1 : x 1 = -3 / 5 := by simp [hx_eq 1]; ring
  have hx2 : x 2 = 3 / 5 := by simp [hx_eq 2]
  have hnot_mono : ¬ Monotone x := fun hm ↦ by
    have h01 := hm (by norm_num : (0 : ℕ) ≤ 1)
    linarith
  have hnot_anti : ¬ Antitone x := fun ha ↦ by
    have h12 := ha (by norm_num : (1 : ℕ) ≤ 2)
    linarith
  have heven : ∀ k, x (2 * k) = 3 / 5 := fun k ↦ by
    rw [hx_eq (2 * k), pow_mul, neg_one_sq, one_pow, one_mul]
  have hodd : ∀ k, x (2 * k + 1) = -3 / 5 := fun k ↦ by
    rw [hx_eq (2 * k + 1), pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  have hnot_lim : ¬ ∃ p, Tendsto x atTop (𝓝 p) :=
    not_tendsto_of_even_odd_ne (by norm_num) heven hodd
  refine ⟨by norm_num, by norm_num [L], hmaps, hlip, by norm_num [t], by norm_num [t, L], ?_,
    fun _ ↦ rfl, hnot_mono, hnot_anti, hnot_lim⟩
  rw [hx0]
  norm_num [a, b]

/-- Counterexample for the global dichotomy on $\mathbb{R}$ when $0 < t$ is not bounded above by
$\frac{1}{1 + L}$: for $L = 1$, $h(x) = -x$, $e = 1$, and $t = 1$, the sequence satisfies
$x_n = (-1)^n$, which is neither monotone nor antitone, does not converge, and diverges neither to
$+\infty$ nor to $-\infty$. -/
theorem counterexample_real_dichotomy_without_step_bound :
    let L : ℝ≥0 := 1
    let h : ℝ → ℝ := fun x ↦ -x
    let e : ℝ := 1
    let t : ℝ := 1
    let x : ℕ → ℝ := Nat.rec e fun _ u ↦ (1 - t) * u + t * h u
    (0 : ℝ) < L ∧ LipschitzWith L h ∧ 0 < t ∧ x 0 = e ∧
      (∀ n, x (n + 1) = (1 - t) * x n + t * h (x n)) ∧
      ¬ Monotone x ∧ ¬ Antitone x ∧ (¬ ∃ p, Tendsto x atTop (𝓝 p)) ∧
      ¬ Tendsto x atTop atTop ∧ ¬ Tendsto x atTop atBot := by
  intro L h e t x
  have hlip : LipschitzWith L h := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [h]
    rw [show -u - -v = -(u - v) by ring, abs_neg]
    norm_num [L]
  have hx_eq : ∀ n, x n = (-1 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (1 - t) * x n + t * h (x n) = (-1 : ℝ) ^ (n + 1)
      rw [ih]
      dsimp [t, h]
      rw [pow_succ]
      ring
  have hx0 : x 0 = 1 := by simp [hx_eq 0]
  have hx1 : x 1 = -1 := by simp [hx_eq 1]
  have hx2 : x 2 = 1 := by simp [hx_eq 2]
  have hnot_mono : ¬ Monotone x := fun hm ↦ by
    have h01 := hm (by norm_num : (0 : ℕ) ≤ 1)
    linarith
  have hnot_anti : ¬ Antitone x := fun ha ↦ by
    have h12 := ha (by norm_num : (1 : ℕ) ≤ 2)
    linarith
  have heven : ∀ k, x (2 * k) = 1 := fun k ↦ by
    rw [hx_eq (2 * k), pow_mul, neg_one_sq, one_pow]
  have hodd : ∀ k, x (2 * k + 1) = -1 := fun k ↦ by
    rw [hx_eq (2 * k + 1), pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hnot_lim : ¬ ∃ p, Tendsto x atTop (𝓝 p) :=
    not_tendsto_of_even_odd_ne (by norm_num) heven hodd
  have hnot_top : ¬ Tendsto x atTop atTop := by
    intro htop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htop 2)
    have hle := hN (2 * N) (by omega)
    rw [heven N] at hle
    norm_num at hle
  have hnot_bot : ¬ Tendsto x atTop atBot := by
    intro hbot
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp hbot 0)
    have hle := hN (2 * N) (by omega)
    rw [heven N] at hle
    norm_num at hle
  exact ⟨by norm_num [L], hlip, by norm_num [t], rfl, fun _ ↦ rfl,
    hnot_mono, hnot_anti, hnot_lim, hnot_top, hnot_bot⟩

/-- Counterexample for imposing the recurrence $x_{n+1} = (1 - t) x_n + t h(x_n)$ only for
$n \ge 1$: with $L = 1$, constant $h(x) = 2$, $t = 1/2 \le \frac{1}{1 + L}$, $x_0 = 1$, and
$x_1 = 0$, the sequence satisfies $x_2 = 1$, so it is neither monotone nor antitone. -/
theorem counterexample_real_dichotomy_index_ge_one :
    let L : ℝ≥0 := 1
    let h : ℝ → ℝ := fun _ ↦ 2
    let t : ℝ := 1 / 2
    let x : ℕ → ℝ := Nat.rec 1 fun n u ↦ if n = 0 then 0 else (1 - t) * u + t * h u
    (0 : ℝ) < L ∧ LipschitzWith L h ∧ 0 < t ∧ t ≤ 1 / (1 + (L : ℝ)) ∧
      x 0 = 1 ∧ x 1 = 0 ∧ (∀ n ≥ 1, x (n + 1) = (1 - t) * x n + t * h (x n)) ∧
      ¬ Monotone x ∧ ¬ Antitone x := by
  intro L h t x
  have hlip : LipschitzWith L h := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    dsimp [h]
    simp only [dist_self]
    positivity
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hxstep : ∀ n ≥ 1, x (n + 1) = (1 - t) * x n + t * h (x n) := by
    intro n hn
    change (if n = 0 then 0 else (1 - t) * x n + t * h (x n)) = (1 - t) * x n + t * h (x n)
    split_ifs with h0
    · omega
    · rfl
  have hx2 : x 2 = 1 := by
    change x (1 + 1) = 1
    rw [hxstep 1 le_rfl, hx1]
    norm_num [t, h]
  have hnot_mono : ¬ Monotone x := fun hm ↦ by
    have h01 := hm (by norm_num : (0 : ℕ) ≤ 1)
    linarith
  have hnot_anti : ¬ Antitone x := fun ha ↦ by
    have h12 := ha (by norm_num : (1 : ℕ) ≤ 2)
    linarith
  exact ⟨by norm_num [L], hlip, by norm_num [t], by norm_num [t, L],
    hx0, hx1, hxstep, hnot_mono, hnot_anti⟩

/-- Counterexample for the compact-interval dichotomy when the step bound $t \le \frac{1}{1 + L}$
is omitted: for $a = 1 < 3 = b$, $L = 1$, $h(x) = 4 - x$, $e = 1 \in [1, 3]$, and $t = 1$, the
sequence satisfies $x_n = 2 - (-1)^n \in [1, 3]$ for all $n$, yet is neither monotone nor
antitone and does not converge. -/
theorem counterexample_Icc_dichotomy_without_step_bound :
    let a : ℝ := 1
    let b : ℝ := 3
    let L : ℝ≥0 := 1
    let h : ℝ → ℝ := fun x ↦ 4 - x
    let e : ℝ := 1
    let t : ℝ := 1
    let x : ℕ → ℝ := Nat.rec e fun _ u ↦ (1 - t) * u + t * h u
    0 < a ∧ 0 < b ∧ a < b ∧ (0 : ℝ) < L ∧ LipschitzOnWith L h (Icc a b) ∧
      e ∈ Icc a b ∧ 0 < t ∧ x 0 = e ∧
      (∀ n, x (n + 1) = (1 - t) * x n + t * h (x n)) ∧
      (∀ n, x n ∈ Icc a b) ∧ ¬ Monotone x ∧ ¬ Antitone x ∧
      ¬ ∃ p, Tendsto x atTop (𝓝 p) := by
  intro a b L h e t x
  have hlip : LipschitzOnWith L h (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ v _
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [h]
    rw [show (4 - u) - (4 - v) = -(u - v) by ring, abs_neg]
    norm_num [L]
  have hx_eq : ∀ n, x n = 2 - (-1 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num [x, e]
    | succ n ih =>
      change (1 - t) * x n + t * h (x n) = 2 - (-1 : ℝ) ^ (n + 1)
      rw [ih]
      dsimp [t, h]
      rw [pow_succ]
      ring
  have hx_mem : ∀ n, x n ∈ Icc a b := by
    intro n
    rw [hx_eq n]
    rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;> rw [hpow] <;> norm_num [a, b]
  have hx0 : x 0 = 1 := by simp [hx_eq 0]; norm_num
  have hx1 : x 1 = 3 := by simp [hx_eq 1]; norm_num
  have hx2 : x 2 = 1 := by simp [hx_eq 2]; norm_num
  have hnot_mono : ¬ Monotone x := fun hm ↦ by
    have h12 := hm (by norm_num : (1 : ℕ) ≤ 2)
    linarith
  have hnot_anti : ¬ Antitone x := fun ha ↦ by
    have h01 := ha (by norm_num : (0 : ℕ) ≤ 1)
    linarith
  have heven : ∀ k, x (2 * k) = 1 := fun k ↦ by
    rw [hx_eq (2 * k), pow_mul, neg_one_sq, one_pow]
    norm_num
  have hodd : ∀ k, x (2 * k + 1) = 3 := fun k ↦ by
    rw [hx_eq (2 * k + 1), pow_succ, pow_mul, neg_one_sq, one_pow]
    norm_num
  have hnot_lim : ¬ ∃ p, Tendsto x atTop (𝓝 p) :=
    not_tendsto_of_even_odd_ne (by norm_num) heven hodd
  refine ⟨by norm_num [a], by norm_num [b], by norm_num [a, b], by norm_num [L], hlip,
    ⟨by norm_num [a, e], by norm_num [b, e]⟩, by norm_num [t], rfl, fun _ ↦ rfl,
    hx_mem, hnot_mono, hnot_anti, hnot_lim⟩

/-- Counterexample showing that continuity cannot be omitted when replacing the Lipschitz hypothesis
with the one-sided lower-Lipschitz condition `IsLowerLipschitzOn`: on $[0, 2]$, the step map
$h(x) = 1$ for $x < 1$ and $h(x) = 2$ for $x \ge 1$ maps $[0, 2]$ into $[0, 2]$, is $1$-lower
Lipschitz on $[0, 2]$, satisfies $y < h(y)$ on $[0, 2)$, and has $2$ as its unique fixed point in
$[0, 2]$, yet with $t = 1/2$ and $x_0 = 0$ the iterates $x_n = 1 - 2^{-n}$ converge to $1$, which
is not a fixed point of $h$. -/
theorem counterexample_lower_lipschitz_without_continuity :
    let a : ℝ := 0
    let b : ℝ := 2
    let L : ℝ := 1
    let h : ℝ → ℝ := fun x ↦ if x < 1 then 1 else 2
    let t : ℝ := 1 / 2
    let x : ℕ → ℝ := Nat.rec 0 fun _ u ↦ (1 - t) * u + t * h u
    a < b ∧ 0 < L ∧ MapsTo h (Icc a b) (Icc a b) ∧ IsLowerLipschitzOn L (Icc a b) h ∧
      (∀ y ∈ Ico a b, y < h y) ∧ h b = b ∧ (∀ y ∈ Icc a b, h y = y → y = b) ∧
      0 < t ∧ t ≤ 1 / (1 + L) ∧ x 0 ∈ Icc a b ∧
      (∀ n, x (n + 1) = (1 - t) * x n + t * h (x n)) ∧
      ¬ ∃ p, h p = p ∧ Tendsto x atTop (𝓝 p) := by
  intro a b L h t x
  have hmaps : MapsTo h (Icc a b) (Icc a b) := by
    intro u _
    dsimp [h]
    split_ifs <;> norm_num [a, b]
  have hll : IsLowerLipschitzOn L (Icc a b) h := by
    intro u _ v _ hvu
    have hnonneg : 0 ≤ h u - h v := by
      dsimp [h]
      split_ifs with hu hv
      · norm_num
      · exact absurd (hvu.trans hu) hv
      · norm_num
      · norm_num
    have hle : -L * (u - v) ≤ 0 := by
      have : 0 ≤ u - v := sub_nonneg.mpr hvu.le
      nlinarith [show L = 1 from rfl]
    exact hle.trans hnonneg
  have hgt : ∀ y ∈ Ico a b, y < h y := by
    intro y hy
    dsimp [h]
    split_ifs with hy1
    · exact hy1
    · exact hy.2
  have hfb : h b = b := by norm_num [h, b]
  have huniq : ∀ y ∈ Icc a b, h y = y → y = b := by
    intro y _ hy
    dsimp [h] at hy
    split_ifs at hy with hy1
    · linarith
    · exact hy.symm
  have hx_eq : ∀ n, x n = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      change (1 - t) * x n + t * h (x n) = 1 - (1 / 2 : ℝ) ^ (n + 1)
      rw [ih]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have hlt : 1 - (1 / 2 : ℝ) ^ n < 1 := by linarith
      dsimp [h, t]
      split_ifs
      · ring
  have htend1 : Tendsto x atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hpow)
    exact hlim.congr fun n ↦ (hx_eq n).symm
  have hnot : ¬ ∃ p, h p = p ∧ Tendsto x atTop (𝓝 p) := by
    rintro ⟨p, hfp, hp⟩
    have hp1 : p = 1 := tendsto_nhds_unique hp htend1
    rw [hp1] at hfp
    norm_num [h] at hfp
  refine ⟨by norm_num [a, b], by norm_num [L], hmaps, hll, hgt, hfb, huniq,
    by norm_num [t], by norm_num [t, L], ?_, fun _ ↦ rfl, hnot⟩
  change (0 : ℝ) ∈ Icc a b
  norm_num [a, b]

end Papers.arxiv_2209_03247
