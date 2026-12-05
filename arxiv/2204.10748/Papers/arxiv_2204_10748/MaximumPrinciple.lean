/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Local Maximum Principle for Second-Order Difference Inequalities

This module formalizes Section 7 (`\label{locmax}`, `\label{principe}`, `\label{pouet}`) of
Chazottes–Collet–Méléard (arXiv:2204.10748): three-term comparison inequalities, discrete
local maximum and minimum principles for diagonally dominant tridiagonal recurrence
inequalities, monotonicity propagation, and absence of separated local minima.

## Main declarations

* `Papers.«arxiv-2204.10748».lt_max_of_pos_of_add_sub_nonneg`,
  `Papers.«arxiv-2204.10748».min_lt_of_neg_of_add_sub_nonpos`,
  `Papers.«arxiv-2204.10748».le_div_mul_of_antitone_of_add_sub_nonneg`: the three elementary
  comparison bounds.
* `Papers.«arxiv-2204.10748».no_pos_local_max_of_recurrence_nonneg`,
  `Papers.«arxiv-2204.10748».max_attained_on_boundary_of_recurrence_nonneg`,
  `Papers.«arxiv-2204.10748».no_neg_local_min_of_recurrence_nonpos`,
  `Papers.«arxiv-2204.10748».min_attained_on_boundary_of_recurrence_nonpos`: discrete local
  maximum and minimum principles (repaired for negative local minima), together with
  `Papers.«arxiv-2204.10748».exists_pos_local_min_of_recurrence_nonpos` (counterexample to the
  literal "no positive local minima" phrasing).
* `Papers.«arxiv-2204.10748».strictMonoOn_of_recurrence_nonneg`,
  `Papers.«arxiv-2204.10748».strictAntiOn_of_recurrence_nonpos`,
  `Papers.«arxiv-2204.10748».no_two_local_minima_separated_of_recurrence_nonneg`: monotonicity
  propagation and non-existence of separated local minima (repaired with the nonnegativity
  recurrence hypothesis), together with
  `Papers.«arxiv-2204.10748».exists_pos_two_local_minima_separated_of_recurrence_nonpos`
  (counterexample without the nonnegativity recurrence hypothesis).

## Source correspondence

* `\label{locmax}`: `lt_max_of_pos_of_add_sub_nonneg`,
  `min_lt_of_neg_of_add_sub_nonpos`, `le_div_mul_of_antitone_of_add_sub_nonneg`.
* `\label{principe}`: `no_pos_local_max_of_recurrence_nonneg`,
  `max_attained_on_boundary_of_recurrence_nonneg`,
  `no_neg_local_min_of_recurrence_nonpos`,
  `min_attained_on_boundary_of_recurrence_nonpos`.
* `\label{pouet}`: `strictMonoOn_of_recurrence_nonneg`,
  `strictAntiOn_of_recurrence_nonpos`,
  `no_two_local_minima_separated_of_recurrence_nonneg`.

## Formalization notes

* In `\label{principe}`, the second statement writes "no positive local minima" under
  $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \le 0$; as shown by
  `exists_pos_local_min_of_recurrence_nonpos`, positive strict local minima can occur, and
  the true conclusion is no *negative* local minima (`no_neg_local_min_of_recurrence_nonpos`).
* In `\label{pouet}`, the final sentence ("Finally, if $(u_n)$ is a positive sequence then
  there cannot be two local (positive) minima separated by a distance larger than one") omits
  the recurrence inequality $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \ge 0$; as
  shown by `exists_pos_two_local_minima_separated_of_recurrence_nonpos`, it fails without that
  assumption (including under the $\le 0$ inequality).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_10748

section LocMax

/-- If $a, c > 0$, $b > a + c$, $v > 0$, and $a u + c w - b v \ge 0$, then $v < \max\{u, w\}$. -/
theorem lt_max_of_pos_of_add_sub_nonneg {a b c u v w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : a + c < b) (hv : 0 < v) (h : 0 ≤ a * u + c * w - b * v) :
    v < max u w := by
  by_contra hle
  rw [not_lt, max_le_iff] at hle
  have h1 : 0 < (b - a - c) * v := mul_pos (by linarith) hv
  have h2 : a * (u - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hle.1)
  have h3 : c * (w - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hle.2)
  linarith

/-- If $a, c > 0$, $b > a + c$, $v < 0$, and $a u + c w - b v \le 0$, then $\min\{u, w\} < v$. -/
theorem min_lt_of_neg_of_add_sub_nonpos {a b c u v w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : a + c < b) (hv : v < 0) (h : a * u + c * w - b * v ≤ 0) :
    min u w < v := by
  have hpos := lt_max_of_pos_of_add_sub_nonneg ha hc hb (neg_pos.mpr hv) (u := -u) (w := -w)
    (by linarith)
  rw [← neg_lt_neg_iff] at hpos
  simpa only [neg_neg, max_neg_neg] using hpos

/-- If $a, c > 0$, $b > a + c$, $v \ge w$, and $a u + c w - b v \ge 0$, then
$v \le \frac{a}{b - c} u$ (generalizing the $u \ge v \ge w$ hypothesis). -/
theorem le_div_mul_of_antitone_of_add_sub_nonneg {a b c u v w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : a + c < b) (hvw : w ≤ v) (h : 0 ≤ a * u + c * w - b * v) :
    v ≤ a / (b - c) * u := by
  have hbc : 0 < b - c := by linarith [ha, hb]
  have hmul : (b - c) * v ≤ a * u := by
    have hcw : c * w ≤ c * v := mul_le_mul_of_nonneg_left hvw hc.le
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hbc]
  linarith

end LocMax

section Principe

/-- Under $\alpha_n, \alpha_{n-1} > 0$, $\beta_n > \alpha_n + \alpha_{n-1}$, and
$\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \ge 0$ on $[n_1, n_2]$, $(u_n)$ has no
positive local maxima at points $n \in \{n_1, \dots, n_2\}$. -/
theorem no_pos_local_max_of_recurrence_nonneg {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 ≤ α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n)
    {n : ℕ} (hn_lo : n₁ ≤ n) (hn_hi : n ≤ n₂) (hun : 0 < u n) :
    ¬ (u (n - 1) ≤ u n ∧ u (n + 1) ≤ u n) := by
  have hn1_ge : n₁ - 1 ≤ n - 1 := by omega
  have hlt : u n < max (u (n + 1)) (u (n - 1)) :=
    lt_max_of_pos_of_add_sub_nonneg (hα n (by omega) hn_hi) (hα (n - 1) hn1_ge (by omega))
      (hdom n hn_lo hn_hi) hun (hrec n hn_lo hn_hi)
  rintro ⟨h1, h2⟩
  exact hlt.not_ge (max_le h2 h1)

/-- Boundary attainment for nonnegative recurrences: if $u$ satisfies the nonnegative recurrence
on $[n_1, n_2]$ and is positive somewhere on $[n_1, n_2]$, then its maximum value on $[n_1, n_2]$
is attained only at $\{n_1, n_2\}$. -/
theorem max_attained_on_boundary_of_recurrence_nonneg {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    (hn₂ : n₁ + 1 < n₂) {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 ≤ α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n)
    (hpos : ∃ k ∈ Finset.Icc n₁ n₂, 0 < u k) {m : ℕ} (hm : m ∈ Finset.Icc n₁ n₂)
    (hmax : ∀ k ∈ Finset.Icc n₁ n₂, u k ≤ u m) :
    m = n₁ ∨ m = n₂ := by
  rcases hpos with ⟨k₀, hk₀, huk₀⟩
  have hum : 0 < u m := huk₀.trans_le (hmax k₀ hk₀)
  by_contra hne
  rw [not_or] at hne
  rw [Finset.mem_Icc] at hm
  have hm1 : n₁ ≤ m - 1 ∧ m - 1 ≤ n₂ := by omega
  have hm2 : n₁ ≤ m + 1 ∧ m + 1 ≤ n₂ := by omega
  exact no_pos_local_max_of_recurrence_nonneg hn₁ hα hdom hrec hm.1 hm.2 hum
    ⟨hmax (m - 1) (Finset.mem_Icc.mpr hm1), hmax (m + 1) (Finset.mem_Icc.mpr hm2)⟩

/-- Under $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \le 0$ on $[n_1, n_2]$, $(u_n)$
has no negative local minima at points $n \in \{n_1, \dots, n_2\}$. -/
theorem no_neg_local_min_of_recurrence_nonpos {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n ≤ 0)
    {n : ℕ} (hn_lo : n₁ ≤ n) (hn_hi : n ≤ n₂) (hun : u n < 0) :
    ¬ (u n ≤ u (n - 1) ∧ u n ≤ u (n + 1)) := by
  have hn1_ge : n₁ - 1 ≤ n - 1 := by omega
  have hlt : min (u (n + 1)) (u (n - 1)) < u n :=
    min_lt_of_neg_of_add_sub_nonpos (hα n (by omega) hn_hi) (hα (n - 1) hn1_ge (by omega))
      (hdom n hn_lo hn_hi) hun (hrec n hn_lo hn_hi)
  rintro ⟨h1, h2⟩
  exact hlt.not_ge (le_min h2 h1)

/-- Boundary attainment for nonpositive recurrences: if $u$ satisfies the nonpositive recurrence
on $[n_1, n_2]$ and is negative somewhere on $[n_1, n_2]$, then its minimum value on $[n_1, n_2]$
is attained only at $\{n_1, n_2\}$. -/
theorem min_attained_on_boundary_of_recurrence_nonpos {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    (hn₂ : n₁ + 1 < n₂) {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n ≤ 0)
    (hneg : ∃ k ∈ Finset.Icc n₁ n₂, u k < 0) {m : ℕ} (hm : m ∈ Finset.Icc n₁ n₂)
    (hmin : ∀ k ∈ Finset.Icc n₁ n₂, u m ≤ u k) :
    m = n₁ ∨ m = n₂ := by
  rcases hneg with ⟨k₀, hk₀, huk₀⟩
  have hum : u m < 0 := (hmin k₀ hk₀).trans_lt huk₀
  by_contra hne
  rw [not_or] at hne
  rw [Finset.mem_Icc] at hm
  have hm1 : n₁ ≤ m - 1 ∧ m - 1 ≤ n₂ := by omega
  have hm2 : n₁ ≤ m + 1 ∧ m + 1 ≤ n₂ := by omega
  exact no_neg_local_min_of_recurrence_nonpos hn₁ hα hdom hrec hm.1 hm.2 hum
    ⟨hmin (m - 1) (Finset.mem_Icc.mpr hm1), hmin (m + 1) (Finset.mem_Icc.mpr hm2)⟩

/-- Counterexample to the literal phrasing "has no positive local minima" in `\label{principe}`:
for $n_1 = 2$, $n_2 = 4$, $\alpha_n = 1$, $\beta_n = 5$, the sequence $u = (2, 2, 1, 2, 2, \dots)$
satisfies all hypotheses including $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \le 0$ on
$[2, 4]$, yet has a strict positive local minimum at $n = 3 \in \{n_1 + 1, \dots, n_2 - 1\}$. -/
theorem exists_pos_local_min_of_recurrence_nonpos :
    ∃ (n₁ n₂ : ℕ) (α β u : ℕ → ℝ), 1 < n₁ ∧ n₁ + 1 < n₂ ∧
      (∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → 0 < β n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n ≤ 0) ∧
      ∃ n, n₁ + 1 ≤ n ∧ n ≤ n₂ - 1 ∧ 0 < u n ∧ u n < u (n - 1) ∧ u n < u (n + 1) := by
  refine ⟨2, 4, (fun _ ↦ 1), (fun _ ↦ 5), (fun n ↦ if n = 3 then 1 else 2),
    by omega, by omega, ?_, ?_, ?_, ?_, 3, by omega, by omega, ?_⟩
  · intro n _ _; norm_num
  · intro n _ _; norm_num
  · intro n _ _; norm_num
  · intro n hn1 hn2
    have hn : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl | rfl <;> norm_num
  · norm_num

end Principe

section Pouet

/-- If $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \ge 0$ on $[n_1, n_2]$,
$u_{n_1 + 1} > 0$, and $u_{n_1 + 1} \ge u_{n_1}$, then $(u_n)$ is strictly increasing on
$[n_1 + 1, n_2 + 1]$ (and increasing on $[n_1, n_2 + 1]$). -/
theorem strictMonoOn_of_recurrence_nonneg {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 ≤ α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n)
    (hpos : 0 < u (n₁ + 1)) (hle : u n₁ ≤ u (n₁ + 1)) :
    ∀ n, n₁ + 1 ≤ n → n ≤ n₂ → 0 < u n ∧ u n < u (n + 1) := by
  intro n hn1 hn2
  obtain ⟨k, hk⟩ : ∃ k, n = (n₁ + 1) + k := ⟨n - (n₁ + 1), by omega⟩
  subst hk
  induction k with
  | zero =>
    refine ⟨hpos, ?_⟩
    have hn1' : n₁ - 1 ≤ n₁ := by omega
    have hlt := lt_max_of_pos_of_add_sub_nonneg (hα (n₁ + 1) (by omega) hn2)
      (hα n₁ hn1' (by omega)) (hdom (n₁ + 1) (by omega) hn2) hpos
      (hrec (n₁ + 1) (by omega) hn2)
    simp only [Nat.add_sub_cancel] at hlt
    exact (lt_max_iff.mp hlt).resolve_right (not_lt.mpr hle)
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hpos_k : 0 < u (n₁ + 1 + k + 1) := hprev.1.trans hprev.2
    refine ⟨hpos_k, ?_⟩
    have hlt := lt_max_of_pos_of_add_sub_nonneg (hα (n₁ + 1 + k + 1) (by omega) hn2)
      (hα (n₁ + 1 + k) (by omega) (by omega)) (hdom (n₁ + 1 + k + 1) (by omega) hn2)
      hpos_k (hrec (n₁ + 1 + k + 1) (by omega) hn2)
    simp only [Nat.add_sub_cancel] at hlt
    exact (lt_max_iff.mp hlt).resolve_right (not_lt.mpr hprev.2.le)

/-- If $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \le 0$ on $[n_1, n_2]$,
$u_{n_1 + 1} < 0$, and $u_{n_1 + 1} \le u_{n_1}$, then $(u_n)$ is strictly decreasing on
$[n_1 + 1, n_2 + 1]$ (and decreasing on $[n_1, n_2 + 1]$). -/
theorem strictAntiOn_of_recurrence_nonpos {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n ≤ 0)
    (hneg : u (n₁ + 1) < 0) (hle : u (n₁ + 1) ≤ u n₁) :
    ∀ n, n₁ + 1 ≤ n → n ≤ n₂ → u n < 0 ∧ u (n + 1) < u n := by
  have h := strictMonoOn_of_recurrence_nonneg hn₁ hα hdom
    (u := fun m ↦ -u m) (fun n hn1 hn2 ↦ by linarith [hrec n hn1 hn2])
    (neg_pos.mpr hneg) (neg_le_neg hle)
  intro n hn1 hn2
  obtain ⟨h1, h2⟩ := h n hn1 hn2
  exact ⟨neg_pos.mp h1, neg_lt_neg_iff.mp h2⟩

/-- Leftward monotonicity propagation: if $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n
\ge 0$ on $[n_1, n_2]$, $u_{n_2 - 1} > 0$, and $u_{n_2} \le u_{n_2 - 1}$, then $(u_n)$ is strictly
decreasing on $[n_1 - 1, n_2 - 1]$ (equivalently strictly increasing going leftward). -/
theorem strictAntiOn_left_of_recurrence_nonneg {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : n₁ < n₂)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 ≤ α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n)
    (hpos : 0 < u (n₂ - 1)) (hle : u n₂ ≤ u (n₂ - 1)) :
    ∀ n, n₁ ≤ n → n ≤ n₂ - 1 → 0 < u n ∧ u n < u (n - 1) := by
  intro n hn1 hn2
  obtain ⟨k, hk⟩ : ∃ k, n = (n₂ - 1) - k := ⟨(n₂ - 1) - n, by omega⟩
  have hk_le : k ≤ (n₂ - 1) - n₁ := by omega
  subst hk
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    refine ⟨hpos, ?_⟩
    have hlt := lt_max_of_pos_of_add_sub_nonneg (b := β (n₂ - 1)) (u := u (n₂ - 2)) (w := u n₂)
      (hα (n₂ - 2) (by omega) (by omega))
      (hα (n₂ - 1) (by omega) (by omega))
      (by
        have hd := hdom (n₂ - 1) (by omega) (by omega)
        have hsub : n₂ - 1 - 1 = n₂ - 2 := by omega
        rw [hsub] at hd
        linarith)
      hpos
      (by
        have hr := hrec (n₂ - 1) (by omega) (by omega)
        have hsub : n₂ - 1 - 1 = n₂ - 2 := by omega
        have hadd : n₂ - 1 + 1 = n₂ := by omega
        rw [hsub, hadd] at hr
        linarith)
    have hsub : n₂ - 1 - 1 = n₂ - 2 := by omega
    rw [hsub]
    exact (lt_max_iff.mp hlt).resolve_right (not_lt.mpr hle)
  | succ k ih =>
    have hprev := ih (by omega) (by omega) (by omega)
    have hidx : n₂ - 1 - (k + 1) = n₂ - 1 - k - 1 := by omega
    have hpos_k : 0 < u (n₂ - 1 - (k + 1)) := hidx ▸ (hprev.1.trans hprev.2)
    refine ⟨hpos_k, ?_⟩
    set m := n₂ - 1 - (k + 1)
    have hm1 : n₁ ≤ m := by omega
    have hm2 : m ≤ n₂ := by omega
    have hm_succ : m + 1 = n₂ - 1 - k := by omega
    have hlt := lt_max_of_pos_of_add_sub_nonneg (b := β m) (u := u (m - 1)) (w := u (m + 1))
      (hα (m - 1) (by omega) (by omega))
      (hα m (by omega) (by omega))
      (by linarith [hdom m hm1 hm2])
      hpos_k
      (by linarith [hrec m hm1 hm2])
    have hle_right : u (m + 1) ≤ u m := by
      rw [hm_succ, show m = n₂ - 1 - k - 1 from hidx]
      exact hprev.2.le
    exact (lt_max_iff.mp hlt).resolve_right (not_lt.mpr hle_right)

/-- If $(u_n)$ is positive on $[n_1, n_2]$ and satisfies
$\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \ge 0$ on $[n_1, n_2]$, then there cannot
be two local minima $m_1, m_2 \in [n_1, n_2]$ separated by $m_1 + 1 < m_2$. -/
theorem no_two_local_minima_separated_of_recurrence_nonneg {n₁ n₂ : ℕ} (hn₁ : 1 < n₁)
    {α β u : ℕ → ℝ} (hα : ∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n)
    (hdom : ∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n)
    (hrec : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 ≤ α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n)
    (hpos : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 < u n)
    {m₁ m₂ : ℕ} (hm₁_lo : n₁ ≤ m₁) (hm₂_hi : m₂ ≤ n₂) (hsep : m₁ + 1 < m₂)
    (hmin₁ : u m₁ ≤ u (m₁ + 1)) (hmin₂ : u m₂ ≤ u (m₂ - 1)) :
    False := by
  have hm₁_pos : 0 < u (m₁ + 1) := hpos (m₁ + 1) (by omega) (by omega)
  have hinc := strictMonoOn_of_recurrence_nonneg (n₁ := m₁) (n₂ := m₂ - 1)
    (by omega)
    (fun n hn1 hn2 ↦ hα n (by omega) (by omega))
    (fun n hn1 hn2 ↦ hdom n (by omega) (by omega))
    (fun n hn1 hn2 ↦ hrec n (by omega) (by omega))
    hm₁_pos hmin₁
  have hstep := (hinc (m₂ - 1) (by omega) (by omega)).2
  rw [Nat.sub_add_cancel (by omega)] at hstep
  linarith

/-- Counterexample showing that the final clause of `\label{pouet}` requires the nonnegative
recurrence inequality: for $n_1 = 2$, $n_2 = 6$, $\alpha_n = 1$, $\beta_n = 25$, the positive
sequence $u = (10, 10, 10, 1, 10, 1, 10, 10)$ satisfies $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} -
\beta_n u_n \le 0$ on $[2, 6]$ yet has two strict local minima at $m_1 = 3$ and $m_2 = 5$
($m_1 + 1 < m_2$). -/
theorem exists_pos_two_local_minima_separated_of_recurrence_nonpos :
    ∃ (n₁ n₂ : ℕ) (α β u : ℕ → ℝ), 1 < n₁ ∧ n₁ + 1 < n₂ ∧
      (∀ n, n₁ - 1 ≤ n → n ≤ n₂ → 0 < α n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → 0 < β n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → α n + α (n - 1) < β n) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → α n * u (n + 1) + α (n - 1) * u (n - 1) - β n * u n ≤ 0) ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → 0 < u n) ∧
      ∃ m₁ m₂, n₁ ≤ m₁ ∧ m₂ ≤ n₂ ∧ m₁ + 1 < m₂ ∧
        u m₁ < u (m₁ - 1) ∧ u m₁ < u (m₁ + 1) ∧
        u m₂ < u (m₂ - 1) ∧ u m₂ < u (m₂ + 1) := by
  refine ⟨2, 6, (fun _ ↦ 1), (fun _ ↦ 25), (fun n ↦ if n = 3 ∨ n = 5 then 1 else 10),
    by omega, by omega, ?_, ?_, ?_, ?_, ?_, 3, 5, by omega, by omega, by omega, ?_⟩
  · intro _ _ _; norm_num
  · intro _ _ _; norm_num
  · intro _ _ _; norm_num
  · intro n hn1 hn2
    have hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro n hn1 hn2
    dsimp only
    split_ifs <;> norm_num
  · norm_num

end Pouet

end Papers.arxiv_2204_10748

end
