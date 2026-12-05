/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Tanabe, Ellen H. Fukuda, Nobuo
   Yamashita, "A globally convergent fast iterative shrinkage-thresholding algorithm with a new
   momentum factor for single and multi-objective convex optimization", arXiv:2205.05262 (v1),
   https://arxiv.org/abs/2205.05262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Two-Parameter Momentum Sequences and Coefficient Polynomials

Generalized FISTA momentum sequence `t_{k+1} = sqrt(t_k^2 - a t_k + b) + 1/2` (`t_1 = 1`) and
extrapolation factor `γ_k = (t_k - 1) / t_{k+1}` for parameters `a ∈ [0, 1)` and
`b ∈ [a^2 / 4, 1 / 4]`, specializations to Nesterov–Beck–Teboulle (`(a, b) = (0, 1/4)`) and
Chambolle–Dossal (`b = a^2 / 4`) schedules, sharp growth and over-relaxation inequalities, the
telescoping product-sum bound `∑_{p=s}^r ∏_{q=s}^p γ_q ≤ 2 (s - 1)`, and the Lyapunov coefficient
polynomials `P, Q_1, Q_2, Q_3`.

## Main declarations

* `Papers.arxiv_2205_05262.momentumT`, `Papers.arxiv_2205_05262.momentumGamma`:
  1-indexed generalized momentum sequence `t_k` and extrapolation factor `γ_k`.
* `Papers.arxiv_2205_05262.momentumT_zero_quarter_eq_nesterovWeight`,
  `Papers.arxiv_2205_05262.momentumT_sq_div_four_eq`:
  specializations to classical FISTA (`(a, b) = (0, 1/4)`) and Chambolle–Dossal (`b = a^2 / 4`).
* `Papers.arxiv_2205_05262.momentumT_succ_ge`, `Papers.arxiv_2205_05262.momentumT_ge`,
  `Papers.arxiv_2205_05262.momentumT_succ_le`, `Papers.arxiv_2205_05262.momentumT_le`,
  `Papers.arxiv_2205_05262.momentumT_le_nat`, `Papers.arxiv_2205_05262.momentumT_sq_sub_eq`,
  `Papers.arxiv_2205_05262.momentumT_sq_sub_ge`, `Papers.arxiv_2205_05262.momentumGamma_nonneg`,
  `Papers.arxiv_2205_05262.momentumGamma_le`,
  `Papers.arxiv_2205_05262.one_sub_momentumGamma_sq_ge`:
  step-size growth, upper/lower bounds, quadratic identity, and extrapolation bounds.
* `Papers.arxiv_2205_05262.sum_prod_momentumGamma_le`:
  bound `∑_{p=s}^r ∏_{q=s}^p γ_q ≤ 2 (s - 1)` for `s, r ≥ 1`.
* `Papers.arxiv_2205_05262.polyP`, `Papers.arxiv_2205_05262.polyQ1`,
  `Papers.arxiv_2205_05262.polyQ2`, `Papers.arxiv_2205_05262.polyQ3`:
  Lyapunov coefficient polynomials and their nonnegativity/quadratic lower bounds.

## Source correspondence

Read against `sections/generalization.tex` and
`sections/convergence_sequence.tex` (`arXiv:2205.05262v1`,
compiled `jmlr2e` numbering):

* Algorithm 3.1 (`\label{alg:acc-pgm general}`), `\label{line:t ini general}`,
  `\label{line:t rr general}`, `\label{line:gamma general}`:
  `momentumT`, `momentumGamma`, `momentumT_zero_quarter_eq_nesterovWeight`,
  `momentumT_sq_div_four_eq`.
* Compiled Lemma 6 (standalone `generalization.tex`: Lemma 2, `\label{thm:t}`):
  `momentumT_succ_ge`, `momentumT_ge`, `momentumT_succ_le`, `momentumT_le`,
  `momentumT_le_nat`, `momentumT_sq_sub_eq`, `momentumT_sq_sub_ge`, `momentumGamma_nonneg`,
  `momentumGamma_le`, `one_sub_momentumGamma_sq_ge`.
* Compiled Lemma 14 (standalone `convergence_sequence.tex`: Lemma 3, `\label{thm:prod}`):
  `sum_prod_momentumGamma_le`.
* `\label{eq:P Q}`:
  `polyP`, `polyQ1`, `polyQ2`, `polyQ3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_05262

/-! ### Generalized two-parameter momentum sequence `t_k` and extrapolation `γ_k` -/

section MomentumDefs

/-- Generalized 1-indexed FISTA momentum sequence: `t_0 = t_1 = 1` and
`t_{k+1} = sqrt(t_k^2 - a t_k + b) + 1/2` for `k ≥ 1`. -/
def momentumT (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => Real.sqrt (momentumT a b (k + 1) ^ 2 - a * momentumT a b (k + 1) + b) + 1 / 2

/-- Initial value `momentumT a b 0 = 1`. -/
@[simp, grind =]
theorem momentumT_zero (a b : ℝ) : momentumT a b 0 = 1 := rfl

/-- First-step value `momentumT a b 1 = 1`. -/
@[simp, grind =]
theorem momentumT_one (a b : ℝ) : momentumT a b 1 = 1 := rfl

/-- Recurrence step for `k ≥ 1`:
`momentumT a b (k + 1) = sqrt(momentumT a b k ^ 2 - a * momentumT a b k + b) + 1 / 2`. -/
theorem momentumT_succ (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b (k + 1) =
      Real.sqrt (momentumT a b k ^ 2 - a * momentumT a b k + b) + 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rfl

/-- Extrapolation parameter `γ_k = (t_k - 1) / t_{k+1}` (with `γ_0 = 0`). -/
def momentumGamma (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (momentumT a b k - 1) / momentumT a b (k + 1)

/-- At `k = 0`, `momentumGamma a b 0 = 0`. -/
@[simp, grind =]
theorem momentumGamma_zero (a b : ℝ) : momentumGamma a b 0 = 0 := rfl

/-- At `k = 1`, `momentumGamma a b 1 = 0`. -/
@[simp, grind =]
theorem momentumGamma_one (a b : ℝ) : momentumGamma a b 1 = 0 := by
  simp [momentumGamma, momentumT_one]

/-- Formula `momentumGamma a b k = (momentumT a b k - 1) / momentumT a b (k + 1)` for `1 ≤ k`. -/
theorem momentumGamma_of_one_le (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    momentumGamma a b k = (momentumT a b k - 1) / momentumT a b (k + 1) := by
  simp [momentumGamma, Nat.ne_of_gt hk]

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Specialization `(a, b) = (0, 1 / 4)` recovers `TauCeti.nesterovWeight`. -/
theorem momentumT_zero_quarter_eq_nesterovWeight (k : ℕ) :
    momentumT 0 (1 / 4) (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [momentumT_succ 0 (1 / 4) (by omega), TauCeti.nesterovWeight_succ, ih]
    have hrad : TauCeti.nesterovWeight k ^ 2 - 0 * TauCeti.nesterovWeight k + 1 / 4 =
        (1 + 4 * TauCeti.nesterovWeight k ^ 2) / 4 := by ring
    rw [hrad, Real.sqrt_div (by positivity), sqrt_four_eq_two]
    ring

/-- Specialization `b = a ^ 2 / 4` (`a ∈ [0, 1)`) gives the linear Chambolle–Dossal schedule
`t_k = (1 - a) * k / 2 + (1 + a) / 2` for `k ≥ 1`. -/
theorem momentumT_sq_div_four_eq {a : ℝ} (ha : a < 1) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a (a ^ 2 / 4) k = (1 - a) * (k : ℝ) / 2 + (1 + a) / 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [momentumT_one, Nat.cast_one]
    ring
  | succ m hm ih =>
    rw [momentumT_succ a (a ^ 2 / 4) hm, ih]
    have hrad : ((1 - a) * (m : ℝ) / 2 + (1 + a) / 2) ^ 2 -
        a * ((1 - a) * (m : ℝ) / 2 + (1 + a) / 2) + a ^ 2 / 4 =
        ((1 - a) * (m : ℝ) / 2 + 1 / 2) ^ 2 := by ring
    have hnonneg : 0 ≤ (1 - a) * (m : ℝ) / 2 + 1 / 2 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    rw [hrad, Real.sqrt_sq hnonneg, Nat.cast_add, Nat.cast_one]
    ring

/-- Connection between the boundary schedule `b = a ^ 2 / 4` (`0 ≤ a < 1`) and
`TauCeti.chambolleDossalWeight (2 / (1 - a))`. -/
theorem momentumT_sq_div_four_eq_chambolleDossalWeight {a : ℝ} (ha1 : a < 1) (k : ℕ) :
    momentumT a (a ^ 2 / 4) (k + 1) = TauCeti.chambolleDossalWeight (2 / (1 - a)) k := by
  rw [momentumT_sq_div_four_eq ha1 (by omega), TauCeti.chambolleDossalWeight_def,
    Nat.cast_add, Nat.cast_one]
  have h1a : 1 - a ≠ 0 := sub_ne_zero.2 ha1.ne'
  field_simp [h1a]
  ring

end MomentumDefs

/-! ### Growth bounds, quadratic recurrence, and extrapolation estimates -/

section MomentumBounds

variable {a b : ℝ}

/-- Completed-square identity `t^2 - a t + b = (t - a / 2)^2 + (b - a^2 / 4)`. -/
private lemma sq_sub_mul_add_eq (t : ℝ) :
    t ^ 2 - a * t + b = (t - a / 2) ^ 2 + (b - a ^ 2 / 4) := by ring

/-- Nonnegativity of the radical `t^2 - a t + b` whenever `a^2 / 4 ≤ b`. -/
theorem discriminant_nonneg (hb : a ^ 2 / 4 ≤ b) (t : ℝ) : 0 ≤ t ^ 2 - a * t + b := by
  rw [sq_sub_mul_add_eq]
  linarith [sq_nonneg (t - a / 2)]

/-- Linear lower bound `t_k ≥ (1 - a) / 2 * k + (1 + a) / 2` for `k ≥ 1`. -/
theorem momentumT_ge (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (1 - a) / 2 * (k : ℝ) + (1 + a) / 2 ≤ momentumT a b k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [momentumT_one, Nat.cast_one]
    linarith
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have htm_ge : a / 2 ≤ momentumT a b m := by nlinarith
    have hrad : (momentumT a b m - a / 2) ^ 2 ≤
        momentumT a b m ^ 2 - a * momentumT a b m + b := by
      rw [sq_sub_mul_add_eq]; linarith
    have hsqrt : momentumT a b m - a / 2 ≤
        Real.sqrt (momentumT a b m ^ 2 - a * momentumT a b m + b) :=
      (Real.le_sqrt (sub_nonneg.2 htm_ge) (discriminant_nonneg hb _)).2 hrad
    rw [momentumT_succ a b hm, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lower bound `1 ≤ momentumT a b k` for `k ≥ 1`. -/
theorem one_le_momentumT (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ momentumT a b k := by
  have h := momentumT_ge ha1 hb hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  nlinarith

/-- Positivity `0 < momentumT a b k` for all `k`. -/
theorem momentumT_pos (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) (k : ℕ) :
    0 < momentumT a b k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact zero_lt_one.trans_le (one_le_momentumT ha1 hb (Nat.one_le_iff_ne_zero.2 hk0))

/-- One-step lower bound `t_{k+1} ≥ t_k + (1 - a) / 2` for `k ≥ 1`. -/
theorem momentumT_succ_ge (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b k + (1 - a) / 2 ≤ momentumT a b (k + 1) := by
  have htk1 : 1 ≤ momentumT a b k := one_le_momentumT ha1 hb hk
  have htk_ge : a / 2 ≤ momentumT a b k := by linarith
  have hrad : (momentumT a b k - a / 2) ^ 2 ≤
      momentumT a b k ^ 2 - a * momentumT a b k + b := by
    rw [sq_sub_mul_add_eq]; linarith
  have hsqrt : momentumT a b k - a / 2 ≤
      Real.sqrt (momentumT a b k ^ 2 - a * momentumT a b k + b) :=
    (Real.le_sqrt (sub_nonneg.2 htk_ge) (discriminant_nonneg hb _)).2 hrad
  rw [momentumT_succ a b hk]
  linarith

/-- Strict monotonicity `momentumT a b k < momentumT a b (k + 1)` for `k ≥ 1`. -/
theorem momentumT_lt_succ (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b k < momentumT a b (k + 1) := by
  have h := momentumT_succ_ge ha1 hb hk
  linarith

/-- One-step upper bound `t_{k+1} ≤ t_k + (1 - a + sqrt(4 b - a^2)) / 2` for `k ≥ 1`. -/
theorem momentumT_succ_le (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b (k + 1) ≤ momentumT a b k + (1 - a + Real.sqrt (4 * b - a ^ 2)) / 2 := by
  have htk1 : 1 ≤ momentumT a b k := one_le_momentumT ha1 hb hk
  have htk_ge : 0 ≤ momentumT a b k - a / 2 := by linarith
  have hdisc : 0 ≤ 4 * b - a ^ 2 := by linarith
  have hsqrt4 : Real.sqrt (b - a ^ 2 / 4) = Real.sqrt (4 * b - a ^ 2) / 2 := by
    have heq : b - a ^ 2 / 4 = (4 * b - a ^ 2) / 4 := by ring
    rw [heq, Real.sqrt_div hdisc, sqrt_four_eq_two]
  have hrad : momentumT a b k ^ 2 - a * momentumT a b k + b ≤
      (momentumT a b k - a / 2 + Real.sqrt (b - a ^ 2 / 4)) ^ 2 := by
    rw [sq_sub_mul_add_eq]
    have hsq := Real.sq_sqrt (show 0 ≤ b - a ^ 2 / 4 by linarith)
    have hcross : 0 ≤ 2 * (momentumT a b k - a / 2) * Real.sqrt (b - a ^ 2 / 4) := by positivity
    nlinarith
  have hsqrt : Real.sqrt (momentumT a b k ^ 2 - a * momentumT a b k + b) ≤
      momentumT a b k - a / 2 + Real.sqrt (b - a ^ 2 / 4) :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hrad⟩
  rw [momentumT_succ a b hk]
  linarith

/-- Linear upper bound `t_k ≤ (1 - a + sqrt(4 b - a^2)) / 2 * (k - 1) + 1` for `k ≥ 1`. -/
theorem momentumT_le (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b k ≤ (1 - a + Real.sqrt (4 * b - a ^ 2)) / 2 * ((k : ℝ) - 1) + 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [momentumT_one, Nat.cast_one]
    ring_nf; exact le_rfl
  | succ m hm ih =>
    have hstep := momentumT_succ_le ha1 hb hm
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Integer upper bound `t_k ≤ k` for all `k ≥ 1`. -/
theorem momentumT_le_nat (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {k : ℕ} (hk : 1 ≤ k) : momentumT a b k ≤ (k : ℝ) := by
  have h1 := momentumT_le ha1 hb1 hk
  have hdisc1 : 4 * b - a ^ 2 ≤ 1 - a ^ 2 := by linarith
  have hsqrt1 : Real.sqrt (4 * b - a ^ 2) ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_le_sqrt hdisc1
  have hsqrt2 : Real.sqrt (1 - a ^ 2) ≤ 1 + a := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hslope : (1 - a + Real.sqrt (4 * b - a ^ 2)) / 2 ≤ 1 := by linarith
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hk)
  nlinarith

/-- Exact quadratic recurrence identity `t_k^2 - t_{k+1}^2 + t_{k+1} = a t_k - b + 1 / 4`
for `k ≥ 1`. -/
theorem momentumT_sq_sub_eq (hb : a ^ 2 / 4 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    momentumT a b k ^ 2 - momentumT a b (k + 1) ^ 2 + momentumT a b (k + 1) =
      a * momentumT a b k - b + 1 / 4 := by
  rw [momentumT_succ a b hk]
  set s := Real.sqrt (momentumT a b k ^ 2 - a * momentumT a b k + b)
  have hs : s ^ 2 = momentumT a b k ^ 2 - a * momentumT a b k + b :=
    Real.sq_sqrt (discriminant_nonneg hb _)
  linarith [show momentumT a b k ^ 2 - (s + 1 / 2) ^ 2 + (s + 1 / 2) =
    momentumT a b k ^ 2 - s ^ 2 + 1 / 4 by ring]

/-- Quadratic over-relaxation inequality `a * t_k ≤ t_k^2 - t_{k+1}^2 + t_{k+1}` for `k ≥ 1`. -/
theorem momentumT_sq_sub_ge (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4) {k : ℕ} (hk : 1 ≤ k) :
    a * momentumT a b k ≤
      momentumT a b k ^ 2 - momentumT a b (k + 1) ^ 2 + momentumT a b (k + 1) := by
  rw [momentumT_sq_sub_eq hb1 hk]
  linarith

/-- Telescoping sum identity for `∑_{r=1}^{p-1} t_r` (`1 ≤ p`):
`∑_{r ∈ Finset.Ico 1 p} t_r = (t_p^2 - t_p) / (1 - a) + (1 / 4 - b) * (p - 1) / (1 - a)`. -/
theorem sum_Ico_momentumT_eq (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    ∑ r ∈ Finset.Ico 1 p, momentumT a b r =
      (momentumT a b p ^ 2 - momentumT a b p) / (1 - a) +
        (1 / 4 - b) * ((p : ℝ) - 1) / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.2 ha1.ne'
  induction p, hp using Nat.le_induction with
  | base =>
    simp [momentumT_one]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hrec := momentumT_sq_sub_eq hb hm
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [h1a]
    linarith

/-- Nonnegativity `0 ≤ momentumGamma a b k` for all `k`. -/
theorem momentumGamma_nonneg (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b) (k : ℕ) :
    0 ≤ momentumGamma a b k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    rw [momentumGamma_of_one_le a b hk]
    exact div_nonneg (sub_nonneg.2 (one_le_momentumT ha1 hb hk))
      (momentumT_pos ha1 hb (k + 1)).le

/-- Sharp upper bound `γ_k ≤ (k - 1) / (k + 1 / 2)` for all `k ≥ 1`. -/
theorem momentumGamma_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    momentumGamma a b k ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1 / 2) := by
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  · have hk2 : 2 ≤ k := by omega
    rw [momentumGamma_of_one_le a b hk]
    have htk1 : 1 ≤ momentumT a b k := one_le_momentumT ha1 hb1 hk
    have htk_succ_ge : momentumT a b k + (1 - a) / 2 ≤ momentumT a b (k + 1) :=
      momentumT_succ_ge ha1 hb1 hk
    have hden1_pos : 0 < momentumT a b k + (1 - a) / 2 := by linarith
    have hden2_pos : 0 < momentumT a b (k + 1) := momentumT_pos ha1 hb1 (k + 1)
    have hstep1 : (momentumT a b k - 1) / momentumT a b (k + 1) ≤
        (momentumT a b k - 1) / (momentumT a b k + (1 - a) / 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 htk1) hden1_pos htk_succ_ge
    let c : ℝ := (1 - a + Real.sqrt (4 * b - a ^ 2)) / 2
    have hc_pos : 0 < c := by
      have : 0 ≤ Real.sqrt (4 * b - a ^ 2) := Real.sqrt_nonneg _
      dsimp only [c]; linarith
    have htk_le : momentumT a b k ≤ c * ((k : ℝ) - 1) + 1 :=
      momentumT_le ha1 hb1 hk
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk2
      linarith
    have hstep2 : (momentumT a b k - 1) / (momentumT a b k + (1 - a) / 2) ≤
        (c * ((k : ℝ) - 1)) / (c * ((k : ℝ) - 1) + 1 + (1 - a) / 2) := by
      rw [div_le_div_iff₀ hden1_pos (by positivity)]
      nlinarith
    have hratio : 3 / 2 ≤ (3 - a) / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      have hdisc1 : 4 * b - a ^ 2 ≤ 1 - a ^ 2 := by linarith
      have hsqrt1 : Real.sqrt (4 * b - a ^ 2) ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_le_sqrt hdisc1
      have hsqrt2 : 3 * Real.sqrt (1 - a ^ 2) ≤ 3 + a := by
        have hsq : (3 * Real.sqrt (1 - a ^ 2)) ^ 2 ≤ (3 + a) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 - a ^ 2)]
      dsimp only [c]
      linarith
    have hstep3 : (c * ((k : ℝ) - 1)) / (c * ((k : ℝ) - 1) + 1 + (1 - a) / 2) ≤
        ((k : ℝ) - 1) / ((k : ℝ) + 1 / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hratio' : 3 * c ≤ 3 - a := by
        have := (le_div_iff₀ (by positivity)).1 hratio
        linarith
      nlinarith
    exact hstep1.trans (hstep2.trans hstep3)

/-- Inequality `1 - γ_k^2 ≥ 1 / t_k` for all `k ≥ 1`. -/
theorem one_sub_momentumGamma_sq_ge (ha1 : a < 1) (hb : a ^ 2 / 4 ≤ b)
    {k : ℕ} (hk : 1 ≤ k) :
    1 / momentumT a b k ≤ 1 - momentumGamma a b k ^ 2 := by
  rw [momentumGamma_of_one_le a b hk]
  have htk1 : 1 ≤ momentumT a b k := one_le_momentumT ha1 hb hk
  have htk_lt : momentumT a b k < momentumT a b (k + 1) := momentumT_lt_succ ha1 hb hk
  have htk_pos : 0 < momentumT a b k := zero_lt_one.trans_le htk1
  have hdiv : (momentumT a b k - 1) / momentumT a b (k + 1) ≤
      (momentumT a b k - 1) / momentumT a b k :=
    div_le_div_of_nonneg_left (sub_nonneg.2 htk1) htk_pos htk_lt.le
  have hsq : ((momentumT a b k - 1) / momentumT a b (k + 1)) ^ 2 ≤
      ((momentumT a b k - 1) / momentumT a b k) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 htk1) (htk_pos.trans htk_lt).le) hdiv 2
  have hid : 1 - ((momentumT a b k - 1) / momentumT a b k) ^ 2 =
      (2 * momentumT a b k - 1) / momentumT a b k ^ 2 := by
    field_simp [htk_pos.ne']
    ring
  have hbound : 1 / momentumT a b k ≤ (2 * momentumT a b k - 1) / momentumT a b k ^ 2 := by
    rw [div_le_div_iff₀ htk_pos (sq_pos_of_pos htk_pos)]
    nlinarith
  linarith

end MomentumBounds

/-! ### Telescoping product-sum bound for `γ_q` -/

section ProductSum

/-- Auxiliary rational product `∏_{q ∈ Finset.Icc s p} ((q - 1) / (q + 1 / 2))`. -/
private def ratProd (s p : ℕ) : ℝ :=
  ∏ q ∈ Finset.Icc s p, ((q : ℝ) - 1) / ((q : ℝ) + 1 / 2)

private lemma ratProd_nonneg {s : ℕ} (hs : 1 ≤ s) (p : ℕ) : 0 ≤ ratProd s p := by
  refine Finset.prod_nonneg fun q hq ↦ ?_
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (le_trans hs (Finset.mem_Icc.1 hq).1)
  positivity

private lemma ratProd_self (s : ℕ) :
    ratProd s s = ((s : ℝ) - 1) / ((s : ℝ) + 1 / 2) := by
  simp [ratProd]

private lemma ratProd_succ {s p : ℕ} (hsp : s ≤ p) :
    ratProd s (p + 1) = ratProd s p * (((p + 1 : ℕ) : ℝ) - 1) / (((p + 1 : ℕ) : ℝ) + 1 / 2) := by
  have hIcc : Finset.Icc s (p + 1) = insert (p + 1) (Finset.Icc s p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [ratProd, hIcc, Finset.prod_insert (by simp)]
  dsimp only [ratProd]
  ring

private lemma ratProd_telescoping {s p : ℕ} (hsp : s ≤ p) :
    ratProd s p =
      (2 * (p : ℝ) + 1) * ratProd s p - (2 * ((p + 1 : ℕ) : ℝ) + 1) * ratProd s (p + 1) := by
  rw [ratProd_succ hsp]
  simp only [Nat.cast_add, Nat.cast_one]
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 + 1 / 2 := by positivity
  field_simp [hp_pos.ne']
  ring

/-- Telescoping bound `∑_{p=s}^r ∏_{q=s}^p γ_q ≤ 2 (s - 1)` for all `s, r ≥ 1`. -/
theorem sum_prod_momentumGamma_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4) {s r : ℕ} (hs : 1 ≤ s) :
    ∑ p ∈ Finset.Icc s r, ∏ q ∈ Finset.Icc s p, momentumGamma a b q ≤ 2 * ((s : ℝ) - 1) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [Nat.cast_one, sub_self, mul_zero]
    refine Finset.sum_nonpos fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
    have hmem : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.2 ⟨le_rfl, hp1⟩
    rw [Finset.prod_eq_zero hmem (momentumGamma_one a b)]
  · have hs2 : 2 ≤ s := by omega
    by_cases hsr : r < s
    · have hemp : Finset.Icc s r = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have hs1' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
      linarith
    · push Not at hsr
      have htele : ∑ p ∈ Finset.Icc s r, ratProd s p =
          (2 * (s : ℝ) + 1) * ratProd s s - (2 * ((r + 1 : ℕ) : ℝ) + 1) * ratProd s (r + 1) := by
        induction r, hsr using Nat.le_induction with
        | base =>
          rw [Finset.Icc_self, Finset.sum_singleton]
          exact ratProd_telescoping le_rfl
        | succ m hm ih =>
          have hIcc : Finset.Icc s (m + 1) = insert (m + 1) (Finset.Icc s m) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have htele_step := ratProd_telescoping (s := s) (p := m + 1) (by omega)
          rw [hIcc, Finset.sum_insert (by simp)]
          simp only [Nat.cast_add, Nat.cast_one] at ih htele_step ⊢
          linarith
      have hsum_le : ∑ p ∈ Finset.Icc s r, ∏ q ∈ Finset.Icc s p, momentumGamma a b q ≤
          ∑ p ∈ Finset.Icc s r, ratProd s p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hprod_le : ∀ S : Finset ℕ, (∀ q ∈ S, 1 ≤ q) →
            0 ≤ ∏ q ∈ S, momentumGamma a b q ∧
              ∏ q ∈ S, momentumGamma a b q ≤ ∏ q ∈ S, (((q : ℝ) - 1) / ((q : ℝ) + 1 / 2)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert q S hqS ih =>
            intro hS1
            obtain ⟨h0, hle⟩ := ih fun x hx ↦ hS1 x (Finset.mem_insert_of_mem hx)
            rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
            have hq0 : 0 ≤ momentumGamma a b q := momentumGamma_nonneg ha1 hb1 q
            have hqle := momentumGamma_le ha0 ha1 hb1 hb2 (hS1 q (Finset.mem_insert_self q S))
            exact ⟨mul_nonneg hq0 h0, mul_le_mul hqle hle h0 (hq0.trans hqle)⟩
        exact (hprod_le (Finset.Icc s p) fun q hq ↦
          le_trans hs (Finset.mem_Icc.1 hq).1).2
      have hfirst : (2 * (s : ℝ) + 1) * ratProd s s = 2 * ((s : ℝ) - 1) := by
        rw [ratProd_self s]
        have hs_pos : (0 : ℝ) < (s : ℝ) + 1 / 2 := by positivity
        field_simp [hs_pos.ne']
      have hlast_nonneg : 0 ≤ (2 * ((r + 1 : ℕ) : ℝ) + 1) * ratProd s (r + 1) :=
        mul_nonneg (by positivity) (ratProd_nonneg hs (r + 1))
      linarith

end ProductSum

/-! ### Lyapunov coefficient polynomials `P, Q_1, Q_2, Q_3` -/

section Polynomials

/-- Linear coefficient polynomial `P(α) = a^2 (α - 1) / 2`. -/
def polyP (a α : ℝ) : ℝ :=
  a ^ 2 * (α - 1) / 2

/-- Defining formula for `polyP`. -/
theorem polyP_def (a α : ℝ) : polyP a α = a ^ 2 * (α - 1) / 2 := rfl

/-- Quadratic merit-function coefficient `Q_1(α)`. -/
def polyQ1 (a b α : ℝ) : ℝ :=
  (1 - a) / 4 * α ^ 2 + (1 - a / 2 + (1 - 4 * b) / (4 * (1 - a))) * α + 1

/-- Defining formula for `polyQ1`. -/
theorem polyQ1_def (a b α : ℝ) :
    polyQ1 a b α = (1 - a) / 4 * α ^ 2 + (1 - a / 2 + (1 - 4 * b) / (4 * (1 - a))) * α + 1 :=
  rfl

/-- Quadratic step-norm coefficient `Q_2(α)`. -/
def polyQ2 (a b α : ℝ) : ℝ :=
  a * (1 - a) / 4 * α ^ 2 + (a / 2 + (1 - 4 * b) / (4 * (1 - a))) * α

/-- Defining formula for `polyQ2`. -/
theorem polyQ2_def (a b α : ℝ) :
    polyQ2 a b α = a * (1 - a) / 4 * α ^ 2 + (a / 2 + (1 - 4 * b) / (4 * (1 - a))) * α :=
  rfl

/-- Quadratic proximal-residual coefficient `Q_3(α) = ((1 - a) α / 2 + 1)^2`. -/
def polyQ3 (a α : ℝ) : ℝ :=
  ((1 - a) / 2 * α + 1) ^ 2

/-- Defining formula for `polyQ3`. -/
theorem polyQ3_def (a α : ℝ) : polyQ3 a α = ((1 - a) / 2 * α + 1) ^ 2 := rfl

/-- Nonnegativity `0 ≤ polyP a (p : ℝ)` for `1 ≤ p`. -/
theorem polyP_nonneg (a : ℝ) {p : ℕ} (hp : 1 ≤ p) : 0 ≤ polyP a (p : ℝ) := by
  dsimp only [polyP]
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hp)
  positivity

/-- Lower bound `((1 - a) / 4) * α^2 + 1 ≤ polyQ1 a b α` for `0 ≤ α`, `a < 1`, `b ≤ 1 / 4`. -/
theorem polyQ1_ge_quad {a b α : ℝ} (ha1 : a < 1) (hb2 : b ≤ 1 / 4) (hα : 0 ≤ α) :
    (1 - a) / 4 * α ^ 2 + 1 ≤ polyQ1 a b α := by
  dsimp only [polyQ1]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have h14b : 0 ≤ 1 - 4 * b := by linarith
  have hlin : 0 ≤ 1 - a / 2 + (1 - 4 * b) / (4 * (1 - a)) := by
    have : 0 ≤ (1 - 4 * b) / (4 * (1 - a)) := by positivity
    linarith
  nlinarith

/-- Positivity `1 ≤ polyQ1 a b α` for `0 ≤ α`, `a < 1`, `b ≤ 1 / 4`. -/
theorem one_le_polyQ1 {a b α : ℝ} (ha1 : a < 1) (hb2 : b ≤ 1 / 4) (hα : 0 ≤ α) :
    1 ≤ polyQ1 a b α := by
  have h := polyQ1_ge_quad ha1 hb2 hα
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  nlinarith [sq_nonneg α]

/-- Lower bound `(a * (1 - a) / 4) * α^2 ≤ polyQ2 a b α` for `0 ≤ α`, `0 ≤ a < 1`, `b ≤ 1 / 4`. -/
theorem polyQ2_ge_quad {a b α : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb2 : b ≤ 1 / 4) (hα : 0 ≤ α) :
    a * (1 - a) / 4 * α ^ 2 ≤ polyQ2 a b α := by
  dsimp only [polyQ2]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have h14b : 0 ≤ 1 - 4 * b := by linarith
  have hlin : 0 ≤ a / 2 + (1 - 4 * b) / (4 * (1 - a)) := by positivity
  nlinarith

/-- Nonnegativity `0 ≤ polyQ2 a b α` for `0 ≤ α`, `0 ≤ a < 1`, `b ≤ 1 / 4`. -/
theorem polyQ2_nonneg {a b α : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb2 : b ≤ 1 / 4) (hα : 0 ≤ α) :
    0 ≤ polyQ2 a b α := by
  have h := polyQ2_ge_quad ha0 ha1 hb2 hα
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hnonneg : 0 ≤ a * (1 - a) / 4 * α ^ 2 := by positivity
  linarith

/-- Positivity `1 ≤ polyQ3 a α` for `0 ≤ α` and `a < 1`. -/
theorem one_le_polyQ3 {a α : ℝ} (ha1 : a < 1) (hα : 0 ≤ α) : 1 ≤ polyQ3 a α := by
  dsimp only [polyQ3]
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hbase : 1 ≤ (1 - a) / 2 * α + 1 := by nlinarith
  nlinarith

/-- Classical FISTA specialization `polyQ1 0 (1 / 4) k = (k + 2)^2 / 4`. -/
theorem polyQ1_zero_quarter (k : ℝ) :
    polyQ1 0 (1 / 4) k = (k + 2) ^ 2 / 4 := by
  dsimp only [polyQ1]
  ring

end Polynomials

end Papers.arxiv_2205_05262
