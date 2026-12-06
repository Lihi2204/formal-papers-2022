module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Improved Maximum-Span Bound for Rational Bases (`arXiv:2210.00086`, §3.4)

This module formalizes Section 3.4 of Mandel–Ushakov (`arXiv:2210.00086`) under standard Lean
axioms, establishing the linear fixed-base bound on `maxSpanEq E` when the base `α` is a rational
number outside `{-1, 0, 1}`.

## Main declarations

- `aux1Rhs`, `aux1Opt`, `aux1_step_monotone`, `aux1_sum_le`, `aux1_opt_feasible_and_tight`:
  recursive logarithmic optimization inequality and tightness witness.
- `solStepDiff`, `aux2_delta_le`, `aux2_blockSpan_le`: coprime numerator/denominator divisibility
  bound for sorted single-block solutions with rational base `α > 1`.
- `blockSpan_univ_le_sum_abs_log_rational`, `blockSpan_le_sum_abs_log_rational`: block-span upper
  bound across all four rational base regimes (`α > 1`, `0 < α < 1`, `α < -1`, `-1 < α < 0`).
- `pos_inv_abs_logb_two_of_rat_base`, `bddAbove_maxSpanEq_set_rational`,
  `maxSpanEq_le_sum_log_rational`, `maxSpanEq_rational_linear_fixedBaseSize`,
  `maxSpanEq_rational_clearDenom_le`: sharp repaired rational-base `maxSpanEq` bounds.
- `erratum1Equation`, `erratum1_counterexample`: counterexample on a genuine homogeneous
  integer-coefficient `ExpEquation 3` showing that the un-summed bound in the published statement
  omits `∑_{i=1}^k`.

## Source correspondence

- Lemma `le:aux1` (`main.tex:740–790`): `aux1_step_monotone`, `aux1_sum_le`,
  `aux1_opt_feasible_and_tight`.
- Lemma `aux2` (`main.tex:792–858`): `aux2_delta_le`, `aux2_blockSpan_le`.
- Proposition `pr:block-length` (`main.tex:862–910`): `blockSpan_univ_le_sum_abs_log_rational`,
  `blockSpan_le_sum_abs_log_rational`.
- Theorem `th:sol-bound-rational` (`main.tex:731–737`, `912`): `maxSpanEq_le_sum_log_rational`,
  `maxSpanEq_rational_linear_fixedBaseSize`, `maxSpanEq_rational_clearDenom_le`.

## Formalization notes

- In Theorem `th:sol-bound-rational`(a) (`main.tex:734`), the displayed inequality writes
  `max_span(E) ≤ |log_{|α|}(|q_i| + 1)|` with an unbound index `i`, omitting `∑_{i=1}^k`
  (compare Proposition `pr:block-length` at `main.tex:873`). A verified counterexample on
  `ExpEquation 3` (`α = 2`, `-1 · 2^{x_0} + 3 · 2^{x_1} + 2 · 2^{x_2} = 0`, `x = ![3, 1, 0]`) is
  proved in `erratum1_counterexample`, and the repaired sum bound is proved in
  `maxSpanEq_le_sum_log_rational`.
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial

/-! ### Recursive Logarithmic Inequality -/

/-- Right-hand side `log_α (∑_{j > i} |q_j| α^{-∑_{i < r < j} δ_r})` of the recursive step-gap
constraint on `δ : Fin (k - 1) → ℝ`. -/
noncomputable def aux1Rhs {k : ℕ} (α : ℝ) (q : Fin k → ℤ) (δ : Fin (k - 1) → ℝ)
    (i : Fin (k - 1)) : ℝ :=
  Real.logb α (∑ j : Fin k,
    if (i : ℕ) < (j : ℕ) then
      (|q j| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then δ r else 0))
    else 0)

theorem aux1Rhs_def {k : ℕ} (α : ℝ) (q : Fin k → ℤ) (δ : Fin (k - 1) → ℝ) :
    aux1Rhs α q δ = fun i : Fin (k - 1) ↦
      Real.logb α (∑ j : Fin k,
        if (i : ℕ) < (j : ℕ) then
          (|q j| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
            if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then δ r else 0))
        else 0) := by
  rfl

@[simp]
theorem aux1Rhs_apply {k : ℕ} (α : ℝ) (q : Fin k → ℤ) (δ : Fin (k - 1) → ℝ)
    (i : Fin (k - 1)) :
    aux1Rhs α q δ i =
      Real.logb α (∑ j : Fin k,
        if (i : ℕ) < (j : ℕ) then
          (|q j| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
            if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then δ r else 0))
        else 0) := by
  rfl

/-- Optimal step-gap vector `δ_i^* = log_α(|q_{i+1}| + 1)` for `i + 1 < k - 1` and
`δ_{k-2}^* = log_α(|q_{k-1}|)` attaining the maximum of `∑_i δ_i` under `aux1Rhs`. -/
noncomputable def aux1Opt {k : ℕ} (α : ℝ) (q : Fin k → ℤ) (i : Fin (k - 1)) : ℝ :=
  Real.logb α ((|q ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩| : ℝ) +
    if (i : ℕ) + 1 = k - 1 then 0 else 1)

theorem aux1Opt_def {k : ℕ} (α : ℝ) (q : Fin k → ℤ) :
    aux1Opt α q = fun i : Fin (k - 1) ↦
      Real.logb α ((|q ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩| : ℝ) +
        if (i : ℕ) + 1 = k - 1 then 0 else 1) := by
  rfl

@[simp]
theorem aux1Opt_apply {k : ℕ} (α : ℝ) (q : Fin k → ℤ) (i : Fin (k - 1)) :
    aux1Opt α q i =
      Real.logb α ((|q ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩| : ℝ) +
        if (i : ℕ) + 1 = k - 1 then 0 else 1) := by
  rfl

/-- For `α > 1`, `c ≥ 0`, and `qStar > 0`, the two-variable objective
`t ↦ t + log_α(c + qStar · α^{-t})` is monotone increasing on `ℝ`. -/
theorem aux1_step_monotone {α c qStar : ℝ} (hα : 1 < α) (hc : 0 ≤ c) (hq : 0 < qStar) :
    Monotone (fun t : ℝ ↦ t + Real.logb α (c + qStar * α ^ (-t))) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hα1 : α ≠ 1 := ne_of_gt hα
  have hrew : ∀ t : ℝ,
      t + Real.logb α (c + qStar * α ^ (-t)) = Real.logb α (c * α ^ t + qStar) := fun t ↦ by
    have hpow : 0 < α ^ t := Real.rpow_pos_of_pos hα0 t
    have hpos : 0 < c + qStar * α ^ (-t) :=
      add_pos_of_nonneg_of_pos hc (mul_pos hq (Real.rpow_pos_of_pos hα0 (-t)))
    have hmul : α ^ t * (c + qStar * α ^ (-t)) = c * α ^ t + qStar := by
      calc α ^ t * (c + qStar * α ^ (-t))
          = c * α ^ t + qStar * (α ^ t * α ^ (-t)) := by ring
        _ = c * α ^ t + qStar * α ^ (t + -t) := by rw [← Real.rpow_add hα0]
        _ = c * α ^ t + qStar := by simp
    rw [← hmul, Real.logb_mul (ne_of_gt hpow) (ne_of_gt hpos), Real.logb_rpow hα0 hα1]
  intro t₁ t₂ ht; dsimp only; rw [hrew t₁, hrew t₂]
  exact Real.logb_le_logb_of_le hα
    (add_pos_of_nonneg_of_pos (mul_nonneg hc (Real.rpow_nonneg hα0.le t₁)) hq)
    (by linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hα.le ht) hc])

private lemma one_le_cast_abs_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (|z| : ℝ) := by
  exact_mod_cast Int.one_le_abs hz

private noncomputable def aux1InnerSum {k : ℕ} (α : ℝ) (q : Fin k → ℤ)
    (δ : Fin (k - 1) → ℝ) (i : Fin (k - 1)) : ℝ :=
  ∑ j : Fin k,
    if (i : ℕ) < (j : ℕ) then
      (|q j| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then δ r else 0))
    else 0

private lemma aux1InnerSum_ge_one {k : ℕ} {α : ℝ} (hα : 1 < α)
    {q : Fin k → ℤ} (hq : ∀ j, q j ≠ 0) (δ : Fin (k - 1) → ℝ) (i : Fin (k - 1)) :
    1 ≤ aux1InnerSum α q δ i := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  let j₀ : Fin k := ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ (if (i : ℕ) < (j : ℕ) then
        (|q j| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
          if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then δ r else 0))
      else 0) := by
    intro j _
    split_ifs
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hα0.le _)
    · exact le_rfl
  have hj₀_val : (if (i : ℕ) < (j₀ : ℕ) then
      (|q j₀| : ℝ) * α ^ (-(∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j₀ : ℕ) then δ r else 0))
      else 0) = (|q j₀| : ℝ) := by
    have hlt : (i : ℕ) < (j₀ : ℕ) := Nat.lt_succ_self _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hzero : (∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j₀ : ℕ) then δ r else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hr ↦ ?_
      simp only [j₀] at hr
      omega
    rw [hzero, neg_zero, Real.rpow_zero, mul_one]
  calc (1 : ℝ) ≤ (|q j₀| : ℝ) := one_le_cast_abs_of_ne_zero (hq j₀)
    _ = _ := hj₀_val.symm
    _ ≤ aux1InnerSum α q δ i := Finset.single_le_sum hnonneg (Finset.mem_univ j₀)

private lemma aux1InnerSum_zero_split {m : ℕ} (α : ℝ) (hα : 1 < α)
    (q : Fin (m + 3) → ℤ) (δ : Fin (m + 3 - 1) → ℝ) :
    aux1InnerSum α q δ ⟨0, by omega⟩ =
      (|q 1| : ℝ) + aux1InnerSum α q δ ⟨1, by omega⟩ * α ^ (-δ ⟨1, by omega⟩) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  unfold aux1InnerSum; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.zero_lt_succ]
  have h1 : (∑ r : Fin (m + 3 - 1), if 0 < (r : ℕ) ∧ (r : ℕ) < 0 + 1 then δ r else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
  rw [h1, neg_zero, Real.rpow_zero, mul_one,
    show Fin.succ (0 : Fin (m + 2)) = (1 : Fin (m + 3)) from rfl]
  congr 1; symm; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, lt_self_iff_false, ↓reduceIte, zero_add,
    Nat.succ_lt_succ_iff, Nat.zero_lt_succ]
  rw [Finset.sum_mul]; symm; refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e : Fin (m + 2) ≃ Fin (m + 3 - 1) := finCongr (by omega)
  have hsplit : (∑ r : Fin (m + 3 - 1),
      if 0 < (r : ℕ) ∧ (r : ℕ) < (s : ℕ) + 1 + 1 then δ r else 0) =
      δ ⟨1, by omega⟩ +
        ∑ r : Fin (m + 3 - 1), if 1 < (r : ℕ) ∧ (r : ℕ) < (s : ℕ) + 1 + 1 then δ r else 0 := by
    rw [← e.sum_comp (fun r : Fin (m + 3 - 1) ↦
        if 0 < (r : ℕ) ∧ (r : ℕ) < (s : ℕ) + 1 + 1 then δ r else 0),
      ← e.sum_comp (fun r : Fin (m + 3 - 1) ↦
        if 1 < (r : ℕ) ∧ (r : ℕ) < (s : ℕ) + 1 + 1 then δ r else 0),
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, lt_self_iff_false,
      false_and, ↓reduceIte, zero_add, Nat.zero_lt_succ, Nat.add_lt_add_iff_right, true_and,
      Nat.not_lt_zero]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 < (s : ℕ) + 1 + 1) h),
      show δ (Fin.cast (by omega) (Fin.succ (0 : Fin (m + 1)))) = δ ⟨1, by omega⟩ from
        congrArg δ (by ext; simp)]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [show 1 < (t : ℕ) + 1 + 1 by omega]
  rw [hsplit, neg_add, Real.rpow_add hα0]; ring

private lemma aux1Rhs_succ_shift {m : ℕ} (α : ℝ) (q : Fin (m + 3) → ℤ)
    (δ : Fin (m + 3 - 1) → ℝ) (δ' : Fin (m + 2 - 1) → ℝ)
    (hδ' : ∀ r : Fin (m + 2 - 1), 0 < (r : ℕ) → δ' r = δ ⟨(r : ℕ) + 1, by omega⟩)
    (i : Fin (m + 2 - 1)) :
    aux1Rhs α (fun j : Fin (m + 2) ↦ q j.succ) δ' i =
      aux1Rhs α q δ ⟨(i : ℕ) + 1, by omega⟩ := by
  simp only [aux1Rhs_apply]; congr 1; symm; rw [Fin.sum_univ_succ]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp : ¬((i : ℕ) + 1 < ((0 : Fin (m + 3)) : ℕ)))),
    zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs with hij
  · congr 2; congr 1
    let e1 : Fin (m + 2) ≃ Fin (m + 3 - 1) := finCongr (by omega)
    let e2 : Fin (m + 1) ≃ Fin (m + 2 - 1) := finCongr (by omega)
    rw [← e1.sum_comp, ← e2.sum_comp, Fin.sum_univ_succ]
    have hr0 : ¬((i : ℕ) + 1 < ((e1 0 : Fin (m + 3 - 1)) : ℕ) ∧
        ((e1 0 : Fin (m + 3 - 1)) : ℕ) < (j : ℕ) + 1) := by simp [e1]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcond : ((i : ℕ) + 1 < ((e1 r.succ : Fin (m + 3 - 1)) : ℕ) ∧
        ((e1 r.succ : Fin (m + 3 - 1)) : ℕ) < (j : ℕ) + 1) ↔
        ((i : ℕ) < ((e2 r : Fin (m + 2 - 1)) : ℕ) ∧
          ((e2 r : Fin (m + 2 - 1)) : ℕ) < (j : ℕ)) := by
      simp only [e1, e2, finCongr_apply, Fin.val_cast, Fin.val_succ]; omega
    by_cases hc : (i : ℕ) < ((e2 r : Fin (m + 2 - 1)) : ℕ) ∧
        ((e2 r : Fin (m + 2 - 1)) : ℕ) < (j : ℕ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hc) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hδ' (e2 r) (by omega)]
      exact congrArg δ (by ext; simp [e1, e2])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  · rfl

private lemma aux1Opt_succ_shift {m : ℕ} (α : ℝ) (q : Fin (m + 3) → ℤ)
    (r : Fin (m + 2 - 1)) :
    aux1Opt α (fun j : Fin (m + 2) ↦ q j.succ) r =
      aux1Opt α q ⟨(r : ℕ) + 1, by omega⟩ := by
  simp only [aux1Opt_apply]
  congr 2
  by_cases hr : (r : ℕ) + 1 = m + 2 - 1
  · have hr' : (r : ℕ) + 1 + 1 = m + 3 - 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), ite_eq_left_iff.mpr (fun h ↦ absurd hr' h)]
  · have hr' : (r : ℕ) + 1 + 1 ≠ m + 3 - 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), ite_eq_right_iff.mpr (fun h ↦ absurd h hr')]

/-- Recursive logarithmic bound: for `k ≥ 2`, `α > 1`, nonzero integer coefficients `q`, and
nonnegative `δ` satisfying `δ i ≤ aux1Rhs α q δ i` for all `i`, the sum `∑ i, δ i` is bounded
above by `∑ i, aux1Opt α q i`. -/
theorem aux1_sum_le : ∀ {k : ℕ} (_hk : 2 ≤ k) {α : ℝ} (_hα : 1 < α)
    {q : Fin k → ℤ} (_hq : ∀ i : Fin k, q i ≠ 0)
    {δ : Fin (k - 1) → ℝ} (_hδ_nonneg : ∀ i : Fin (k - 1), 0 ≤ δ i)
    (_hδ_le : ∀ i : Fin (k - 1), δ i ≤ aux1Rhs α q δ i),
    ∑ i : Fin (k - 1), δ i ≤ ∑ i : Fin (k - 1), aux1Opt α q i
  | 0, hk, _, _, _, _, _, _, _ => absurd hk (by omega)
  | 1, hk, _, _, _, _, _, _, _ => absurd hk (by omega)
  | 2, _, α, _, q, _, δ, _, hδ_le => by
      have h0 := hδ_le ⟨0, by omega⟩
      have huniv : (Finset.univ : Finset (Fin (2 - 1))) = {⟨0, by omega⟩} := by
        ext i; fin_cases i; simp
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
      refine h0.trans ?_
      rw [aux1Rhs_apply, aux1Opt_apply, Fin.sum_univ_two]; simp
  | m + 3, _, α, hα, q, hq, δ, hδ_nonneg, hδ_le => by
      have hα0 : 0 < α := lt_trans zero_lt_one hα
      have hα1 : α ≠ 1 := ne_of_gt hα
      let i₀ : Fin (m + 3 - 1) := ⟨0, by omega⟩
      let i₁ : Fin (m + 3 - 1) := ⟨1, by omega⟩
      let qStar : ℝ := aux1InnerSum α q δ i₁
      have hqStar_ge : 1 ≤ qStar := aux1InnerSum_ge_one hα hq δ i₁
      have hqStar_pos : 0 < qStar := lt_of_lt_of_le zero_lt_one hqStar_ge
      have h0_le : δ i₀ ≤ Real.logb α ((|q 1| : ℝ) + qStar * α ^ (-δ i₁)) := by
        have h := hδ_le i₀
        rwa [aux1Rhs_apply, show (∑ j : Fin (m + 3), _) = aux1InnerSum α q δ i₀ from rfl,
          aux1InnerSum_zero_split α hα q δ] at h
      have h1_le : δ i₁ ≤ Real.logb α qStar := hδ_le i₁
      have hmono := aux1_step_monotone hα (by positivity : 0 ≤ (|q 1| : ℝ)) hqStar_pos h1_le
      dsimp only at hmono
      have hinv : qStar * α ^ (-Real.logb α qStar) = 1 := by
        rw [Real.rpow_neg hα0.le, Real.rpow_logb hα0 hα1 hqStar_pos,
          mul_inv_cancel₀ (ne_of_gt hqStar_pos)]
      have hpair : δ i₀ + δ i₁ ≤ Real.logb α ((|q 1| : ℝ) + 1) + Real.logb α qStar := by
        rw [hinv] at hmono; linarith
      let q' : Fin (m + 2) → ℤ := fun j ↦ q j.succ
      let δ' : Fin (m + 2 - 1) → ℝ := fun r ↦
        if (r : ℕ) = 0 then Real.logb α qStar else δ ⟨(r : ℕ) + 1, by omega⟩
      have hδ'_nonneg : ∀ r : Fin (m + 2 - 1), 0 ≤ δ' r := fun r ↦ by
        dsimp only [δ']; split_ifs
        · exact Real.logb_nonneg hα hqStar_ge
        · exact hδ_nonneg _
      have hδ'_shift : ∀ r : Fin (m + 2 - 1), 0 < (r : ℕ) →
          δ' r = δ ⟨(r : ℕ) + 1, by omega⟩ := fun r _ ↦
        ite_eq_right_iff.mpr fun h0 ↦ by omega
      have hδ'_le : ∀ r : Fin (m + 2 - 1), δ' r ≤ aux1Rhs α q' δ' r := fun r ↦ by
        rw [aux1Rhs_succ_shift α q δ δ' hδ'_shift r]
        dsimp only [δ']; split_ifs with hr0
        · rw [show (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 3 - 1)) = i₁ by ext; simp [hr0, i₁]]
          exact le_rfl
        · exact hδ_le _
      have hih := aux1_sum_le (by omega : 2 ≤ m + 2) hα (fun j ↦ hq j.succ) hδ'_nonneg hδ'_le
      let e1 : Fin (m + 2) ≃ Fin (m + 3 - 1) := finCongr (by omega)
      let e2 : Fin (m + 1) ≃ Fin (m + 2 - 1) := finCongr (by omega)
      have hsum_δ : (∑ i : Fin (m + 3 - 1), δ i) ≤
          Real.logb α ((|q 1| : ℝ) + 1) + ∑ r : Fin (m + 2 - 1), δ' r := by
        rw [← e1.sum_comp, ← e2.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have he10 : e1 0 = i₀ := by ext; simp [e1, i₀]
        have he11 : e1 (Fin.succ 0) = i₁ := by ext; simp [e1, i₁]
        have he20 : δ' (e2 0) = Real.logb α qStar := by simp [δ', e2]
        have htail : (∑ s : Fin m, δ (e1 s.succ.succ)) = ∑ s : Fin m, δ' (e2 s.succ) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hδ'_shift (e2 s.succ) (by simp [e2])]
          exact congrArg δ (by ext; simp [e1, e2])
        rw [he10, he11, he20, htail]; linarith
      have hsum_opt : Real.logb α ((|q 1| : ℝ) + 1) + (∑ r : Fin (m + 2 - 1), aux1Opt α q' r) =
          ∑ i : Fin (m + 3 - 1), aux1Opt α q i := by
        rw [← e1.sum_comp, ← e2.sum_comp]
        have hhead : aux1Opt α q (e1 0) = Real.logb α ((|q 1| : ℝ) + 1) := by
          rw [aux1Opt_apply]
          have hne : ((e1 0 : Fin (m + 3 - 1)) : ℕ) + 1 ≠ m + 3 - 1 := by simp [e1]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; rfl
        have hrest : (∑ r : Fin (m + 1), aux1Opt α q' (e2 r)) =
            ∑ r : Fin (m + 1), aux1Opt α q (e1 r.succ) :=
          Finset.sum_congr rfl fun r _ ↦ aux1Opt_succ_shift α q (e2 r)
        rw [hrest, ← hhead,
          ← Fin.sum_univ_succ (f := fun i : Fin (m + 2) ↦ aux1Opt α q (e1 i))]
      dsimp only [q'] at hsum_opt
      linarith

private lemma sum_aux1Opt_le_sum_logb {k : ℕ} {α : ℝ} (hα : 1 < α)
    {q : Fin k → ℤ} (hq : ∀ j : Fin k, q j ≠ 0) :
    ∑ i : Fin (k - 1), aux1Opt α q i ≤ ∑ j : Fin k, Real.logb α ((|q j| : ℝ) + 1) := by
  let emb : Fin (k - 1) ↪ Fin k :=
    ⟨fun i ↦ ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩, fun i₁ i₂ h ↦ by
      ext; exact Nat.add_right_cancel (congrArg Fin.val h)⟩
  have hterm : ∀ i : Fin (k - 1),
      aux1Opt α q i ≤ Real.logb α ((|q (emb i)| : ℝ) + 1) := fun i ↦ by
    have hemb : emb i = ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := rfl
    rw [aux1Opt_apply, hemb]
    refine Real.logb_le_logb_of_le hα ?_ (by split_ifs <;> linarith)
    have h1 := one_le_cast_abs_of_ne_zero (hq ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
    split_ifs <;> linarith
  have hnn : ∀ j : Fin k, 0 ≤ Real.logb α ((|q j| : ℝ) + 1) := fun j ↦
    Real.logb_nonneg hα (by linarith [one_le_cast_abs_of_ne_zero (hq j)])
  calc ∑ i : Fin (k - 1), aux1Opt α q i
      ≤ ∑ i : Fin (k - 1), Real.logb α ((|q (emb i)| : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ j ∈ Finset.univ.map emb, Real.logb α ((|q j| : ℝ) + 1) :=
        (Finset.sum_map Finset.univ emb
          (fun j : Fin k ↦ Real.logb α ((|q j| : ℝ) + 1))).symm
    _ ≤ ∑ j : Fin k, Real.logb α ((|q j| : ℝ) + 1) :=
        Finset.sum_le_univ_sum_of_nonneg hnn

private lemma aux1Opt_eq_aux1Rhs : ∀ {k : ℕ} (_hk : 2 ≤ k) {α : ℝ} (_hα : 1 < α)
    {q : Fin k → ℤ} (_hq : ∀ j : Fin k, q j ≠ 0) (i : Fin (k - 1)),
    aux1Opt α q i = aux1Rhs α q (aux1Opt α q) i
  | 0, hk, _, _, _, _, _ => absurd hk (by omega)
  | 1, hk, _, _, _, _, _ => absurd hk (by omega)
  | 2, _, α, _, q, _, i => by
      fin_cases i; rw [aux1Opt_apply, aux1Rhs_apply, Fin.sum_univ_two]; simp
  | m + 3, _, α, hα, q, hq, i => by
      have hα0 : 0 < α := lt_trans zero_lt_one hα
      have hα1 : α ≠ 1 := ne_of_gt hα
      let q' : Fin (m + 2) → ℤ := fun j ↦ q j.succ
      have heq' : ∀ r : Fin (m + 2 - 1), aux1Opt α q' r = aux1Rhs α q' (aux1Opt α q') r :=
        aux1Opt_eq_aux1Rhs (by omega : 2 ≤ m + 2) hα (fun j ↦ hq j.succ)
      have hshift_opt : ∀ r : Fin (m + 2 - 1),
          aux1Opt α q' r = aux1Opt α q ⟨(r : ℕ) + 1, by omega⟩ := aux1Opt_succ_shift α q
      by_cases hi0 : (i : ℕ) = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        have h1eq : aux1Opt α q ⟨1, by omega⟩ =
            aux1Rhs α q (aux1Opt α q) ⟨1, by omega⟩ := by
          have h0 := heq' ⟨0, by omega⟩
          rwa [hshift_opt ⟨0, by omega⟩,
            aux1Rhs_succ_shift α q (aux1Opt α q) (aux1Opt α q')
              (fun r _ ↦ hshift_opt r) ⟨0, by omega⟩] at h0
        rw [aux1Rhs_apply,
          show (∑ j : Fin (m + 3), _) = aux1InnerSum α q (aux1Opt α q) ⟨0, by omega⟩ from rfl,
          aux1InnerSum_zero_split α hα q (aux1Opt α q)]
        let qStar := aux1InnerSum α q (aux1Opt α q) ⟨1, by omega⟩
        have hqStar_pos : 0 < qStar :=
          lt_of_lt_of_le zero_lt_one (aux1InnerSum_ge_one hα hq (aux1Opt α q) ⟨1, by omega⟩)
        have hinv : qStar * α ^ (-aux1Opt α q ⟨1, by omega⟩) = 1 := by
          rw [show aux1Opt α q ⟨1, by omega⟩ = Real.logb α qStar from h1eq,
            Real.rpow_neg hα0.le, Real.rpow_logb hα0 hα1 hqStar_pos,
            mul_inv_cancel₀ (ne_of_gt hqStar_pos)]
        rw [hinv, aux1Opt_apply]; simp
      · let r : Fin (m + 2 - 1) := ⟨(i : ℕ) - 1, by omega⟩
        have hieq : i = ⟨(r : ℕ) + 1, by omega⟩ := by ext; simp [r]; omega
        rw [hieq, ← hshift_opt r,
          ← aux1Rhs_succ_shift α q (aux1Opt α q) (aux1Opt α q') (fun s _ ↦ hshift_opt s) r]
        exact heq' r

/-- Tightness and upper-sum bound for `aux1Opt`: the vector `aux1Opt α q` is nonnegative, satisfies
every recursive constraint `aux1Rhs` with equality, and its sum is bounded by
`∑ j : Fin k, log_α(|q j| + 1)`. -/
theorem aux1_opt_feasible_and_tight {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 < α)
    {q : Fin k → ℤ} (hq : ∀ i : Fin k, q i ≠ 0) :
    (∀ i : Fin (k - 1), 0 ≤ aux1Opt α q i) ∧
      (∀ i : Fin (k - 1), aux1Opt α q i = aux1Rhs α q (aux1Opt α q) i) ∧
      ∑ i : Fin (k - 1), aux1Opt α q i ≤
        ∑ j : Fin k, Real.logb α ((|q j| : ℝ) + 1) := by
  refine ⟨fun i ↦ ?_, aux1Opt_eq_aux1Rhs hk hα hq, sum_aux1Opt_le_sum_logb hα hq⟩
  rw [aux1Opt_apply]
  refine Real.logb_nonneg hα ?_
  have h1 := one_le_cast_abs_of_ne_zero (hq ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
  split_ifs <;> linarith

/-! ### Divisibility Bound for Sorted Single-Block Solutions (`α > 1`) -/

/-- Consecutive exponent step `δ_i = x_i - x_{i+1}` (cast to `ℝ`) for `i ∈ Fin (k - 1)`. -/
def solStepDiff {k : ℕ} (x : Fin k → ℤ) (i : Fin (k - 1)) : ℝ :=
  ((x ⟨(i : ℕ), Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩ -
    x ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℤ) : ℝ)

theorem solStepDiff_def {k : ℕ} (x : Fin k → ℤ) :
    solStepDiff x = fun i : Fin (k - 1) ↦
      ((x ⟨(i : ℕ), Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩ -
        x ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℤ) : ℝ) := by
  rfl

@[simp]
theorem solStepDiff_apply {k : ℕ} (x : Fin k → ℤ) (i : Fin (k - 1)) :
    solStepDiff x i =
      ((x ⟨(i : ℕ), Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩ -
        x ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℤ) : ℝ) := by
  rfl

private lemma telescope_solStepDiff {k : ℕ} (x : Fin k → ℤ) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < k),
      (∑ r : Fin (k - 1),
        if a ≤ (r : ℕ) ∧ (r : ℕ) < b then solStepDiff x r else 0) =
        (x ⟨a, Nat.lt_of_le_of_lt hab hb⟩ : ℝ) - (x ⟨b, hb⟩ : ℝ)
  | a, 0, hab, hb => by
      have ha0 : a = 0 := by omega
      subst ha0
      rw [sub_self]
      exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hr ↦ by omega
  | a, b + 1, hab, hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [sub_self]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hr ↦ by omega
      · let r₀ : Fin (k - 1) := ⟨b, by omega⟩
        have hsplit : ∀ r : Fin (k - 1),
            (if a ≤ (r : ℕ) ∧ (r : ℕ) < b + 1 then solStepDiff x r else 0) =
              (if a ≤ (r : ℕ) ∧ (r : ℕ) < b then solStepDiff x r else 0) +
                (if r = r₀ then solStepDiff x r₀ else 0) := fun r ↦ by
          by_cases hr : r = r₀
          · subst hr
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [r₀]; omega) h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [r₀])),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
          · have hrb : (r : ℕ) ≠ b := fun h ↦ hr (Fin.ext h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), add_zero]
            by_cases hc : a ≤ (r : ℕ) ∧ (r : ℕ) < b
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, telescope_solStepDiff x (by omega) (by omega),
          Finset.sum_ite_eq' Finset.univ r₀]
        simp only [Finset.mem_univ, ↓reduceIte, solStepDiff_apply, Int.cast_sub, r₀]; ring

private lemma baseDeg_eq_one_of_rat {s k : ℕ} (E : ExpSystem s k) (i : Fin s) (α : ℚ)
    (hbase : E.base i = (α : AlgebraicClosure ℚ)) :
    (minpoly ℚ (E.base i)).natDegree = 1 := by
  have halg : (α : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) α :=
    (map_ratCast (algebraMap ℚ (AlgebraicClosure ℚ)) α).symm
  rw [hbase, halg, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]

private lemma lhsCoeff_eq_ratCast {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (j : Fin k) :
    E.lhsCoeff 0 j = (E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩ : AlgebraicClosure ℚ) := by
  have hd : (minpoly ℚ (E.base 0)).natDegree = 1 := baseDeg_eq_one_of_rat E 0 α hbase
  rw [ExpSystem.lhsCoeff_def]
  have huniv : (Finset.univ : Finset (Fin (minpoly ℚ (E.base 0)).natDegree)) =
      {⟨0, E.one_le_baseDeg 0⟩} := by
    ext h; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
  rw [huniv, Finset.sum_singleton, pow_zero, mul_one]

private lemma lhsCoeff_eq_intCast {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs) (j : Fin k) :
    E.lhsCoeff 0 j = ((E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩).num : AlgebraicClosure ℚ) := by
  rw [lhsCoeff_eq_ratCast E α hbase j]
  have hden := (ExpSystem.hasIntCoeffs_iff E).mp hInt |>.1 0 j ⟨0, E.one_le_baseDeg 0⟩
  rw [← (Rat.den_eq_one_iff _).mp hden]; push_cast; rfl

private abbrev IsRatZeroSubsum {k : ℕ} (α : ℚ) (q : Fin k → ℤ) (x : Fin k → ℤ)
    (I : Finset (Fin k)) : Prop :=
  ∑ j ∈ I, (q j : ℚ) * α ^ (x j) = 0

private abbrev IsRatBlock {k : ℕ} (α : ℚ) (q : Fin k → ℤ) (x : Fin k → ℤ)
    (I : Finset (Fin k)) : Prop :=
  I.Nonempty ∧ IsRatZeroSubsum α q x I ∧
    ∀ J : Finset (Fin k), J.Nonempty → J ⊂ I → ¬IsRatZeroSubsum α q x J

private lemma ratBlock_delta_le {k : ℕ} {α : ℚ} (hα : 1 < α) {q : Fin k → ℤ}
    {x : Fin k → ℤ} (hBlock : IsRatBlock α q x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0)
    (i : Fin (k - 1)) :
    0 ≤ solStepDiff x i ∧
      solStepDiff x i ≤ aux1Rhs (α : ℝ) q (solStepDiff x) i := by
  have hk2 : 2 ≤ k := by have := i.isLt; omega
  let i₀ : Fin k := ⟨0, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  let ic : Fin k := ⟨(i : ℕ), by omega⟩
  let im : Fin k := ⟨(i : ℕ) + 1, by omega⟩
  have hx_ik : x ik = 0 := hx_zero ik (by simp [ik]; omega)
  have hx_nonneg : ∀ j : Fin k, 0 ≤ x j := fun j ↦ by
    rw [← hx_ik]; exact hx_anti (Fin.le_def.mpr (by simp [ik]; omega))
  have hx_le_top : ∀ j : Fin k, x j ≤ x i₀ := fun j ↦ hx_anti (Fin.le_def.mpr (Nat.zero_le _))
  have hδ_nn : 0 ≤ solStepDiff x i := by
    rw [solStepDiff_apply]
    exact_mod_cast sub_nonneg.mpr (hx_anti (Fin.le_def.mpr (Nat.le_succ _)))
  refine ⟨hδ_nn, ?_⟩
  let c : ℤ := α.num
  let d : ℤ := α.den
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr α.pos
  have hα_pos : (0 : ℚ) < α := lt_trans zero_lt_one hα
  have hc_gt_d : d < c := by
    have hd_qpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have hdiv : (c : ℚ) / (d : ℚ) = α := Rat.num_div_den α
    have h1 : (1 : ℚ) * (d : ℚ) < ((c : ℚ) / (d : ℚ)) * (d : ℚ) := by
      rw [hdiv]; exact mul_lt_mul_of_pos_right hα hd_qpos
    rw [one_mul, div_mul_cancel₀ _ (ne_of_gt hd_qpos)] at h1; exact_mod_cast h1
  have hc_pos : (0 : ℤ) < c := lt_trans hd_pos hc_gt_d
  have hc_ne_zero : (c : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hc_pos
  have hd_ne_zero : (d : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
  have hcop : IsCoprime c d := Int.isCoprime_iff_nat_coprime.mpr α.reduced
  let n : Fin k → ℕ := fun j ↦ (x j).toNat
  have hn_eq : ∀ j : Fin k, ((n j : ℕ) : ℤ) = x j := fun j ↦ Int.toNat_of_nonneg (hx_nonneg j)
  let S_lt : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (im : ℕ))
  let S_ge : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ (im : ℕ) ≤ (j : ℕ))
  have hS_disj : Disjoint S_lt S_ge := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_union : S_lt ∪ S_ge = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_lt, S_ge]; exact lt_or_ge (j : ℕ) (im : ℕ)
  have hclear_term : ∀ j : Fin k,
      (q j : ℚ) * α ^ (x j) * (d : ℚ) ^ (n i₀) =
        ((q j * c ^ (n j) * d ^ (n i₀ - n j) : ℤ) : ℚ) := fun j ↦ by
    have hnj : n j ≤ n i₀ := by have := hx_le_top j; have := hn_eq j; have := hn_eq i₀; omega
    have hdiv : α = (c : ℚ) / (d : ℚ) := (Rat.num_div_den α).symm
    rw [← hn_eq j, zpow_natCast, hdiv, div_pow]; push_cast
    calc (q j : ℚ) * ((c : ℚ) ^ n j / (d : ℚ) ^ n j) * (d : ℚ) ^ n i₀
        = (q j : ℚ) * (c : ℚ) ^ n j *
            ((d : ℚ) ^ (n i₀ - n j) * (d : ℚ) ^ n j / (d : ℚ) ^ n j) := by
            rw [← pow_add, Nat.sub_add_cancel hnj]; ring
      _ = (q j : ℚ) * (c : ℚ) ^ n j * (d : ℚ) ^ (n i₀ - n j) :=
            congrArg ((q j : ℚ) * (c : ℚ) ^ n j * ·)
              (mul_div_cancel_right₀ _ (pow_ne_zero _ hd_ne_zero))
  have hsum_int :
      (∑ j ∈ S_lt, q j * c ^ (n j) * d ^ (n i₀ - n j)) +
        (∑ j ∈ S_ge, q j * c ^ (n j) * d ^ (n i₀ - n j)) = 0 := by
    have hq0 : ((∑ j : Fin k, q j * c ^ (n j) * d ^ (n i₀ - n j) : ℤ) : ℚ) = 0 := by
      push_cast
      have hcongr : (∑ j : Fin k, (q j : ℚ) * (c : ℚ) ^ n j * (d : ℚ) ^ (n i₀ - n j)) =
          (∑ j : Fin k, (q j : ℚ) * α ^ (x j)) * (d : ℚ) ^ (n i₀) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := hclear_term j; push_cast at this; exact this.symm
      rw [hcongr, hBlock.2.1, zero_mul]
    rw [← Finset.sum_union hS_disj, hS_union]; exact Int.cast_injective hq0
  let B : ℤ := ∑ j ∈ S_ge, q j * c ^ (n j) * d ^ (n im - n j)
  have hB_mul : B * d ^ (n i₀ - n im) = ∑ j ∈ S_ge, q j * c ^ (n j) * d ^ (n i₀ - n j) := by
    dsimp only [B]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_ge] at hj
    have hj_le_im : x j ≤ x im := hx_anti (Fin.le_def.mpr hj)
    have hnim : n j ≤ n im := by have := hn_eq j; have := hn_eq im; omega
    have him0 : n im ≤ n i₀ := by have := hx_le_top im; have := hn_eq im; have := hn_eq i₀; omega
    rw [mul_assoc (q j * c ^ n j), ← pow_add,
      show (n im - n j) + (n i₀ - n im) = n i₀ - n j by omega]
  have hdvd_lt : c ^ (n ic) ∣ ∑ j ∈ S_lt, q j * c ^ (n j) * d ^ (n i₀ - n j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, im] at hj
    have hj_le_ic : x ic ≤ x j := hx_anti (Fin.le_def.mpr (by simp [ic]; omega))
    have hnic : n ic ≤ n j := by have := hn_eq ic; have := hn_eq j; omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow c hnic) _) _
  have hdvd_prod : c ^ (n ic) ∣ B * d ^ (n i₀ - n im) := by
    rw [hB_mul, show (∑ j ∈ S_ge, q j * c ^ (n j) * d ^ (n i₀ - n j)) =
      -(∑ j ∈ S_lt, q j * c ^ (n j) * d ^ (n i₀ - n j)) by omega]
    exact dvd_neg.mpr hdvd_lt
  obtain ⟨u, hu⟩ := (hcop.pow (m := n ic) (n := n i₀ - n im)).dvd_of_dvd_mul_right hdvd_prod
  let δn : ℕ := n ic - n im
  have hnim_le_ic : n im ≤ n ic := by
    have := hx_anti (show ic ≤ im from Fin.le_def.mpr (Nat.le_succ _))
    have := hn_eq im; have := hn_eq ic; omega
  have hnic_split : n ic = n im + δn := by dsimp only [δn]; omega
  let Q : ℚ := ∑ j ∈ S_ge, (q j : ℚ) * α ^ (x j - x im)
  have hQ_ne : Q ≠ 0 := by
    have hS_ssub : S_ge ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
      have h0 : i₀ ∈ S_ge := h.symm ▸ Finset.mem_univ i₀; simp [S_ge, i₀, im] at h0
    intro hQ0; refine hBlock.2.2 S_ge ⟨im, by simp [S_ge]⟩ hS_ssub ?_
    unfold IsRatZeroSubsum
    have hmul : (∑ j ∈ S_ge, (q j : ℚ) * α ^ (x j)) = Q * α ^ (x im) := by
      dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← zpow_add₀ (ne_of_gt hα_pos), sub_add_cancel]
    rw [hmul, hQ0, zero_mul]
  have hQ_eq : Q = ((c ^ δn * u : ℤ) : ℚ) := by
    have hQc : Q * (c : ℚ) ^ (n im) = (B : ℚ) := by
      dsimp only [Q, B]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_ge] at hj
      have hj_le_im : x j ≤ x im := hx_anti (Fin.le_def.mpr hj)
      have hnim : n j ≤ n im := by have := hn_eq j; have := hn_eq im; omega
      have hdiff : x j - x im = -((n im - n j : ℕ) : ℤ) := by
        have := hn_eq j; have := hn_eq im; omega
      rw [hdiff, zpow_neg, zpow_natCast, ← Rat.num_div_den α, div_pow, inv_div]
      calc (q j : ℚ) * ((d : ℚ) ^ (n im - n j) / (c : ℚ) ^ (n im - n j)) * (c : ℚ) ^ n im
          = (q j : ℚ) * (d : ℚ) ^ (n im - n j) *
              ((c : ℚ) ^ n j * (c : ℚ) ^ (n im - n j) / (c : ℚ) ^ (n im - n j)) := by
              rw [← pow_add, Nat.add_sub_of_le hnim]; ring
        _ = (q j : ℚ) * (c : ℚ) ^ n j * (d : ℚ) ^ (n im - n j) := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hc_ne_zero)]; ring
    have hB_eq : (B : ℚ) = ((c ^ δn * u : ℤ) : ℚ) * (c : ℚ) ^ (n im) := by
      rw [hu, hnic_split, pow_add]; push_cast; ring
    exact mul_right_cancel₀ (pow_ne_zero _ hc_ne_zero) (hQc.trans hB_eq)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hQ_ne (by rw [hQ_eq, hu0, mul_zero, Int.cast_zero])
  have hα_real_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_real_pos : (0 : ℝ) < (α : ℝ) := lt_trans zero_lt_one hα_real_gt
  have hα_le_c : (α : ℝ) ≤ (c : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hdiv : (α : ℝ) = (c : ℝ) / (d : ℝ) := by
      have := Rat.num_div_den α; exact_mod_cast this.symm
    rw [hdiv]; exact div_le_self (by positivity) hd1
  have hδ_eq_nat : solStepDiff x i = (δn : ℝ) := by
    rw [solStepDiff_apply]
    exact_mod_cast (show x ic - x im = (δn : ℤ) by
      dsimp only [δn]; have := hn_eq ic; have := hn_eq im; omega)
  have hrpow_le_Q : (α : ℝ) ^ (solStepDiff x i) ≤ |(Q : ℝ)| := by
    rw [hδ_eq_nat, Real.rpow_natCast]
    have hc_pow_pos : (0 : ℝ) ≤ (c : ℝ) ^ δn := pow_nonneg (by positivity) δn
    have hQ_abs : |(Q : ℝ)| = (c : ℝ) ^ δn * (|u| : ℝ) := by
      rw [hQ_eq]; push_cast; rw [abs_mul, abs_of_nonneg hc_pow_pos, ← Int.cast_abs]
    calc (α : ℝ) ^ δn ≤ (c : ℝ) ^ δn * 1 := by
          linarith [pow_le_pow_left₀ hα_real_pos.le hα_le_c δn]
      _ ≤ (c : ℝ) ^ δn * (|u| : ℝ) :=
          mul_le_mul_of_nonneg_left (one_le_cast_abs_of_ne_zero hu_ne) hc_pow_pos
      _ = |(Q : ℝ)| := hQ_abs.symm
  have hQ_le_inner : |(Q : ℝ)| ≤ aux1InnerSum (α : ℝ) q (solStepDiff x) i := by
    rw [show (Q : ℝ) = ∑ j ∈ S_ge, (q j : ℝ) * (α : ℝ) ^ (x j - x im) by
      dsimp only [Q]; push_cast; rfl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold aux1InnerSum
    rw [← Finset.sum_filter (p := fun j : Fin k ↦ (i : ℕ) < (j : ℕ)),
      show S_ge = Finset.univ.filter (fun j : Fin k ↦ (i : ℕ) < (j : ℕ)) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_ge, im]; omega]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos hα_real_pos _)]
    have hcond_eq : (∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then solStepDiff x r else 0) =
        (x im : ℝ) - (x j : ℝ) := by
      simp_rw [show ∀ r : Fin (k - 1), ((i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ)) ↔
        ((i : ℕ) + 1 ≤ (r : ℕ) ∧ (r : ℕ) < (j : ℕ)) from fun _ ↦ by omega]
      exact telescope_solStepDiff x (by omega : (i : ℕ) + 1 ≤ (j : ℕ)) j.isLt
    rw [show (α : ℝ) ^ (x j - x im) =
      (α : ℝ) ^ (-(∑ r : Fin (k - 1),
        if (i : ℕ) < (r : ℕ) ∧ (r : ℕ) < (j : ℕ) then solStepDiff x r else 0)) by
      rw [hcond_eq, neg_sub, ← Int.cast_sub, Real.rpow_intCast]]
  have hlog := Real.logb_le_logb_of_le hα_real_gt
    (Real.rpow_pos_of_pos hα_real_pos (solStepDiff x i)) (hrpow_le_Q.trans hQ_le_inner)
  rwa [Real.logb_rpow hα_real_pos (ne_of_gt hα_real_gt)] at hlog

private lemma blockSpan_univ_eq_first {k : ℕ} (x : Fin k → ℤ)
    (hI : (Finset.univ : Finset (Fin k)).Nonempty) (hx_anti : Antitone x)
    (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0) :
    (blockSpan x Finset.univ hI : ℤ) =
      x ⟨0, Nat.zero_lt_of_lt hI.choose.isLt⟩ := by
  have hk1 : 1 ≤ k := by have := hI.choose.isLt; omega
  let i₀ : Fin k := ⟨0, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  have hx_ik : x ik = 0 := hx_zero ik (by simp [ik]; omega)
  have hmax : (blockSet x Finset.univ).max' (hI.image x) = x i₀ := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i₀)))
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hx_anti (Fin.le_def.mpr (Nat.zero_le _))
  have hmin : (blockSet x Finset.univ).min' (hI.image x) = 0 := by
    rw [← hx_ik]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ ik)))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hx_anti (Fin.le_def.mpr (by simp [ik]; omega))
  have h0_nn : 0 ≤ x i₀ := by rw [← hx_ik]; exact hx_anti (Fin.le_def.mpr (by simp [i₀, ik]))
  rw [blockSpan_def, hmax, hmin, sub_zero, Int.toNat_of_nonneg h0_nn]

private lemma card_ge_two_of_ratBlock {k : ℕ} {α : ℚ} (hα0 : α ≠ 0) {q : Fin k → ℤ}
    {x : Fin k → ℤ} {I : Finset (Fin k)} (hBlock : IsRatBlock α q x I)
    (hq : ∀ j ∈ I, q j ≠ 0) : 2 ≤ I.card := by
  by_contra hlt
  have hpos : 0 < I.card := Finset.card_pos.mpr hBlock.1
  obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
  have hsum := hBlock.2.1; unfold IsRatZeroSubsum at hsum; rw [Finset.sum_singleton] at hsum
  rcases mul_eq_zero.mp hsum with hq0 | hpow0
  · exact hq j₀ (Finset.mem_singleton_self j₀) (Int.cast_eq_zero.mp hq0)
  · exact zpow_ne_zero (x j₀) hα0 hpow0

private lemma ratBlock_span_univ_le_of_one_lt {k : ℕ} {α : ℚ} (hα : 1 < α)
    {q : Fin k → ℤ} (hq : ∀ i : Fin k, q i ≠ 0)
    {x : Fin k → ℤ} (hBlock : IsRatBlock α q x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0) :
    (blockSpan x Finset.univ hBlock.1 : ℝ) ≤
      ∑ i : Fin k, Real.logb (α : ℝ) ((|q i| : ℝ) + 1) := by
  have hk2 : 2 ≤ k := by
    simpa using card_ge_two_of_ratBlock (ne_of_gt (lt_trans zero_lt_one hα)) hBlock (fun j _ ↦ hq j)
  have hα_real : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hspan : (blockSpan x Finset.univ hBlock.1 : ℝ) = ∑ i : Fin (k - 1), solStepDiff x i := by
    have h1 := blockSpan_univ_eq_first x hBlock.1 hx_anti hx_zero
    have htel := telescope_solStepDiff x (Nat.zero_le (k - 1)) (by omega : k - 1 < k)
    have htel' : (∑ r : Fin (k - 1), solStepDiff x r) =
        (x ⟨0, by omega⟩ : ℝ) - (x ⟨k - 1, by omega⟩ : ℝ) := by
      rw [← htel]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.zero_le _, r.isLt⟩ h)]
    rw [hx_zero ⟨k - 1, by omega⟩ (by simp; omega), Int.cast_zero, sub_zero] at htel'
    exact (show (blockSpan x Finset.univ hBlock.1 : ℝ) = (x ⟨0, by omega⟩ : ℝ) by
      exact_mod_cast h1).trans htel'.symm
  have hδ := fun i ↦ ratBlock_delta_le hα hBlock hx_anti hx_zero i
  exact hspan ▸ (aux1_sum_le hk2 hα_real hq (fun i ↦ (hδ i).1) (fun i ↦ (hδ i).2)).trans
    (aux1_opt_feasible_and_tight hk2 hα_real hq).2.2

/-! ### Block-Span Bound Across All Four Rational Base Regimes -/

private lemma neg_one_zpow_rat (z : ℤ) :
    (-1 : ℚ) ^ z = ((if Even z then (1 : ℤ) else -1) : ℚ) := by
  rcases Int.even_or_odd z with h | h
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Int.cast_one]
    rcases h with ⟨r, rfl⟩
    rw [← two_mul, zpow_mul]
    norm_num
  · have hne : ¬Even z := Int.not_even_iff_odd.mpr h
    rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne)]
    rcases h with ⟨r, rfl⟩
    rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul]
    norm_num

private lemma ratBlock_span_univ_le_of_lt_neg_one {k : ℕ} {α : ℚ} (hα : α < -1)
    {q : Fin k → ℤ} (hq : ∀ i : Fin k, q i ≠ 0)
    {x : Fin k → ℤ} (hBlock : IsRatBlock α q x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0) :
    (blockSpan x Finset.univ hBlock.1 : ℝ) ≤
      ∑ i : Fin k, Real.logb ((-α : ℚ) : ℝ) ((|q i| : ℝ) + 1) := by
  let β : ℚ := -α
  have hβ : 1 < β := by dsimp only [β]; linarith
  let q' : Fin k → ℤ := fun j ↦ (if Even (x j) then 1 else -1) * q j
  have hq'_abs : ∀ j : Fin k, |q' j| = |q j| := fun j ↦ by
    dsimp only [q']; rw [abs_mul]; split_ifs <;> simp
  have hq'_ne : ∀ j : Fin k, q' j ≠ 0 := fun j hj ↦ by
    have := hq'_abs j; rw [hj, abs_zero] at this; exact hq j (abs_eq_zero.mp this.symm)
  have hterm : ∀ j : Fin k, (q' j : ℚ) * β ^ (x j) = (q j : ℚ) * α ^ (x j) := fun j ↦ by
    conv_rhs => rw [show α = (-1 : ℚ) * β by dsimp only [β]; ring, mul_zpow, neg_one_zpow_rat]
    dsimp only [q']; push_cast; ring
  have hsub_iff : ∀ J : Finset (Fin k),
      IsRatZeroSubsum β q' x J ↔ IsRatZeroSubsum α q x J := fun J ↦ by
    unfold IsRatZeroSubsum; rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hBlock' : IsRatBlock β q' x Finset.univ :=
    ⟨hBlock.1, (hsub_iff _).mpr hBlock.2.1,
      fun J hJ hJsub h0 ↦ hBlock.2.2 J hJ hJsub ((hsub_iff J).mp h0)⟩
  refine (ratBlock_span_univ_le_of_one_lt hβ hq'_ne hBlock' hx_anti hx_zero).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, ← Int.cast_abs, hq'_abs i]

private lemma ratBlock_span_univ_le_of_one_lt_abs {k : ℕ} {α : ℚ} (hα : 1 < |α|)
    {q : Fin k → ℤ} (hq : ∀ i : Fin k, q i ≠ 0)
    {x : Fin k → ℤ} (hBlock : IsRatBlock α q x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0) :
    (blockSpan x Finset.univ hBlock.1 : ℝ) ≤
      ∑ i : Fin k, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)| := by
  have hα_real : (1 : ℝ) < |(α : ℝ)| := by rw [← Rat.cast_abs]; exact_mod_cast hα
  rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at hα; linarith : α ≠ 0) with hneg | hpos
  · have hlt : α < -1 := by rw [abs_of_neg hneg] at hα; linarith
    refine (ratBlock_span_univ_le_of_lt_neg_one hlt hq hBlock hx_anti hx_zero).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg_r : (α : ℝ) < 0 := by exact_mod_cast hneg
    rw [Rat.cast_neg, ← abs_of_neg hneg_r]
    exact (abs_of_nonneg (Real.logb_nonneg hα_real
      (by linarith [one_le_cast_abs_of_ne_zero (hq i)]))).symm
  · have hgt : 1 < α := by rwa [abs_of_pos hpos] at hα
    refine (ratBlock_span_univ_le_of_one_lt hgt hq hBlock hx_anti hx_zero).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (α : ℝ))]
    have hα_r : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hgt
    exact (abs_of_nonneg (Real.logb_nonneg hα_r
      (by linarith [one_le_cast_abs_of_ne_zero (hq i)]))).symm

private lemma ratBlock_span_univ_le_four_cases {k : ℕ} {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    {q : Fin k → ℤ} (hq : ∀ i : Fin k, q i ≠ 0)
    {x : Fin k → ℤ} (hBlock : IsRatBlock α q x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0) :
    (blockSpan x Finset.univ hBlock.1 : ℝ) ≤
      ∑ i : Fin k, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)| := by
  have hα_neg1 : α ≠ -1 := fun h ↦ hα (by simp [h])
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [h])
  have hα1 : α ≠ 1 := fun h ↦ hα (by simp [h])
  have habs_ne1 : |α| ≠ 1 := fun h ↦ by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h with rfl | rfl
    · exact hα1 rfl
    · exact hα_neg1 rfl
  rcases lt_or_gt_of_ne habs_ne1 with hlt1 | hgt1
  · have hk1 : 1 ≤ k := by have := hBlock.1.choose.isLt; omega
    let i₀ : Fin k := ⟨0, by omega⟩
    let β : ℚ := α⁻¹
    have hβ_gt1 : 1 < |β| := by
      dsimp only [β]; rw [abs_inv]; exact (one_lt_inv₀ (abs_pos.mpr hα0)).mpr hlt1
    let y : Fin k → ℤ := fun j ↦ x i₀ - x j.rev
    let q_rev : Fin k → ℤ := fun j ↦ q j.rev
    have hq_rev : ∀ j : Fin k, q_rev j ≠ 0 := fun j ↦ hq j.rev
    have hy_anti : Antitone y := fun j₁ j₂ hj ↦ sub_le_sub_left (hx_anti (Fin.rev_anti hj)) (x i₀)
    have hy_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → y j = 0 := fun j hj ↦ by
      dsimp only [y]
      rw [show j.rev = i₀ by ext; simp [Fin.rev, i₀]; omega, sub_self]
    have hβ0 : β ≠ 0 := inv_ne_zero hα0
    let revEmb : Fin k ↪ Fin k := Fin.revPerm.toEmbedding
    have hsub_rev : ∀ J : Finset (Fin k),
        IsRatZeroSubsum β q_rev y J ↔ IsRatZeroSubsum α q x (J.map revEmb) := fun J ↦ by
      unfold IsRatZeroSubsum; rw [Finset.sum_map]
      have hcongr : (∑ j ∈ J, (q_rev j : ℚ) * β ^ (y j)) =
          β ^ (x i₀) * ∑ j ∈ J, (q (revEmb j) : ℚ) * α ^ (x (revEmb j)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjr : revEmb j = j.rev := rfl
        rw [hjr]; dsimp only [q_rev, y, β]
        rw [sub_eq_add_neg, zpow_add₀ hβ0, inv_zpow', inv_zpow', neg_neg]; ring
      rw [hcongr]; exact mul_eq_zero_iff_left (zpow_ne_zero (x i₀) hβ0)
    have hBlock_y : IsRatBlock β q_rev y Finset.univ := by
      refine ⟨hBlock.1, ?_, fun J hJ hJsub h0 ↦ ?_⟩
      · rw [hsub_rev, show (Finset.univ : Finset (Fin k)).map revEmb = Finset.univ by
          ext j; simp [revEmb]]
        exact hBlock.2.1
      · have hmap_ssub : J.map revEmb ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne] at hJsub ⊢
          refine ⟨Finset.subset_univ _, fun h ↦ hJsub.2 ?_⟩
          have hc := congrArg Finset.card h; rw [Finset.card_map] at hc
          exact Finset.eq_of_subset_of_card_le (Finset.subset_univ J) hc.ge
        exact hBlock.2.2 (J.map revEmb) hJ.map hmap_ssub ((hsub_rev J).mp h0)
    have hle := ratBlock_span_univ_le_of_one_lt_abs hβ_gt1 hq_rev hBlock_y hy_anti hy_zero
    have hspan_eq : blockSpan y Finset.univ hBlock_y.1 = blockSpan x Finset.univ hBlock.1 := by
      have hy1 := blockSpan_univ_eq_first y hBlock_y.1 hy_anti hy_zero
      have hx1 := blockSpan_univ_eq_first x hBlock.1 hx_anti hx_zero
      have hy0 : y ⟨0, Nat.zero_lt_of_lt hBlock_y.1.choose.isLt⟩ = x i₀ := by
        dsimp only [y]
        have hrev0 : (⟨0, Nat.zero_lt_of_lt hBlock_y.1.choose.isLt⟩ : Fin k).rev =
            ⟨k - 1, by omega⟩ := by ext; simp [Fin.rev]
        rw [hrev0, hx_zero ⟨k - 1, by omega⟩ (by simp; omega), sub_zero]
      have hx0 : x ⟨0, Nat.zero_lt_of_lt hBlock.1.choose.isLt⟩ = x i₀ := rfl
      omega
    rw [hspan_eq] at hle
    refine hle.trans (le_of_eq ?_)
    have hsum_perm :
        (∑ i : Fin k, |Real.logb (|(β : ℝ)|) ((|q_rev i| : ℝ) + 1)|) =
          ∑ i : Fin k, |Real.logb (|(β : ℝ)|) ((|q i| : ℝ) + 1)| :=
      Equiv.sum_comp Fin.revPerm
        (fun i : Fin k ↦ |Real.logb (|(β : ℝ)|) ((|q i| : ℝ) + 1)|)
    rw [hsum_perm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [β]; rw [Rat.cast_inv, abs_inv, Real.logb_inv_base, abs_neg]
  · exact ratBlock_span_univ_le_of_one_lt_abs hgt1 hq hBlock hx_anti hx_zero

private lemma ratBlock_span_le {k : ℕ} {α : ℚ} (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    {q : Fin k → ℤ} {x : Fin k → ℤ} {I : Finset (Fin k)}
    (hBlock : IsRatBlock α q x I) :
    (blockSpan x I hBlock.1 : ℝ) ≤
      ∑ i ∈ I, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)| := by
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [h])
  by_cases hcard1 : I.card ≤ 1
  · have hpos : 0 < I.card := Finset.card_pos.mpr hBlock.1
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
    have hspan0 : blockSpan x I hBlock.1 = 0 := by
      subst hj₀
      have hmax : (blockSet x {j₀}).max' (hBlock.1.image x) = x j₀ := Finset.max'_singleton _
      have hmin : (blockSet x {j₀}).min' (hBlock.1.image x) = x j₀ := Finset.min'_singleton _
      change ((blockSet x {j₀}).max' (hBlock.1.image x) -
        (blockSet x {j₀}).min' (hBlock.1.image x)).toNat = 0
      rw [hmax, hmin, sub_self]; rfl
    rw [hspan0, Nat.cast_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · have hcard2 : 2 ≤ I.card := by omega
    have hq_I : ∀ i ∈ I, q i ≠ 0 := fun i hi hqi0 ↦ by
      have hssub : ({i} : Finset (Fin k)) ⊂ I := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hi, fun h ↦ ?_⟩
        have hc := congrArg Finset.card h; simp only [Finset.card_singleton] at hc; omega
      refine hBlock.2.2 {i} (Finset.singleton_nonempty i) hssub ?_
      unfold IsRatZeroSubsum; rw [Finset.sum_singleton, hqi0, Int.cast_zero, zero_mul]
    let m : ℕ := I.card
    let e₀ : Fin m ≃ I := I.equivFin.symm
    let e : Fin m ≃ I := (Tuple.sortDesc (fun r ↦ x (e₀ r))).trans e₀
    let emb : Fin m ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hx_emb_anti : Antitone (fun r : Fin m ↦ x (emb r)) := fun _ _ hr ↦
      Tuple.antitone_sortDesc (fun r ↦ x (e₀ r)) hr
    let mMin : ℤ := (blockSet x I).min' (hBlock.1.image x)
    let mMax : ℤ := (blockSet x I).max' (hBlock.1.image x)
    let y : Fin m → ℤ := fun r ↦ x (emb r) - mMin
    let q' : Fin m → ℤ := fun r ↦ q (emb r)
    have hq'_ne : ∀ r : Fin m, q' r ≠ 0 := fun r ↦ hq_I (e r) (e r).2
    have hy_anti : Antitone y := fun _ _ hr ↦ sub_le_sub_right (hx_emb_anti hr) mMin
    have himg_eq : Finset.univ.image (fun r : Fin m ↦ x (emb r)) = blockSet x I := by
      change Finset.univ.image (fun r : Fin m ↦ x (emb r)) = I.image x
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, (e r).2, hr⟩,
        fun ⟨i, hi, hv⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simp [emb, hv]⟩⟩
    have hy_zero : ∀ r : Fin m, (r : ℕ) + 1 = m → y r = 0 := fun r hr ↦ by
      dsimp only [y]
      have hmin_eq : x (emb r) = mMin := by
        refine le_antisymm (Finset.le_min' _ _ _ fun v hv ↦ ?_) (Finset.min'_le _ _ ?_)
        · rw [← himg_eq] at hv; rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
          exact hx_emb_anti (Fin.le_def.mpr (by omega))
        · rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      rw [hmin_eq, sub_self]
    have hy_top : y ⟨0, by omega⟩ = mMax - mMin := by
      dsimp only [y]; congr 1
      refine le_antisymm (Finset.le_max' _ _ ?_) (Finset.max'_le _ _ _ fun v hv ↦ ?_)
      · rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [← himg_eq] at hv; rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
        exact hx_emb_anti (Fin.le_def.mpr (Nat.zero_le _))
    have hmap_univ : (Finset.univ : Finset (Fin m)).map emb = I := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hi ↦ ⟨e.symm ⟨i, hi⟩, by simp [emb]⟩⟩
    have hsub_y : ∀ J : Finset (Fin m),
        IsRatZeroSubsum α q' y J ↔ IsRatZeroSubsum α q x (J.map emb) := fun J ↦ by
      unfold IsRatZeroSubsum; rw [Finset.sum_map]
      have hcongr : (∑ r ∈ J, (q' r : ℚ) * α ^ (y r)) =
          α ^ (-mMin) * ∑ r ∈ J, (q (emb r) : ℚ) * α ^ (x (emb r)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [q', y]; rw [sub_eq_add_neg, zpow_add₀ hα0]; ring
      rw [hcongr]; exact mul_eq_zero_iff_left (zpow_ne_zero (-mMin) hα0)
    have hBlock_y : IsRatBlock α q' y Finset.univ := by
      refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ?_, fun J hJ hJsub h0 ↦ ?_⟩
      · rw [hsub_y, hmap_univ]; exact hBlock.2.1
      · have hmap_ssub : J.map emb ⊂ I := by
          rw [← hmap_univ, Finset.ssubset_iff_subset_ne]
          rw [Finset.ssubset_iff_subset_ne] at hJsub
          refine ⟨Finset.map_subset_map.mpr hJsub.1, fun h ↦ hJsub.2 ?_⟩
          have hc := congrArg Finset.card h; rw [Finset.card_map, Finset.card_map] at hc
          exact Finset.eq_of_subset_of_card_le hJsub.1 hc.ge
        exact hBlock.2.2 (J.map emb) hJ.map hmap_ssub ((hsub_y J).mp h0)
    have hle := ratBlock_span_univ_le_four_cases hα hq'_ne hBlock_y hy_anti hy_zero
    have hspan_eq : blockSpan y Finset.univ hBlock_y.1 = blockSpan x I hBlock.1 := by
      have hy1 := blockSpan_univ_eq_first y hBlock_y.1 hy_anti hy_zero
      rw [show y ⟨0, Nat.zero_lt_of_lt hBlock_y.1.choose.isLt⟩ = mMax - mMin from hy_top] at hy1
      have hbx : (blockSpan x I hBlock.1 : ℤ) = mMax - mMin :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem _ _)))
      omega
    rw [hspan_eq] at hle
    refine hle.trans (le_of_eq ?_)
    rw [← hmap_univ, Finset.sum_map]

/-! ### Fixed-Base Bit-Size Bounds and Counterexamples -/

private lemma rat_base_abs_props {α : ℚ} (hα : α ∉ ({-1, 0, 1} : Set ℚ)) :
    (0 : ℝ) < |(α : ℝ)| ∧ |(α : ℝ)| ≠ 1 := by
  have hα_neg1 : α ≠ -1 := fun h ↦ hα (by simp [h])
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [h])
  have hα1 : α ≠ 1 := fun h ↦ hα (by simp [h])
  refine ⟨abs_pos.mpr (by exact_mod_cast hα0), fun h ↦ ?_⟩
  have hq : |α| = 1 := by
    have : ((|α| : ℚ) : ℝ) = 1 := by rwa [Rat.cast_abs]
    exact_mod_cast this
  rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hq with rfl | rfl
  · exact hα1 rfl
  · exact hα_neg1 rfl

/-- The fixed-base scaling factor `(|log₂ |α||)⁻¹` is strictly positive for every
`α ∈ ℚ \ {-1, 0, 1}`. -/
theorem pos_inv_abs_logb_two_of_rat_base {α : ℚ} (hα : α ∉ ({-1, 0, 1} : Set ℚ)) :
    0 < (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ := by
  obtain ⟨hpos, hne1⟩ := rat_base_abs_props hα
  exact inv_pos.mpr (abs_pos.mpr (Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) hpos hne1))

private lemma abs_logb_eq_inv_abs_logb_two_mul {α : ℚ} (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    {u : ℝ} (hu : 1 ≤ u) :
    |Real.logb (|(α : ℝ)|) u| = (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * Real.logb 2 u := by
  obtain ⟨hpos, hne1⟩ := rat_base_abs_props hα
  have hmul : Real.logb 2 (|(α : ℝ)|) * Real.logb (|(α : ℝ)|) u = Real.logb 2 u :=
    Real.mul_logb (ne_of_gt hpos) hne1 (by linarith)
  have habs : |Real.logb 2 (|(α : ℝ)|)| * |Real.logb (|(α : ℝ)|) u| = Real.logb 2 u := by
    rw [← abs_mul, hmul, abs_of_nonneg (Real.logb_nonneg (by norm_num) hu)]
  have hne := ne_of_gt (inv_pos.mp (pos_inv_abs_logb_two_of_rat_base hα))
  rw [← habs, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma logb_num_le_ratBitSize (r : ℚ) :
    Real.logb 2 (|(r.num : ℝ)| + 1) ≤ ratBitSize r := by
  rw [ratBitSize_def]
  have hnum_eq : (r.num.natAbs : ℝ) = |(r.num : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hd1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hden_nn : 0 ≤ Real.logb 2 ((r.den : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [← hnum_eq]
  linarith

private lemma sum_ratBitSize_le_fixedBaseSize {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) :
    (∑ j : Fin k, ratBitSize (E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩)) ≤ fixedBaseSize E := by
  let h₀ : Fin (minpoly ℚ (E.base 0)).natDegree := ⟨0, E.one_le_baseDeg 0⟩
  rw [fixedBaseSize_def, Fin.sum_univ_one]
  have hd : (minpoly ℚ (E.base 0)).natDegree = 1 := baseDeg_eq_one_of_rat E 0 α hbase
  have huniv : (Finset.univ : Finset (Fin (minpoly ℚ (E.base 0)).natDegree)) = {h₀} := by
    ext h; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
  rw [huniv]; simp only [Finset.sum_singleton]
  linarith [one_le_ratBitSize (E.rhsCoord 0 h₀)]

private lemma sum_abs_logb_le_fixedBaseSize {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hα : α ∉ ({-1, 0, 1} : Set ℚ)) (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) :
    (∑ i : Fin k, |Real.logb (|(α : ℝ)|)
      ((|(E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num| : ℝ) + 1)|) ≤
      (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E := by
  let h₀ : Fin (minpoly ℚ (E.base 0)).natDegree := ⟨0, E.one_le_baseDeg 0⟩
  have hc_nn := le_of_lt (pos_inv_abs_logb_two_of_rat_base hα)
  have hterm : ∀ i : Fin k,
      |Real.logb (|(α : ℝ)|) ((|(E.lhsCoord 0 i h₀).num| : ℝ) + 1)| ≤
        (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * ratBitSize (E.lhsCoord 0 i h₀) := fun i ↦ by
    have hu : (1 : ℝ) ≤ |((E.lhsCoord 0 i h₀).num : ℝ)| + 1 := by
      linarith [abs_nonneg ((E.lhsCoord 0 i h₀).num : ℝ)]
    rw [abs_logb_eq_inv_abs_logb_two_mul hα hu]
    exact mul_le_mul_of_nonneg_left (logb_num_le_ratBitSize _) hc_nn
  calc (∑ i : Fin k, |Real.logb (|(α : ℝ)|) ((|(E.lhsCoord 0 i h₀).num| : ℝ) + 1)|)
      ≤ ∑ i : Fin k, (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * ratBitSize (E.lhsCoord 0 i h₀) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * ∑ i : Fin k, ratBitSize (E.lhsCoord 0 i h₀) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E :=
        mul_le_mul_of_nonneg_left (sum_ratBitSize_le_fixedBaseSize E α hbase) hc_nn

private lemma logb_two_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) :
    Real.logb 2 (∏ i ∈ S, f i) = ∑ i ∈ S, Real.logb 2 (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pos := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.logb_mul (ne_of_gt ha_pos) (ne_of_gt (Finset.prod_pos hs_pos)), ih hs_pos]

private def clearedIntCoeff {k : ℕ} (r : Fin k → ℚ) (j : Fin k) : ℤ :=
  (r j).num * ∏ l ∈ Finset.univ.erase j, ((r l).den : ℤ)

private lemma clearedIntCoeff_cast_eq {k : ℕ} (r : Fin k → ℚ) (j : Fin k) :
    (clearedIntCoeff r j : ℚ) = (∏ l : Fin k, ((r l).den : ℚ)) * r j := by
  unfold clearedIntCoeff; push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin k ↦ ((r l).den : ℚ)) (Finset.mem_univ j)]
  have hden_ne : ((r j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).pos.ne'
  have hnum : ((r j).den : ℚ) * r j = ((r j).num : ℚ) := by
    calc ((r j).den : ℚ) * r j
        = ((r j).den : ℚ) * (((r j).num : ℚ) / ((r j).den : ℚ)) := by rw [Rat.num_div_den]
      _ = ((r j).num : ℚ) := mul_div_cancel₀ _ hden_ne
  rw [← hnum]; ring

private lemma abs_logb_clearedIntCoeff_le {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (j : Fin k) :
    |Real.logb (|(α : ℝ)|)
      ((|clearedIntCoeff (fun l ↦ E.lhsCoord 0 l ⟨0, E.one_le_baseDeg 0⟩) j| : ℝ) + 1)| ≤
      (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E := by
  let h₀ : Fin (minpoly ℚ (E.base 0)).natDegree := ⟨0, E.one_le_baseDeg 0⟩
  let r : Fin k → ℚ := fun l ↦ E.lhsCoord 0 l h₀
  let qj : ℤ := clearedIntCoeff r j
  have hqj_hu : (1 : ℝ) ≤ |(qj : ℝ)| + 1 := by linarith [abs_nonneg (qj : ℝ)]
  change |Real.logb (|(α : ℝ)|) (|(qj : ℝ)| + 1)| ≤
    (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E
  rw [abs_logb_eq_inv_abs_logb_two_mul hα hqj_hu]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (pos_inv_abs_logb_two_of_rat_base hα))
  let Pnat : ℕ := ∏ l ∈ Finset.univ.erase j, ((r l).den + 1)
  let P : ℝ := (Pnat : ℝ)
  have hP_eq : P = ∏ l ∈ Finset.univ.erase j, (((r l).den : ℝ) + 1) := by
    dsimp only [P, Pnat]; push_cast; rfl
  have hden_ge1 : ∀ l : Fin k, (1 : ℝ) ≤ ((r l).den : ℝ) := fun l ↦ by exact_mod_cast (r l).pos
  have hP_ge1 : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast (Finset.one_le_prod fun l _ ↦ Nat.le_add_left 1 _ : 1 ≤ Pnat)
  have hprod_le_P : (∏ l ∈ Finset.univ.erase j, ((r l).den : ℝ)) ≤ P := by
    have hcast : ((∏ l ∈ Finset.univ.erase j, (r l).den : ℕ) : ℝ) ≤ (Pnat : ℝ) := by
      exact_mod_cast Finset.prod_le_prod fun l _ ↦ Nat.le_succ _
    simpa [P] using hcast
  have hqj_abs : |(qj : ℝ)| = |((r j).num : ℝ)| * ∏ l ∈ Finset.univ.erase j, ((r l).den : ℝ) := by
    dsimp only [qj, clearedIntCoeff]; push_cast
    have hnn : (0 : ℝ) ≤ ∏ l ∈ Finset.univ.erase j, ((r l).den : ℝ) :=
      Finset.prod_nonneg fun l _ ↦ Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hnn]
  have hqj_le : |(qj : ℝ)| + 1 ≤ (|((r j).num : ℝ)| + 1) * P := by
    rw [hqj_abs]
    nlinarith [mul_le_mul_of_nonneg_left hprod_le_P (abs_nonneg ((r j).num : ℝ))]
  have hlog_le : Real.logb 2 (|(qj : ℝ)| + 1) ≤
      Real.logb 2 (|((r j).num : ℝ)| + 1) +
        ∑ l ∈ Finset.univ.erase j, Real.logb 2 (((r l).den : ℝ) + 1) := by
    calc Real.logb 2 (|(qj : ℝ)| + 1)
        ≤ Real.logb 2 ((|((r j).num : ℝ)| + 1) * P) :=
          Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one hqj_hu) hqj_le
      _ = Real.logb 2 (|((r j).num : ℝ)| + 1) + Real.logb 2 P :=
          Real.logb_mul (ne_of_gt (by linarith [abs_nonneg ((r j).num : ℝ)]))
            (ne_of_gt (lt_of_lt_of_le zero_lt_one hP_ge1))
      _ = _ := by rw [hP_eq, logb_two_prod _ _ (fun l _ ↦ by linarith [hden_ge1 l])]
  have herase_le : (∑ l ∈ Finset.univ.erase j, Real.logb 2 (((r l).den : ℝ) + 1)) ≤
      ∑ l ∈ Finset.univ.erase j, ratBitSize (r l) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [ratBitSize_def]
    have hnn : (0 : ℝ) ≤ ((r l).num.natAbs : ℝ) := Nat.cast_nonneg _
    have hlog_nn := Real.logb_nonneg (b := 2) (by norm_num)
      (by linarith : (1 : ℝ) ≤ (r l).num.natAbs + 1)
    linarith
  have hsum_le_r : Real.logb 2 (|((r j).num : ℝ)| + 1) +
      (∑ l ∈ Finset.univ.erase j, Real.logb 2 (((r l).den : ℝ) + 1)) ≤
      ∑ l : Fin k, ratBitSize (r l) := by
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ ratBitSize (r l)) (Finset.mem_univ j)]
    linarith [logb_num_le_ratBitSize (r j)]
  linarith [sum_ratBitSize_le_fixedBaseSize E α hbase]

private noncomputable def mkRatIntEq {k : ℕ} (α : ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (q : Fin k → ℤ) : ExpEquation k where
  base _ := (α : AlgebraicClosure ℚ)
  base_ne_zero _ := by exact_mod_cast hα0
  base_ne_one _ := by exact_mod_cast hα1
  lhsCoord _ j _ := (q j : ℚ)
  rhsCoord _ _ := 0

private lemma erratum1_ratBlock_three :
    IsRatBlock 2 ![-1, 3, 2] ![3, 1, 0] Finset.univ ∧
      blockSpan (![3, 1, 0] : Fin 3 → ℤ) Finset.univ Finset.univ_nonempty = 3 := by
  refine ⟨⟨Finset.univ_nonempty, ?_, ?_⟩, by decide⟩
  · unfold IsRatZeroSubsum; rw [Fin.sum_univ_three]; norm_num
  · intro J hJ hJsub hsum
    unfold IsRatZeroSubsum at hsum
    have hsub_cases : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
        S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by decide
    rcases hsub_cases J hJ hJsub.ne with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.sum_singleton] at hsum; norm_num at hsum
    · rw [Finset.sum_singleton] at hsum; norm_num at hsum
    · rw [Finset.sum_singleton] at hsum; norm_num at hsum
    · rw [Finset.sum_pair (by decide)] at hsum; norm_num at hsum
    · rw [Finset.sum_pair (by decide)] at hsum; norm_num at hsum
    · rw [Finset.sum_pair (by decide)] at hsum; norm_num at hsum

private lemma isZeroSubsum_iff_rat_int {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    (x : Fin k → ℤ) (J : Finset (Fin k)) :
    E.IsZeroSubsum x J ↔
      IsRatZeroSubsum α (fun j ↦ (E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩).num) x J := by
  rw [ExpEquation.isZeroSubsum_iff]; unfold IsRatZeroSubsum
  have hcast : (∑ i ∈ J, E.lhsCoeff 0 i * (E.base 0) ^ (x i)) =
      ((∑ j ∈ J, ((E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩).num : ℚ) * α ^ (x j) : ℚ) :
        AlgebraicClosure ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg₂ (· * ·) (lhsCoeff_eq_intCast E α hbase hInt j) (by rw [hbase])
  rw [hcast, Rat.cast_eq_zero]

private lemma isBlock_iff_rat_int {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    (x : Fin k → ℤ) (I : Finset (Fin k)) :
    E.IsBlock x I ↔
      IsRatBlock α (fun j ↦ (E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩).num) x I := by
  rw [ExpEquation.isBlock_iff]; unfold IsRatBlock
  simp_rw [isZeroSubsum_iff_rat_int E α hbase hInt]

private lemma isZeroSubsum_iff_rat_cleared {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (x : Fin k → ℤ) (J : Finset (Fin k)) :
    E.IsZeroSubsum x J ↔
      IsRatZeroSubsum α
        (clearedIntCoeff (fun j ↦ E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩)) x J := by
  let h₀ : Fin (minpoly ℚ (E.base 0)).natDegree := ⟨0, E.one_le_baseDeg 0⟩
  let r : Fin k → ℚ := fun j ↦ E.lhsCoord 0 j h₀
  let D : ℚ := ∏ l : Fin k, ((r l).den : ℚ)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (r l).pos.ne'
  rw [ExpEquation.isZeroSubsum_iff]; unfold IsRatZeroSubsum
  have hcast : (∑ i ∈ J, E.lhsCoeff 0 i * (E.base 0) ^ (x i)) =
      ((∑ j ∈ J, r j * α ^ (x j) : ℚ) : AlgebraicClosure ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg₂ (· * ·) (lhsCoeff_eq_ratCast E α hbase j) (by rw [hbase])
  have hmul : (∑ j ∈ J, (clearedIntCoeff r j : ℚ) * α ^ (x j)) =
      D * ∑ j ∈ J, r j * α ^ (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clearedIntCoeff_cast_eq r j]; ring
  change (∑ i ∈ J, E.lhsCoeff 0 i * (E.base 0) ^ (x i) = 0) ↔
    ∑ j ∈ J, (clearedIntCoeff r j : ℚ) * α ^ (x j) = 0
  rw [hcast, Rat.cast_eq_zero, hmul, mul_eq_zero_iff_left hD_ne]

private lemma isBlock_iff_rat_cleared {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (x : Fin k → ℤ) (I : Finset (Fin k)) :
    E.IsBlock x I ↔
      IsRatBlock α
        (clearedIntCoeff (fun j ↦ E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩)) x I := by
  rw [ExpEquation.isBlock_iff]; unfold IsRatBlock
  simp_rw [isZeroSubsum_iff_rat_cleared E α hbase]

private lemma num_ne_zero_of_lhsCoeff_ne_zero {k : ℕ} (E : ExpEquation k) (α : ℚ)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    {i : Fin k} (hq : E.lhsCoeff 0 i ≠ 0) :
    (E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num ≠ 0 := fun h0 ↦
  hq (by rw [lhsCoeff_eq_intCast E α hbase hInt i, h0, Int.cast_zero])

/-- For a rational base `α > 1` and a sorted single-block solution `x` with `x_{k-1} = 0` of an
integer-coefficient equation `E`, the consecutive exponent steps `δ_i = x_i - x_{i+1}` are
nonnegative and satisfy the recursive constraints `aux1Rhs`. -/
theorem aux2_delta_le {k : ℕ} {E : ExpEquation k} {α : ℚ} (hα : 1 < α)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    {x : Fin k → ℤ} (hBlock : E.IsBlock x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0)
    (i : Fin (k - 1)) :
    0 ≤ solStepDiff x i ∧
      solStepDiff x i ≤
        aux1Rhs (α : ℝ) (fun j ↦ (E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩).num)
          (solStepDiff x) i :=
  ratBlock_delta_le hα ((isBlock_iff_rat_int E α hbase hInt x Finset.univ).mp hBlock)
    hx_anti hx_zero i

/-- For a rational base `α > 1` and a sorted single-block solution `x` with `x_{k-1} = 0` of an
integer-coefficient equation `E` with nonzero coefficients, `blockSpan x Finset.univ` equals `x_0`
and is bounded above by `∑ i, log_α(|q_i| + 1)`. -/
theorem aux2_blockSpan_le {k : ℕ} {E : ExpEquation k} {α : ℚ} (hα : 1 < α)
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    (hq : ∀ i : Fin k, E.lhsCoeff 0 i ≠ 0)
    {x : Fin k → ℤ} (hBlock : E.IsBlock x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0)
    (hI : (Finset.univ : Finset (Fin k)).Nonempty) :
    (blockSpan x Finset.univ hI : ℤ) = x ⟨0, Nat.zero_lt_of_lt hI.choose.isLt⟩ ∧
      (blockSpan x Finset.univ hI : ℝ) ≤
        ∑ i : Fin k, Real.logb (α : ℝ)
          ((|(E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num| : ℝ) + 1) :=
  ⟨blockSpan_univ_eq_first x hI hx_anti hx_zero,
    ratBlock_span_univ_le_of_one_lt hα
      (fun i ↦ num_ne_zero_of_lhsCoeff_ne_zero E α hbase hInt (hq i))
      ((isBlock_iff_rat_int E α hbase hInt x Finset.univ).mp hBlock) hx_anti hx_zero⟩

/-- Single-block sorted form of the rational-base block-span bound across all four sign and
magnitude regimes of `α ∈ ℚ \ {-1, 0, 1}`. -/
theorem blockSpan_univ_le_sum_abs_log_rational {k : ℕ} {E : ExpEquation k} {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    (hq : ∀ i : Fin k, E.lhsCoeff 0 i ≠ 0)
    {x : Fin k → ℤ} (hBlock : E.IsBlock x Finset.univ)
    (hx_anti : Antitone x) (hx_zero : ∀ j : Fin k, (j : ℕ) + 1 = k → x j = 0)
    (hI : (Finset.univ : Finset (Fin k)).Nonempty) :
    (blockSpan x Finset.univ hI : ℝ) ≤
      ∑ i : Fin k, |Real.logb (|(α : ℝ)|)
        ((|(E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num| : ℝ) + 1)| :=
  ratBlock_span_univ_le_four_cases hα
    (fun i ↦ num_ne_zero_of_lhsCoeff_ne_zero E α hbase hInt (hq i))
    ((isBlock_iff_rat_int E α hbase hInt x Finset.univ).mp hBlock) hx_anti hx_zero

/-- General block-span bound for any block `I` of any integer vector `x` of an integer-coefficient
equation `E` with rational base `α ∈ ℚ \ {-1, 0, 1}`. -/
theorem blockSpan_le_sum_abs_log_rational {k : ℕ} {E : ExpEquation k} {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs)
    {x : Fin k → ℤ} {I : Finset (Fin k)} (hBlock : E.IsBlock x I) (hI : I.Nonempty) :
    (blockSpan x I hI : ℝ) ≤
      ∑ i ∈ I, |Real.logb (|(α : ℝ)|)
        ((|(E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num| : ℝ) + 1)| :=
  ratBlock_span_le hα ((isBlock_iff_rat_int E α hbase hInt x I).mp hBlock)

private lemma nat_sSup_cast_le {S : Set ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ U) : ((sSup S : ℕ) : ℝ) ≤ U := by
  have hmem : ∀ n ∈ S, n ≤ ⌊U⌋₊ := fun n hn ↦ Nat.le_floor (hS n hn)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hU
  · exact (Nat.cast_le.mpr (csSup_le hne hmem)).trans (Nat.floor_le hU)

/-- For any rational base `α ∈ ℚ \ {-1, 0, 1}`, the set of block spans defining `maxSpanEq E` is
bounded above in `ℕ`. -/
theorem bddAbove_maxSpanEq_set_rational {k : ℕ} (E : ExpEquation k) {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ)) (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) :
    BddAbove {n : ℕ | ∃ (x : Fin k → ℤ) (I : Finset (Fin k)) (hI : I.Nonempty),
      E.IsSolution x ∧ E.IsBlock x I ∧ blockSpan x I hI = n} := by
  let q := clearedIntCoeff (fun j ↦ E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩)
  refine ⟨⌊∑ i : Fin k, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)|⌋₊, ?_⟩
  rintro n ⟨x, I, _, _, hBlock, rfl⟩
  have hRat := (isBlock_iff_rat_cleared E α hbase x I).mp hBlock
  exact Nat.le_floor ((ratBlock_span_le hα hRat).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _))

/-- Repaired rational-base maximum-span bound: for an integer-coefficient equation `E` with
rational base `α ∈ ℚ \ {-1, 0, 1}`, `maxSpanEq E` is bounded above by
`∑ i : Fin k, |log_{|α|}(|q_i| + 1)|`. -/
theorem maxSpanEq_le_sum_log_rational {k : ℕ} (E : ExpEquation k) {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs) :
    (maxSpanEq E : ℝ) ≤
      ∑ i : Fin k, |Real.logb (|(α : ℝ)|)
        ((|(E.lhsCoord 0 i ⟨0, E.one_le_baseDeg 0⟩).num| : ℝ) + 1)| := by
  rw [maxSpanEq_def]
  refine nat_sSup_cast_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  rintro n ⟨x, I, hI, _, hBlock, rfl⟩
  exact (blockSpan_le_sum_abs_log_rational hα hbase hInt hBlock hI).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)

/-- Linear fixed-base bit-size bound on `maxSpanEq E` for integer-coefficient equations with fixed
rational base `α ∈ ℚ \ {-1, 0, 1}`: `(maxSpanEq E : ℝ) ≤ (|log₂ |α||)⁻¹ * fixedBaseSize E`. -/
theorem maxSpanEq_rational_linear_fixedBaseSize {k : ℕ} (E : ExpEquation k) {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ))
    (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) (hInt : E.HasIntCoeffs) :
    (maxSpanEq E : ℝ) ≤ (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E :=
  (maxSpanEq_le_sum_log_rational E hα hbase hInt).trans
    (sum_abs_logb_le_fixedBaseSize E α hα hbase)

/-- Denominator-cleared maximum-span bound for general rational-coefficient equations with rational
base `α ∈ ℚ \ {-1, 0, 1}`: `(maxSpanEq E : ℝ) ≤ (|log₂ |α||)⁻¹ * k * fixedBaseSize E`. -/
theorem maxSpanEq_rational_clearDenom_le {k : ℕ} (E : ExpEquation k) {α : ℚ}
    (hα : α ∉ ({-1, 0, 1} : Set ℚ)) (hbase : E.base 0 = (α : AlgebraicClosure ℚ)) :
    (maxSpanEq E : ℝ) ≤ (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * (k : ℝ) * fixedBaseSize E := by
  rw [maxSpanEq_def]
  have hU_nn : 0 ≤ (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * (k : ℝ) * fixedBaseSize E :=
    mul_nonneg (mul_nonneg (le_of_lt (pos_inv_abs_logb_two_of_rat_base hα)) (Nat.cast_nonneg k))
      (zero_le_fixedBaseSize E)
  refine nat_sSup_cast_le hU_nn ?_
  rintro n ⟨x, I, _, _, hBlock, rfl⟩
  let q := clearedIntCoeff (fun j ↦ E.lhsCoord 0 j ⟨0, E.one_le_baseDeg 0⟩)
  have hRat := (isBlock_iff_rat_cleared E α hbase x I).mp hBlock
  calc (blockSpan x I hRat.1 : ℝ)
      ≤ ∑ i ∈ I, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)| := ratBlock_span_le hα hRat
    _ ≤ ∑ i : Fin k, |Real.logb (|(α : ℝ)|) ((|q i| : ℝ) + 1)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ ∑ _i : Fin k, (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * fixedBaseSize E :=
        Finset.sum_le_sum fun j _ ↦ abs_logb_clearedIntCoeff_le E α hα hbase j
    _ = (|Real.logb 2 (|(α : ℝ)|)|)⁻¹ * (k : ℝ) * fixedBaseSize E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Concrete homogeneous integer-coefficient equation
`-1 · 2^{x_0} + 3 · 2^{x_1} + 2 · 2^{x_2} = 0` (`k = 3`, `α = 2`, `q = ![-1, 3, 2]`) witnessing
that Theorem `th:sol-bound-rational`(a) requires summing over all indices `i`. -/
noncomputable def erratum1Equation : ExpEquation 3 :=
  mkRatIntEq 2 (by norm_num) (by norm_num) ![-1, 3, 2]

/-- Counterexample to the un-summed inequality `max_span(E) ≤ |log_{|α|}(|q_i| + 1)|` in Theorem
`th:sol-bound-rational`(a): `erratum1Equation` (`-1 · 2^{x_0} + 3 · 2^{x_1} + 2 · 2^{x_2} = 0`)
has base `2 ∈ ℚ \ {-1, 0, 1}`, is homogeneous with nonzero integer coefficients, admits the
single-block solution `![3, 1, 0]` with `3 ≤ maxSpanEq erratum1Equation`, yet satisfies
`|log_{|2|}(|q_i| + 1)| < (maxSpanEq erratum1Equation : ℝ)` for every `i : Fin 3`. -/
theorem erratum1_counterexample :
    erratum1Equation.base 0 = ((2 : ℚ) : AlgebraicClosure ℚ) ∧
      (2 : ℚ) ∉ ({-1, 0, 1} : Set ℚ) ∧
      erratum1Equation.IsHomogeneous ∧
      erratum1Equation.HasIntCoeffs ∧
      (∀ i : Fin 3, erratum1Equation.lhsCoeff 0 i ≠ 0) ∧
      erratum1Equation.IsSolution ![3, 1, 0] ∧
      erratum1Equation.IsBlock ![3, 1, 0] Finset.univ ∧
      3 ≤ maxSpanEq erratum1Equation ∧
      ∀ i : Fin 3,
        |Real.logb (|((2 : ℚ) : ℝ)|)
          ((|(erratum1Equation.lhsCoord 0 i
            ⟨0, erratum1Equation.one_le_baseDeg 0⟩).num| : ℝ) + 1)| <
          (maxSpanEq erratum1Equation : ℝ) := by
  have hα : (2 : ℚ) ∉ ({-1, 0, 1} : Set ℚ) := by norm_num
  have hHom : erratum1Equation.IsHomogeneous :=
    (ExpSystem.isHomogeneous_iff _).mpr fun _ ↦ rfl
  have hInt : erratum1Equation.HasIntCoeffs :=
    (ExpSystem.hasIntCoeffs_iff _).mpr
      ⟨fun _ j _ ↦ Rat.den_intCast (![-1, 3, 2] j), fun _ _ ↦ rfl⟩
  have hnum : ∀ j : Fin 3,
      (erratum1Equation.lhsCoord 0 j ⟨0, erratum1Equation.one_le_baseDeg 0⟩).num =
        ![-1, 3, 2] j := fun j ↦ Rat.num_intCast (![-1, 3, 2] j)
  have hq : ∀ i : Fin 3, erratum1Equation.lhsCoeff 0 i ≠ 0 := fun i ↦ by
    rw [lhsCoeff_eq_intCast erratum1Equation 2 rfl hInt i, hnum i]
    exact Int.cast_ne_zero.mpr (by fin_cases i <;> decide)
  have hx_block : erratum1Equation.IsBlock ![3, 1, 0] Finset.univ := by
    rw [isBlock_iff_rat_int erratum1Equation 2 rfl hInt ![3, 1, 0] Finset.univ]
    rw [show (fun j ↦ (erratum1Equation.lhsCoord 0 j
        ⟨0, erratum1Equation.one_le_baseDeg 0⟩).num) = ![-1, 3, 2] from funext hnum]
    exact erratum1_ratBlock_three.1
  have hx_sol : erratum1Equation.IsSolution ![3, 1, 0] := by
    rw [ExpSystem.isSolution_iff]; intro i
    rw [Subsingleton.elim i 0, ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom 0]
    exact hx_block.2.1
  have h3_le : 3 ≤ maxSpanEq erratum1Equation := by
    rw [maxSpanEq_def]
    exact le_csSup (bddAbove_maxSpanEq_set_rational erratum1Equation hα rfl)
      ⟨![3, 1, 0], Finset.univ, Finset.univ_nonempty, hx_sol, hx_block,
        erratum1_ratBlock_three.2⟩
  refine ⟨rfl, hα, hHom, hInt, hq, hx_sol, hx_block, h3_le, fun i ↦ ?_⟩
  rw [hnum i, show |((2 : ℚ) : ℝ)| = 2 by norm_num]
  let ui : ℝ := |((![-1, 3, 2] i : ℤ) : ℝ)| + 1
  have hu_ge1 : (1 : ℝ) ≤ ui := by dsimp only [ui]; fin_cases i <;> norm_num
  have hu_le4 : ui ≤ 4 := by dsimp only [ui]; fin_cases i <;> norm_num
  have hlog_nn : 0 ≤ Real.logb 2 ui := Real.logb_nonneg (by norm_num) hu_ge1
  have hlog_le2 : Real.logb 2 ui ≤ 2 := by
    calc Real.logb 2 ui
        ≤ Real.logb 2 4 :=
          Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one hu_ge1) hu_le4
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by norm_num
      _ = 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have h3_real : (3 : ℝ) ≤ (maxSpanEq erratum1Equation : ℝ) := by exact_mod_cast h3_le
  change |Real.logb 2 ui| < (maxSpanEq erratum1Equation : ℝ)
  rw [abs_of_nonneg hlog_nn]
  linarith

end Papers.arxiv_2210_00086
