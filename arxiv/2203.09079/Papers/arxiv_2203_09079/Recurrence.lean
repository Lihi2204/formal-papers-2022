module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Jimyeong Kim, "On the
   convergence of decentralized gradient descent with diminishing stepsize, revisited",
   arXiv:2203.09079v2, https://arxiv.org/abs/2203.09079v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2203_09079.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay

/-!
# Integral Sum Bounds, Recurrence Rates, and Remainder Decay

This module formalizes the integral-sum comparison inequalities, polynomial and sub-geometric
recurrence rate bounds, super-polynomial remainder decay, and exponentially weighted recurrence
estimates from Woocheol Choi and Jimyeong Kim, *On the convergence of decentralized gradient
descent with diminishing stepsize, revisited* (`arXiv:2203.09079v2`, Section 5 and Appendix A).

## Main declarations

* **Integral-sum comparison inequalities (Lemma A.1)**:
  - `Papers.arxiv_2203_09079.sum_ge_integral_of_antitoneOn`,
    `Papers.arxiv_2203_09079.sum_le_integral_of_antitoneOn_monotoneOn`.
* **Recurrence remainders and convergence rate bounds (Proposition 5.1)**:
  - `Papers.arxiv_2203_09079.recurrenceRemLtOne`,
    `Papers.arxiv_2203_09079.recurrenceRemEqOne`,
    `Papers.arxiv_2203_09079.recurrence_rate_lt_one`,
    `Papers.arxiv_2203_09079.recurrence_rate_eq_one`.
* **Super-polynomial remainder decay (Remark A.1)**:
  - `Papers.arxiv_2203_09079.recurrenceRemLtOne_superpoly_decay`.
* **Exponentially weighted recurrence estimates (Lemma A.2)**:
  - `Papers.arxiv_2203_09079.exp_recurrence_bound_eq_one_series`,
    `Papers.arxiv_2203_09079.exp_recurrence_bound_eq_one`,
    `Papers.arxiv_2203_09079.exp_recurrence_bound_eq_one_paper_formula_counterexample`,
    `Papers.arxiv_2203_09079.exp_recurrence_bound_eq_one_series_paper_formula_counterexample`,
    `Papers.arxiv_2203_09079.exp_recurrence_bound_lt_one`.

## Source correspondence

* `Unconstrained_DGD_with_general_stepsize.tex` (`arXiv:2203.09079v2`):
  - Appendix A, Lemma A.1 (`line 1013`):
    - Part (1): `sum_ge_integral_of_antitoneOn`.
    - Part (2): `sum_le_integral_of_antitoneOn_monotoneOn`.
  - Section 5, Proposition 5.1 (`line 645`, Eq. (5.1)):
    - Case 1 (`0 < p < 1`): `recurrenceRemLtOne`, `recurrence_rate_lt_one`.
    - Case 2 (`p = 1`): `recurrenceRemEqOne`, `recurrence_rate_eq_one`.
  - Appendix A, Remark A.1 (`line 1242`): `recurrenceRemLtOne_superpoly_decay`.
  - Appendix A, Lemma A.2 (`line 1290`):
    - Part (1), series bound: `exp_recurrence_bound_eq_one_series`.
    - Part (1), explicit exponential bound: `exp_recurrence_bound_eq_one`.
    - Part (2) (`0 < p < 1`): `exp_recurrence_bound_lt_one`.

## Formalization Notes

* **Appendix A, Lemma A.2 (`Unconstrained_DGD_with_general_stepsize.tex:1290-1363`, Part 1)**:
  When bounding `(j + 1 + w) / (j + w) ≤ (w + 1) / w` for `j ≥ 0, w > 0`, the proof correctly
  writes the prefactor `(w + 1) / w` at line 1345, but inadvertently inverts it to `w / (w + 1)`
  at line 1355, yielding `b * w * (w + 1) ^ (l - 1)` instead of
  `((w + 1) / w) * b * (w + 1) ^ l = b * (w + 1) ^ (l + 1) / w`. For `w = 3 / 2, a = 1, l = 0,
  b = 1, β = 1 / 2, t = 1` (`B(0) = 0, B(1) = 2 / 3, B(2) = 3 / 5`), the stated RHS evaluates to
  `19 / 35 < 3 / 5 = B(2)` (see `exp_recurrence_bound_eq_one_paper_formula_counterexample`).
  `exp_recurrence_bound_eq_one` proves the sharp bound with the corrected numerator
  `b * (w + 1) ^ (l + 1)`. Likewise, in Part 1a (`line 1301`), omitting `(w + 1) / w` from `J`
  is refuted for `a = 1 / 2, b = 1, w = 1, β = 1 / 100, t = 1` by
  `exp_recurrence_bound_eq_one_series_paper_formula_counterexample`, and
  `exp_recurrence_bound_eq_one_series` uses the proof-aligned series constant from `line 1350`.
-/

public section

namespace Papers.arxiv_2203_09079

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1. Integral-Sum Comparison Inequalities (Lemma A.1) -/

section IntegralSumBounds

private lemma cast_add_sub_one {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) + ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring

private lemma sum_Icc_eq_sum_range_add (a b : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ Finset.Icc a b, f s = ∑ k ∈ Finset.range (b + 1 - a), f ((a : ℝ) + (k : ℝ)) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add]

/-- **Lemma A.1, Part (1):** If `f : ℝ → ℝ` is antitone on `[a, b + 1]` for
natural numbers `a ≤ b`, then `∫ v in (a : ℝ)..((b : ℝ) + 1), f v ≤ ∑ s ∈ Finset.Icc a b, f s`. -/
theorem sum_ge_integral_of_antitoneOn {a b : ℕ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Icc (a : ℝ) ((b : ℝ) + 1))) :
    ∫ v in (a : ℝ)..((b : ℝ) + 1), f v ≤ ∑ s ∈ Finset.Icc a b, f s := by
  have hcast := cast_add_sub_one hab
  have hle := (by rwa [hcast] :
    AntitoneOn f (Set.Icc (a : ℝ) ((a : ℝ) + ((b + 1 - a : ℕ) : ℝ)))).integral_le_sum
  rw [hcast] at hle; exact hle.trans_eq (sum_Icc_eq_sum_range_add a b f).symm

private lemma sum_le_integral_of_antitoneOn_Icc {a b : ℕ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Icc ((a : ℝ) - 1) (b : ℝ))) :
    ∑ s ∈ Finset.Icc a b, f s ≤ ∫ v in ((a : ℝ) - 1)..(b : ℝ), f v := by
  have hx₀ : ((a : ℝ) - 1) + ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) := by linarith [cast_add_sub_one hab]
  have hle := (by rwa [hx₀] :
    AntitoneOn f (Set.Icc ((a : ℝ) - 1) (((a : ℝ) - 1) + ((b + 1 - a : ℕ) : ℝ)))).sum_le_integral
  rw [hx₀] at hle; refine (Eq.le ?_).trans hle
  rw [sum_Icc_eq_sum_range_add]; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring

private lemma sum_le_integral_of_monotoneOn_Icc {a b : ℕ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Icc (a : ℝ) ((b : ℝ) + 1))) :
    ∑ s ∈ Finset.Icc a b, f s ≤ ∫ v in (a : ℝ)..((b : ℝ) + 1), f v := by
  have hx₀ := cast_add_sub_one hab
  have hle := (by rwa [hx₀] :
    MonotoneOn f (Set.Icc (a : ℝ) ((a : ℝ) + ((b + 1 - a : ℕ) : ℝ)))).sum_le_integral
  rw [hx₀] at hle; exact (Eq.le (sum_Icc_eq_sum_range_add a b f)).trans hle

private lemma integral_nonneg_of_nonnegOn {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc u v, 0 ≤ f x) : 0 ≤ ∫ x in u..v, f x := by
  rw [intervalIntegral.integral_of_le huv]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ hf x ⟨hx.1.le, hx.2⟩

private lemma integral_split_at {u m v : ℝ} (hum : u ≤ m) (hmv : m ≤ v) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume u v) :
    (∫ x in u..m, f x) + (∫ x in m..v, f x) = ∫ x in u..v, f x :=
  intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [Set.uIcc_of_le hum, Set.uIcc_of_le (hum.trans hmv)]; exact Set.Icc_subset_Icc_right hmv))
    (hint.mono_set (by
      rw [Set.uIcc_of_le hmv, Set.uIcc_of_le (hum.trans hmv)]; exact Set.Icc_subset_Icc_left hum))

/-- **Lemma A.1, Part (2):** If `f : ℝ → ℝ` is nonnegative on `[a - 1, b + 1]`,
antitone on `[a - 1, c]`, and monotone on `[c, b + 1]` for natural numbers `a ≤ b` and a turning
point `c : ℝ`, then `∑ s ∈ Finset.Icc a b, f s ≤ ∫ v in ((a : ℝ) - 1)..((b : ℝ) + 1), f v`. -/
theorem sum_le_integral_of_antitoneOn_monotoneOn {a b : ℕ} (hab : a ≤ b) {c : ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ v ∈ Set.Icc ((a : ℝ) - 1) ((b : ℝ) + 1), 0 ≤ f v)
    (hf_anti : AntitoneOn f (Set.Icc ((a : ℝ) - 1) c))
    (hf_mono : MonotoneOn f (Set.Icc c ((b : ℝ) + 1))) :
    ∑ s ∈ Finset.Icc a b, f s ≤ ∫ v in ((a : ℝ) - 1)..((b : ℝ) + 1), f v := by
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hle_ab : (a : ℝ) - 1 ≤ (b : ℝ) + 1 := by linarith
  have hint_full : IntervalIntegrable f volume ((a : ℝ) - 1) ((b : ℝ) + 1) := by
    by_cases hca : c ≤ (a : ℝ) - 1
    · exact (by rw [Set.uIcc_of_le hle_ab]; exact hf_mono.mono (Set.Icc_subset_Icc_left hca) :
        MonotoneOn f (Set.uIcc ((a : ℝ) - 1) ((b : ℝ) + 1))).intervalIntegrable
    · push Not at hca; by_cases hcb : (b : ℝ) + 1 ≤ c
      · exact (by rw [Set.uIcc_of_le hle_ab]; exact hf_anti.mono (Set.Icc_subset_Icc_right hcb) :
          AntitoneOn f (Set.uIcc ((a : ℝ) - 1) ((b : ℝ) + 1))).intervalIntegrable
      · push Not at hcb
        exact (by rwa [Set.uIcc_of_le hca.le] :
            AntitoneOn f (Set.uIcc ((a : ℝ) - 1) c)).intervalIntegrable.trans
          (by rwa [Set.uIcc_of_le hcb.le] :
            MonotoneOn f (Set.uIcc c ((b : ℝ) + 1))).intervalIntegrable
  by_cases hca : c ≤ (a : ℝ)
  · have hsum := sum_le_integral_of_monotoneOn_Icc hab (hf_mono.mono (Set.Icc_subset_Icc_left hca))
    have hleft := integral_nonneg_of_nonnegOn (by linarith : (a : ℝ) - 1 ≤ a) fun x hx ↦
      hf_nonneg x ⟨hx.1, hx.2.trans (by linarith)⟩
    linarith [integral_split_at (by linarith : (a : ℝ) - 1 ≤ a)
      (by linarith : (a : ℝ) ≤ b + 1) hint_full]
  · push Not at hca; by_cases hbc : (b : ℝ) ≤ c
    · have hsum :=
        sum_le_integral_of_antitoneOn_Icc hab (hf_anti.mono (Set.Icc_subset_Icc_right hbc))
      have hright := integral_nonneg_of_nonnegOn (by linarith : (b : ℝ) ≤ (b : ℝ) + 1) fun x hx ↦
        hf_nonneg x ⟨(by linarith : (a : ℝ) - 1 ≤ (b : ℝ)).trans hx.1, hx.2⟩
      linarith [integral_split_at (by linarith : (a : ℝ) - 1 ≤ b)
        (by linarith : (b : ℝ) ≤ b + 1) hint_full]
    · push Not at hbc; set k : ℕ := ⌊c⌋₊
      have hak : a ≤ k := Nat.le_floor hca.le
      have hak_r : (a : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hak
      have hkc : (k : ℝ) ≤ c := Nat.floor_le ((Nat.cast_nonneg a).trans hca.le)
      have hck1 : c < (k : ℝ) + 1 := Nat.lt_floor_add_one c
      have hkb : k < b := by by_contra hnb; push Not at hnb
                             have : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnb; linarith
      have hk1b : (k : ℝ) + 1 ≤ (b : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hkb); simpa using this
      have hsum_split : ∑ s ∈ Finset.Icc a b, f s =
          (∑ s ∈ Finset.Icc a k, f s) + (∑ s ∈ Finset.Icc (k + 1) b, f s) := by
        have hunion : Finset.Icc a b = Finset.Icc a k ∪ Finset.Icc (k + 1) b := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
          simp only [Finset.mem_Icc] at hs1 hs2; omega)]
      have h1 := sum_le_integral_of_antitoneOn_Icc hak (hf_anti.mono (Set.Icc_subset_Icc_right hkc))
      have h2 := sum_le_integral_of_monotoneOn_Icc (Nat.succ_le_of_lt hkb)
        (hf_mono.mono (Set.Icc_subset_Icc_left (by simp only [Nat.cast_succ]; exact hck1.le)))
      simp only [Nat.cast_succ] at h2
      have hmid := integral_nonneg_of_nonnegOn (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) fun x hx ↦
        hf_nonneg x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hint_sub := hint_full.mono_set (by
        rw [Set.uIcc_of_le (by linarith : (k : ℝ) ≤ (b : ℝ) + 1), Set.uIcc_of_le hle_ab]
        exact Set.Icc_subset_Icc_left (by linarith))
      linarith [integral_split_at (by linarith : (a : ℝ) - 1 ≤ k)
          (by linarith : (k : ℝ) ≤ (b : ℝ) + 1) hint_full,
        integral_split_at (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
          (by linarith : (k : ℝ) + 1 ≤ (b : ℝ) + 1) hint_sub]

end IntegralSumBounds

/-! ### 2. Recurrence Remainders and Convergence Rate Bounds (Proposition 5.1) -/

section ConvergenceRate

/-- Remainder sequence `R(t)` in Proposition 5.1 (`Unconstrained_DGD_with_general_stepsize.tex:645`,
Case 1) for `0 < p < 1`. For `0 ≤ t ≤ 3`, `Finset.Icc 1 (t / 2 - 1)` is empty so the second sum
vanishes. -/
noncomputable def recurrenceRemLtOne (p q C₁ C₂ w A₀ : ℝ) (t : ℕ) : ℝ :=
  Real.exp (-∑ s ∈ Finset.range t, C₁ / ((s : ℝ) + w) ^ p) * A₀ +
    ((w + 1) / w) ^ (p + q) * C₂ *
      Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
      ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / ((s : ℝ) + w) ^ (p + q)

/-- Definitional formula for `recurrenceRemLtOne`. -/
theorem recurrenceRemLtOne_def (p q C₁ C₂ w A₀ : ℝ) (t : ℕ) :
    recurrenceRemLtOne p q C₁ C₂ w A₀ t =
      Real.exp (-∑ s ∈ Finset.range t, C₁ / ((s : ℝ) + w) ^ p) * A₀ +
        ((w + 1) / w) ^ (p + q) * C₂ *
          Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
          ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / ((s : ℝ) + w) ^ (p + q) := by
  unfold recurrenceRemLtOne; rfl

@[simp, grind =] theorem recurrenceRemLtOne_zero (p q C₁ C₂ w A₀ : ℝ) :
    recurrenceRemLtOne p q C₁ C₂ w A₀ 0 = A₀ := by simp [recurrenceRemLtOne_def]

/-- Remainder sequence `R(t)` in Proposition 5.1 (`Unconstrained_DGD_with_general_stepsize.tex:645`,
Case 2) for `p = 1`, defined piecewise across `C₁ < q`, `q = C₁`, and `q < C₁`. -/
noncomputable def recurrenceRemEqOne (q C₁ C₂ w : ℝ) (t : ℕ) : ℝ :=
  let Q := ((w + 1) / w) ^ (1 + q)
  if C₁ < q then w ^ (C₁ - q) / (q - C₁) * (Q * C₂ / ((t : ℝ) + w) ^ C₁)
  else if q = C₁ then Real.log (((t : ℝ) + w) / w) * (Q * C₂ / ((t : ℝ) + w) ^ C₁)
  else 1 / (C₁ - q) * ((w + 1) / w) ^ C₁ * (Q * C₂ / ((t : ℝ) + w + 1) ^ q)

/-- Definitional formula for `recurrenceRemEqOne`. -/
theorem recurrenceRemEqOne_def (q C₁ C₂ w : ℝ) (t : ℕ) :
    recurrenceRemEqOne q C₁ C₂ w t =
      let Q := ((w + 1) / w) ^ (1 + q)
      if C₁ < q then w ^ (C₁ - q) / (q - C₁) * (Q * C₂ / ((t : ℝ) + w) ^ C₁)
      else if q = C₁ then Real.log (((t : ℝ) + w) / w) * (Q * C₂ / ((t : ℝ) + w) ^ C₁)
      else 1 / (C₁ - q) * ((w + 1) / w) ^ C₁ * (Q * C₂ / ((t : ℝ) + w + 1) ^ q) := by
  unfold recurrenceRemEqOne; rfl

@[simp] theorem recurrenceRemEqOne_of_lt {q C₁ : ℝ} (h : C₁ < q) (C₂ w : ℝ) (t : ℕ) :
    recurrenceRemEqOne q C₁ C₂ w t =
      w ^ (C₁ - q) / (q - C₁) * (((w + 1) / w) ^ (1 + q) * C₂ / ((t : ℝ) + w) ^ C₁) := by
  simp [recurrenceRemEqOne_def, h]

@[simp] theorem recurrenceRemEqOne_of_eq {q C₁ : ℝ} (h : q = C₁) (C₂ w : ℝ) (t : ℕ) :
    recurrenceRemEqOne q C₁ C₂ w t =
      Real.log (((t : ℝ) + w) / w) * (((w + 1) / w) ^ (1 + q) * C₂ / ((t : ℝ) + w) ^ C₁) := by
  subst h; simp [recurrenceRemEqOne_def]

@[simp] theorem recurrenceRemEqOne_of_gt {q C₁ : ℝ} (h : q < C₁) (C₂ w : ℝ) (t : ℕ) :
    recurrenceRemEqOne q C₁ C₂ w t =
      1 / (C₁ - q) * ((w + 1) / w) ^ C₁ *
        (((w + 1) / w) ^ (1 + q) * C₂ / ((t : ℝ) + w + 1) ^ q) := by
  simp [recurrenceRemEqOne_def, not_lt.mpr h.le, h.ne]

private lemma rpow_pos_add_nat (k : ℕ) {w : ℝ} (hw : 0 < w) (r : ℝ) : 0 < ((k : ℝ) + w) ^ r :=
  Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) r

private lemma rpow_nonneg_add_nat (k : ℕ) {w : ℝ} (hw : 0 < w) (r : ℝ) : 0 ≤ ((k : ℝ) + w) ^ r :=
  (rpow_pos_add_nat k hw r).le

private lemma cast_pred_add_one {t : ℕ} (ht : 1 ≤ t) : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by
  rw [Nat.cast_sub ht, Nat.cast_one]; ring

private lemma Ico_eq_Icc_sub_one {s t : ℕ} (ht : 1 ≤ t) :
    Finset.Ico s t = Finset.Icc s (t - 1) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma exp_sub_le {x : ℝ} : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]

private lemma div_rpow_add_le_self {c w p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hw : 0 < w) (k : ℕ) :
    c / ((k : ℝ) + w) ^ p ≤ c / w ^ p :=
  div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hw p)
    (Real.rpow_le_rpow hw.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp)

private lemma antitoneOn_div_rpow_add {c w r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {u v : ℝ}
    (hu : 0 < u + w) : AntitoneOn (fun s : ℝ ↦ c / (s + w) ^ r) (Set.Icc u v) :=
  fun _ hx _ hy hxy ↦ div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos (by linarith [hx.1]) r)
    (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith) hr)

private lemma integrable_div_rpow_add {c w r α β : ℝ} (hαβ : α ≤ β) (hαw : 0 < α + w) :
    IntervalIntegrable (fun s : ℝ ↦ c / (s + w) ^ r) volume α β :=
  ContinuousOn.intervalIntegrable fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).rpow_const
      (Or.inl hsw.ne')) (Real.rpow_pos_of_pos hsw r).ne').continuousWithinAt

private lemma integral_div_rpow_add {c w r α β : ℝ} (hr : r ≠ 1) (hαβ : α ≤ β)
    (hαw : 0 < α + w) :
    ∫ s in α..β, c / (s + w) ^ r = c / (1 - r) * ((β + w) ^ (1 - r) - (α + w) ^ (1 - r)) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hderiv : ∀ s ∈ Set.uIcc α β,
      HasDerivAt (fun x : ℝ ↦ c / (1 - r) * (x + w) ^ (1 - r)) (c / (s + w) ^ r) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    refine (((Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl hsw.ne')).comp s
      ((hasDerivAt_id s).add_const w)).const_mul (c / (1 - r))).congr_deriv ?_
    rw [show 1 - r - 1 = -r by ring, Real.rpow_neg hsw.le]; field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv (integrable_div_rpow_add hαβ hαw)]; ring

private lemma integral_div_add {c w α β : ℝ} (hαβ : α ≤ β) (hαw : 0 < α + w) :
    ∫ s in α..β, c / (s + w) = c * (Real.log (β + w) - Real.log (α + w)) := by
  have hderiv : ∀ s ∈ Set.uIcc α β,
      HasDerivAt (fun x : ℝ ↦ c * Real.log (x + w)) (c / (s + w)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs
    refine (((hasDerivAt_id s).add_const w).log (by linarith [hs.1] : s + w ≠ 0)).const_mul c
      |>.congr_deriv ?_
    dsimp only [id_eq]; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (by
    simpa only [Real.rpow_one] using integrable_div_rpow_add (r := 1) hαβ hαw)]; ring

private lemma sum_ge_integral_rpow_add {c w p : ℝ} (hc : 0 ≤ c) (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hw : 0 < w) {a b : ℕ} (hab : a ≤ b) :
    c / (1 - p) * ((((b : ℝ) + 1) + w) ^ (1 - p) - ((a : ℝ) + w) ^ (1 - p)) ≤
      ∑ k ∈ Finset.Icc a b, c / ((k : ℝ) + w) ^ p := by
  have haw : 0 < (a : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hsum := sum_ge_integral_of_antitoneOn hab (antitoneOn_div_rpow_add (w := w) hc hp0.le haw)
  rwa [integral_div_rpow_add hp1 (by exact_mod_cast (by omega : a ≤ b + 1)) haw] at hsum

private lemma exp_neg_sum_div_add_le {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) {a b : ℕ} (hab : a ≤ b) :
    Real.exp (-∑ k ∈ Finset.Icc a b, c / ((k : ℝ) + w)) ≤
      (((a : ℝ) + w) / (((b : ℝ) + 1) + w)) ^ c := by
  have haw : 0 < (a : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hbw : 0 < ((b : ℝ) + 1) + w := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hsum_ge := sum_ge_integral_of_antitoneOn hab
    (antitoneOn_div_rpow_add (w := w) hc zero_le_one haw)
  simp only [Real.rpow_one] at hsum_ge
  rw [integral_div_add (by exact_mod_cast (by omega : a ≤ b + 1)) haw] at hsum_ge
  refine (Real.exp_le_exp.mpr (neg_le_neg hsum_ge)).trans_eq ?_
  rw [Real.rpow_def_of_pos (div_pos haw hbw) c, Real.log_div haw.ne' hbw.ne']; congr 1; ring

private lemma sum_Icc_div_rpow_add_le_integral {w r : ℝ} (hw : 0 < w) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ r ≤
      ∫ v in (0 : ℝ)..((t : ℝ) + 1), 1 / (v + w) ^ r := by
  have h1 : ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ r =
      ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1 + w) ^ r := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
  rcases le_or_gt 0 r with hr | hr
  · have hcast : (0 : ℝ) + ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    have hle := (by
      rw [hcast]; exact antitoneOn_div_rpow_add (w := w) zero_le_one hr (by linarith) :
      AntitoneOn (fun v : ℝ ↦ 1 / (v + w) ^ r)
        (Set.Icc (0 : ℝ) ((0 : ℝ) + ((t + 1 : ℕ) : ℝ)))).sum_le_integral
    rw [hcast] at hle
    have heq : ∑ i ∈ Finset.range (t + 1), 1 / ((0 : ℝ) + ((i + 1 : ℕ) : ℝ) + w) ^ r =
        ∑ i ∈ Finset.range (t + 1), 1 / ((i : ℝ) + 1 + w) ^ r :=
      Finset.sum_congr rfl fun i _ ↦ by congr 2; push_cast; ring
    rw [heq, Finset.sum_range_succ] at hle
    have hlast : 0 ≤ 1 / ((t : ℝ) + 1 + w) ^ r := by
      have := div_nonneg zero_le_one (rpow_nonneg_add_nat (t + 1) hw r)
      push_cast at this; exact this
    rw [h1]; linarith
  · have hmono : MonotoneOn (fun v : ℝ ↦ 1 / (v + w) ^ r)
        (Set.Icc (0 : ℝ) ((t : ℝ) + 1)) := by
      intro x hx y hy hxy; have hxw : 0 < x + w := by linarith [hx.1]
      dsimp only
      rw [one_div, one_div, ← Real.rpow_neg hxw.le, ← Real.rpow_neg (by linarith [hy.1])]
      exact Real.rpow_le_rpow hxw.le (by linarith) (by linarith)
    have hcast : (1 : ℝ) + (t : ℝ) = (t : ℝ) + 1 := by ring
    have hle := (by
      rw [hcast]; exact hmono.mono (Set.Icc_subset_Icc_left zero_le_one) :
      MonotoneOn (fun v : ℝ ↦ 1 / (v + w) ^ r)
        (Set.Icc (1 : ℝ) ((1 : ℝ) + (t : ℝ)))).sum_le_integral
    rw [hcast] at hle
    have hsum_le : ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ r ≤
        ∫ v in (1 : ℝ)..((t : ℝ) + 1), 1 / (v + w) ^ r := by
      refine (Eq.le ?_).trans hle; rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
    have hleft := integral_nonneg_of_nonnegOn (f := fun v : ℝ ↦ 1 / (v + w) ^ r) zero_le_one
      fun x hx ↦ div_nonneg zero_le_one (Real.rpow_pos_of_pos (by linarith [hx.1]) r).le
    linarith [integral_split_at (f := fun v : ℝ ↦ 1 / (v + w) ^ r) zero_le_one
      (by linarith [Nat.cast_nonneg (α := ℝ) t] : (1 : ℝ) ≤ (t : ℝ) + 1)
      (integrable_div_rpow_add (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by linarith))]

private lemma prod_one_sub_le_exp_neg_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (hnonneg : ∀ k ∈ S, 0 ≤ 1 - a k) : ∏ k ∈ S, (1 - a k) ≤ Real.exp (-∑ k ∈ S, a k) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, neg_add, Real.exp_add]
    exact mul_le_mul exp_sub_le (ih fun k hk ↦ hnonneg k (Finset.mem_insert_of_mem hk))
      (Finset.prod_nonneg fun k hk ↦ hnonneg k (Finset.mem_insert_of_mem hk)) (Real.exp_nonneg _)

private lemma prod_le_one_of_bounds {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ k ∈ S, 0 ≤ f k ∧ f k ≤ 1) : ∏ k ∈ S, f k ≤ 1 := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (mul_le_mul (hf x (Finset.mem_insert_self x s)).2
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
      (Finset.prod_nonneg fun k hk ↦ (hf k (Finset.mem_insert_of_mem hk)).1)
      zero_le_one).trans_eq (mul_one 1)

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne n]; have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1r.le

private lemma shift_denom_bound {r C₂ w : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hw : 1 ≤ w) {s : ℕ}
    (hs : 1 ≤ s) :
    C₂ / (((s : ℝ) + w - 1) ^ r) ≤ ((w + 1) / w) ^ r * C₂ / ((s : ℝ) + w) ^ r := by
  have hw_pos : 0 < w := by linarith
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsw1 : 0 < (s : ℝ) + w - 1 := by linarith
  have hsw : 0 < (s : ℝ) + w := by linarith
  have hratio : ((s : ℝ) + w) / ((s : ℝ) + w - 1) ≤ (w + 1) / w := by
    rw [div_le_div_iff₀ hsw1 hw_pos]; nlinarith
  have hrpow := Real.rpow_le_rpow (div_nonneg hsw.le hsw1.le) hratio hr
  rw [Real.div_rpow hsw.le hsw1.le] at hrpow
  have hmul := mul_le_mul_of_nonneg_right hrpow hC₂
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hsw1 r)] at hmul
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hsw1 r) (Real.rpow_pos_of_pos hsw r)]
  linarith [show C₂ * ((s : ℝ) + w) ^ r = ((s : ℝ) + w) ^ r * C₂ by ring]

private lemma recurrence_unroll_exp {p q C₁ C₂ w : ℝ} {A : ℕ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hw : 1 ≤ w) (hstep : C₁ / w ^ p < 1) (hA0 : 0 ≤ A 0)
    (hrec : ∀ t ≥ 1, A t ≤ (1 - C₁ / (((t : ℝ) + w - 1) ^ p)) * A (t - 1) +
      C₂ / (((t : ℝ) + w - 1) ^ (p + q))) :
    ∀ t ≥ 1, A t ≤ Real.exp (-∑ s ∈ Finset.range t, C₁ / ((s : ℝ) + w) ^ p) * A 0 +
      ∑ s ∈ Finset.Icc 1 t, Real.exp (-∑ k ∈ Finset.Ico s t, C₁ / ((k : ℝ) + w) ^ p) *
        (((w + 1) / w) ^ (p + q) * C₂ / ((s : ℝ) + w) ^ (p + q)) := by
  have hw_pos : 0 < w := by linarith
  set Q := ((w + 1) / w) ^ (p + q)
  have hQ_nonneg : 0 ≤ Q := Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _
  intro t ht; induction t, ht using Nat.le_induction with
  | base =>
    have h1 := hrec 1 le_rfl
    simp only [Nat.cast_one, Nat.cast_zero, zero_add, Nat.sub_self, Finset.range_one,
      Finset.sum_singleton, Finset.Icc_self, Finset.Ico_self, Finset.sum_empty, neg_zero,
      Real.exp_zero, one_mul] at h1 ⊢
    rw [show (1 : ℝ) + w - 1 = w by ring] at h1
    have hshift : C₂ / w ^ (p + q) ≤ Q * C₂ / (1 + w) ^ (p + q) := by
      simpa [Q] using shift_denom_bound (add_pos hp hq).le hC₂ hw (s := 1) le_rfl
    nlinarith [exp_sub_le (x := C₁ / w ^ p)]
  | succ m hm ih =>
    have hstep_m := hrec (m + 1) (by omega); simp only [Nat.add_sub_cancel] at hstep_m
    have hcast_m : ((m + 1 : ℕ) : ℝ) + w - 1 = (m : ℝ) + w := by push_cast; ring
    rw [hcast_m] at hstep_m
    have hshift := shift_denom_bound (add_pos hp hq).le hC₂ hw (s := m + 1) (by omega)
    rw [hcast_m] at hshift
    have ha_nonneg : 0 ≤ 1 - C₁ / ((m : ℝ) + w) ^ p := by
      linarith [div_rpow_add_le_self hC₁.le hp.le hw_pos m]
    have hmul := mul_le_mul_of_nonneg_left ih ha_nonneg
    have hterm1 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right exp_sub_le
      (Real.exp_nonneg (-∑ s ∈ Finset.range m, C₁ / ((s : ℝ) + w) ^ p))).trans_eq
      (by rw [← Real.exp_add, ← neg_add, add_comm, ← Finset.sum_range_succ])) hA0
    have hterm2 : (1 - C₁ / ((m : ℝ) + w) ^ p) *
        (∑ s ∈ Finset.Icc 1 m, Real.exp (-∑ k ∈ Finset.Ico s m, C₁ / ((k : ℝ) + w) ^ p) *
          (Q * C₂ / ((s : ℝ) + w) ^ (p + q))) ≤
        ∑ s ∈ Finset.Icc 1 m, Real.exp (-∑ k ∈ Finset.Ico s (m + 1), C₁ / ((k : ℝ) + w) ^ p) *
          (Q * C₂ / ((s : ℝ) + w) ^ (p + q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_; rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (div_nonneg (mul_nonneg hQ_nonneg hC₂) (rpow_nonneg_add_nat s hw_pos _))
      exact (mul_le_mul_of_nonneg_right exp_sub_le (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, Finset.sum_Ico_succ_top (Finset.mem_Icc.mp hs).2]; ring_nf)
    have hsplit_sum : ∑ s ∈ Finset.Icc 1 (m + 1),
        Real.exp (-∑ k ∈ Finset.Ico s (m + 1), C₁ / ((k : ℝ) + w) ^ p) *
          (Q * C₂ / ((s : ℝ) + w) ^ (p + q)) =
        (∑ s ∈ Finset.Icc 1 m, Real.exp (-∑ k ∈ Finset.Ico s (m + 1), C₁ / ((k : ℝ) + w) ^ p) *
          (Q * C₂ / ((s : ℝ) + w) ^ (p + q))) +
        Q * C₂ / (((m + 1 : ℕ) : ℝ) + w) ^ (p + q) := by
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), Finset.Ico_self, Finset.sum_empty, neg_zero,
        Real.exp_zero, one_mul, add_comm]
    rw [hsplit_sum]; linarith [mul_add (1 - C₁ / ((m : ℝ) + w) ^ p)
      (Real.exp (-∑ s ∈ Finset.range m, C₁ / ((s : ℝ) + w) ^ p) * A 0)
      (∑ s ∈ Finset.Icc 1 m, Real.exp (-∑ k ∈ Finset.Ico s m, C₁ / ((k : ℝ) + w) ^ p) *
        (Q * C₂ / ((s : ℝ) + w) ^ (p + q)))]

private lemma rpow_sub_rpow_bounds_mvt {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x)
    (hxy : x ≤ y) :
    (1 - p) * (y - x) / y ^ p ≤ y ^ (1 - p) - x ^ (1 - p) ∧
      y ^ (1 - p) - x ^ (1 - p) ≤ (1 - p) * (y - x) / x ^ p := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hderiv : ∀ u ∈ Set.Icc x y,
        HasDerivAt (fun z : ℝ ↦ z ^ (1 - p)) ((1 - p) * u ^ (-p)) u := fun u hu ↦ by
      have hd := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (hx.trans_le hu.1).ne')
      rwa [show 1 - p - 1 = -p by ring] at hd
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (1 - p))
      (fun u ↦ (1 - p) * u ^ (-p)) hlt (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hderiv u ⟨hu.1.le, hu.2.le⟩)
    have hyx_pos : 0 < y - x := sub_pos.mpr hlt; have hξ_pos : 0 < ξ := hx.trans hξ.1
    have hdiff : y ^ (1 - p) - x ^ (1 - p) = (1 - p) * ξ ^ (-p) * (y - x) :=
      ((eq_div_iff hyx_pos.ne').mp hslope).symm
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hlow : (y ^ p)⁻¹ ≤ ξ ^ (-p) := by
      rw [Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos p) (Real.rpow_le_rpow hξ_pos.le hξ.2.le hp0.le)
    have hhigh : ξ ^ (-p) ≤ (x ^ p)⁻¹ := by
      rw [Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_le_rpow hx.le hξ.1.le hp0.le)
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow h1p.le) hyx_pos.le
      linarith [show (1 - p) * (y ^ p)⁻¹ * (y - x) = (1 - p) * (y - x) / y ^ p by ring]
    · rw [hdiff]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh h1p.le) hyx_pos.le
      linarith [show (1 - p) * (x ^ p)⁻¹ * (y - x) = (1 - p) * (y - x) / x ^ p by ring]

private lemma integrable_exp_rpow_mul_rpow {c w r q α β : ℝ} (hαβ : α ≤ β) (hαw : 0 < α + w) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (c * (s + w) ^ r) * (s + w) ^ q) volume α β :=
  ContinuousOn.intervalIntegrable fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hsw.ne'))) |>.mul
      ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hsw.ne'))).continuousWithinAt

private lemma ibp_exp_rpow_bound {p q C₁ w α β : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hC₁ : 0 < C₁) (hαβ : α ≤ β) (hαw : 0 < α + w) :
    ∫ s in α..β, Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) / (s + w) ^ (p + q) ≤
      1 / C₁ * Real.exp (C₁ / (1 - p) * (β + w) ^ (1 - p)) * (α + w) ^ (-q) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let u : ℝ → ℝ := fun s ↦ Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) / C₁
  let u' : ℝ → ℝ := fun s ↦ Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) * (s + w) ^ (-p)
  let v : ℝ → ℝ := fun s ↦ (s + w) ^ (-q); let v' : ℝ → ℝ := fun s ↦ -q * (s + w) ^ (-(q + 1))
  have hu : ∀ s ∈ Set.uIcc α β, HasDerivAt u (u' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    refine ((((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hsw.ne')).comp s
      ((hasDerivAt_id s).add_const w)).const_mul (C₁ / (1 - p))).exp.div_const C₁).congr_deriv ?_
    dsimp only [u', Function.comp_apply, id_eq]; rw [show 1 - p - 1 = -p by ring]; field_simp
  have hv : ∀ s ∈ Set.uIcc α β, HasDerivAt v (v' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    refine ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hsw.ne')).comp s
      ((hasDerivAt_id s).add_const w)).congr_deriv ?_
    dsimp only [v']; rw [show -q - 1 = -(q + 1) by ring]; ring
  have hv'_int : IntervalIntegrable v' volume α β := ContinuousOn.intervalIntegrable fun s hs ↦ by
    rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
    exact (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).rpow_const
      (Or.inl hsw.ne'))).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (integrable_exp_rpow_mul_rpow hαβ hαw) hv'_int
  have hcongr_lhs := intervalIntegral.integral_congr (a := α) (b := β) (μ := volume)
    (f := fun s ↦ Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) / (s + w) ^ (p + q))
    (g := fun s ↦ u' s * v s) fun s hs ↦ by
      rw [Set.uIcc_of_le hαβ] at hs; have hsw : 0 < s + w := by linarith [hs.1]
      dsimp only [u', v]
      rw [div_eq_mul_inv, ← Real.rpow_neg hsw.le, mul_assoc, ← Real.rpow_add hsw]; ring_nf
  have hcongr_rhs : ∫ s in α..β, u s * v' s =
      -(q / C₁) * ∫ s in α..β,
        Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) * (1 / (s + w) ^ (q + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le hαβ] at hs
    have hsw : 0 < s + w := by linarith [hs.1]
    dsimp only [u, v']; rw [Real.rpow_neg hsw.le]; ring
  set Eβ := Real.exp (C₁ / (1 - p) * (β + w) ^ (1 - p))
  have hint_dom : ∫ s in α..β,
      Real.exp (C₁ / (1 - p) * (s + w) ^ (1 - p)) * (1 / (s + w) ^ (q + 1)) ≤
      ∫ s in α..β, Eβ * (1 / (s + w) ^ (q + 1)) := by
    refine intervalIntegral.integral_mono_on hαβ
      ((integrable_exp_rpow_mul_rpow (c := C₁ / (1 - p)) (r := 1 - p) (q := -(q + 1)) hαβ hαw).congr
        fun s hs ↦ by
          rw [Set.uIoc_of_le hαβ] at hs; rw [Real.rpow_neg (by linarith [hs.1]), one_div])
      ((integrable_div_rpow_add (c := 1) (r := q + 1) hαβ hαw).const_mul Eβ) fun s hs ↦ ?_
    have hsw : 0 < s + w := by linarith [hs.1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hsw.le (by linarith [hs.2]) h1p.le) (div_nonneg hC₁.le h1p.le)))
      (div_nonneg zero_le_one (Real.rpow_pos_of_pos hsw _).le)
  rw [intervalIntegral.integral_const_mul,
    integral_div_rpow_add (by linarith : q + 1 ≠ 1) hαβ hαw, show 1 - (q + 1) = -q by ring]
    at hint_dom
  have hstep1 := mul_le_mul_of_nonneg_left hint_dom (div_nonneg hq.le hC₁.le)
  have huα := mul_nonneg (div_nonneg (Real.exp_nonneg (C₁ / (1 - p) * (α + w) ^ (1 - p))) hC₁.le)
    (Real.rpow_nonneg hαw.le (-q))
  have hcancel : u β * v β - u α * v α -
      -(q / C₁) * (Eβ * (1 / -q * ((β + w) ^ (-q) - (α + w) ^ (-q)))) =
      1 / C₁ * Eβ * (α + w) ^ (-q) - u α * v α := by
    dsimp only [u, v, Eβ]; field_simp [hq.ne', hC₁.ne']; ring
  linarith

private lemma integral_exp_rpow_ge_of_antitoneOn_monotoneOn {p q C₁ w : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hC₁ : 0 < C₁) {a b : ℕ} (hab : a ≤ b)
    (haw : 0 < (a : ℝ) - 1 + w) :
    ∑ s ∈ Finset.Icc a b,
      Real.exp (C₁ / (1 - p) * ((s : ℝ) + w) ^ (1 - p)) / ((s : ℝ) + w) ^ (p + q) ≤
      ∫ v in ((a : ℝ) - 1)..((b : ℝ) + 1),
        Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) / (v + w) ^ (p + q) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1; have hpq : 0 < p + q := add_pos hp0 hq
  let f : ℝ → ℝ := fun v ↦ Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) / (v + w) ^ (p + q)
  let c : ℝ := ((p + q) / C₁) ^ (1 / (1 - p)) - w
  have hf_deriv : ∀ v : ℝ, 0 < v + w → HasDerivAt f
      (Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) *
        (v + w) ^ (-(p + q + 1)) * (C₁ * (v + w) ^ (1 - p) - (p + q))) v := fun v hvw ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x + w) 1 v := (hasDerivAt_id v).add_const w
    have hd_exp := (((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hvw.ne')).comp v
      hd1).const_mul (C₁ / (1 - p))).exp
    have hd_den := (Real.hasDerivAt_rpow_const (p := p + q) (Or.inl hvw.ne')).comp v hd1
    have hden_ne : (v + w) ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos hvw _).ne'
    refine (hd_exp.div hd_den hden_ne).congr_deriv ?_; dsimp only [Function.comp_apply]
    rw [show 1 - p - 1 = -p by ring]
    have hsub1 : (v + w) ^ (-(p + q + 1)) * (v + w) ^ (1 - p) =
        (v + w) ^ (-p) * ((v + w) ^ (p + q))⁻¹ := by
      rw [← Real.rpow_neg hvw.le, ← Real.rpow_add hvw, ← Real.rpow_add hvw]; congr 1; ring
    have hsub2 : (v + w) ^ (-(p + q + 1)) =
        (v + w) ^ (p + q - 1) * (((v + w) ^ (p + q)) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast ((v + w) ^ (p + q)) 2, ← Real.rpow_mul hvw.le,
        ← Real.rpow_neg hvw.le, ← Real.rpow_add hvw]; congr 1; ring
    have hnum : (Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) *
          (C₁ / (1 - p) * ((1 - p) * (v + w) ^ (-p) * 1)) * (v + w) ^ (p + q) -
        Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) *
          ((p + q) * (v + w) ^ (p + q - 1) * 1)) / ((v + w) ^ (p + q)) ^ 2 =
        Real.exp (C₁ / (1 - p) * (v + w) ^ (1 - p)) *
          (C₁ * ((v + w) ^ (-p) * ((v + w) ^ (p + q))⁻¹) -
            (p + q) * ((v + w) ^ (p + q - 1) * (((v + w) ^ (p + q)) ^ 2)⁻¹)) := by
      field_simp [h1p.ne', hden_ne]
    rw [hnum, ← hsub1, ← hsub2]; ring
  have hc_pow : (c + w) ^ (1 - p) = (p + q) / C₁ := by
    dsimp only [c]; rw [sub_add_cancel, ← Real.rpow_mul (div_nonneg hpq.le hC₁.le),
      one_div_mul_cancel h1p.ne', Real.rpow_one]
  refine sum_le_integral_of_antitoneOn_monotoneOn hab (c := c)
    (fun v hv ↦ div_nonneg (Real.exp_nonneg _) (Real.rpow_pos_of_pos (by linarith [hv.1]) _).le)
    (antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun v hv ↦ (hf_deriv v (by linarith [hv.1])).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hf_deriv v (by
        rw [interior_Icc] at hv; linarith [hv.1])).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [interior_Icc] at hv; have hvw : 0 < v + w := by linarith [hv.1]
        rw [(hf_deriv v hvw).deriv]
        have hp1 := Real.rpow_le_rpow hvw.le (by linarith [hv.2] : v + w ≤ c + w) h1p.le
        rw [hc_pow] at hp1
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hvw.le _))
          (by linarith [(le_div_iff₀ hC₁).mp hp1])))
    (by
      have hcw : 0 < c + w := by
        dsimp only [c]; rw [sub_add_cancel]; exact Real.rpow_pos_of_pos (div_pos hpq hC₁) _
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun v hv ↦ (hf_deriv v (by linarith [hv.1])).continuousAt.continuousWithinAt)
        (fun v hv ↦ (hf_deriv v (by
          rw [interior_Icc] at hv; linarith [hv.1])).differentiableAt.differentiableWithinAt)
        (fun v hv ↦ by
          rw [interior_Icc] at hv; have hvw : 0 < v + w := by linarith [hv.1]
          rw [(hf_deriv v hvw).deriv]
          have hp1 := Real.rpow_le_rpow hcw.le (by linarith [hv.1] : c + w ≤ v + w) h1p.le
          rw [hc_pow] at hp1
          exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hvw.le _))
            (by linarith [(div_le_iff₀ hC₁).mp hp1])))

/-- **Proposition 5.1, Case 1 (`Unconstrained_DGD_with_general_stepsize.tex:645`, Eq. (5.1),
`0 < p < 1`):**
If `A(t) ≤ (1 - C₁ / (t + w - 1)^p) * A(t - 1) + C₂ / (t + w - 1)^(p + q)` for all `t ≥ 1`
with `0 < p < 1`, `0 < q`, `0 < C₁`, `0 ≤ C₂`, `1 ≤ w`, `C₁ / w ^ p < 1`, `0 ≤ A 0`, and
`0 < (t / 2 : ℝ) + w - 1`, then
`A t ≤ (((w + 1) / w) ^ (p + q) * C₂ / C₁ * Real.exp (C₁ / w ^ p)) *`
`(((t / 2 : ℕ) : ℝ) + w - 1) ^ (-q) + recurrenceRemLtOne p q C₁ C₂ w (A 0) t`. -/
theorem recurrence_rate_lt_one {p q C₁ C₂ w : ℝ} {A : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hw : 1 ≤ w) (hstep : C₁ / w ^ p < 1)
    (hA0 : 0 ≤ A 0) (hrec : ∀ t ≥ 1, A t ≤ (1 - C₁ / (((t : ℝ) + w - 1) ^ p)) * A (t - 1) +
      C₂ / (((t : ℝ) + w - 1) ^ (p + q))) (t : ℕ)
    (htw : 0 < ((t / 2 : ℕ) : ℝ) + w - 1) :
    A t ≤ (((w + 1) / w) ^ (p + q) * C₂ / C₁ * Real.exp (C₁ / w ^ p)) *
      (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-q) + recurrenceRemLtOne p q C₁ C₂ w (A 0) t := by
  set Q := ((w + 1) / w) ^ (p + q); have hw_pos : 0 < w := by linarith
  have hQ_nonneg : 0 ≤ Q := Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [recurrenceRemLtOne_zero]
    linarith [mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hQ_nonneg hC₂) hC₁.le)
      (Real.exp_nonneg (C₁ / w ^ p))) (Real.rpow_nonneg htw.le (-q))]
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hunroll := recurrence_unroll_exp hp0 hq hC₁ hC₂ hw hstep hA0 hrec t ht1
    have hexp_tail : ∀ s ∈ Finset.Icc 1 t,
        Real.exp (-∑ k ∈ Finset.Ico s t, C₁ / ((k : ℝ) + w) ^ p) ≤
          Real.exp (-C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p))) := by
      intro s hs; rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs).2 with rfl | hslt
      · simp
      · rw [Ico_eq_Icc_sub_one ht1]
        have hsum_ge :=
          sum_ge_integral_rpow_add hC₁.le hp0 hp1.ne hw_pos (Nat.le_sub_one_of_lt hslt)
        rw [cast_pred_add_one ht1] at hsum_ge
        exact Real.exp_le_exp.mpr (by linarith [show -C₁ / (1 - p) *
          (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p)) =
          -(C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p))) by ring])
    let g : ℕ → ℝ := fun s ↦
      Real.exp (-C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p))) *
        (Q * C₂ / ((s : ℝ) + w) ^ (p + q))
    have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg hQ_nonneg hC₂) (rpow_nonneg_add_nat s hw_pos _))
    have hsum_g : ∑ s ∈ Finset.Icc 1 t,
        Real.exp (-∑ k ∈ Finset.Ico s t, C₁ / ((k : ℝ) + w) ^ p) *
          (Q * C₂ / ((s : ℝ) + w) ^ (p + q)) ≤
        (∑ s ∈ Finset.Icc 1 (t / 2 - 1), g s) + (∑ s ∈ Finset.Icc (t / 2) t, g s) := by
      refine (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right (hexp_tail s hs)
        (div_nonneg (mul_nonneg hQ_nonneg hC₂) (rpow_nonneg_add_nat s hw_pos _))).trans ?_
      rcases Nat.eq_zero_or_pos (t / 2) with hhalf | hhalf
      · have hemp : Finset.Icc 1 (t / 2 - 1) = ∅ := by rw [hhalf]; rfl
        rw [hemp, hhalf, Finset.sum_empty, zero_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega) fun s _ _ ↦ hg_nonneg s
      · have hunion : Finset.Icc 1 t = Finset.Icc 1 (t / 2 - 1) ∪ Finset.Icc (t / 2) t := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
          simp only [Finset.mem_Icc] at hs1 hs2; omega)]
    have hJ1 : ∑ s ∈ Finset.Icc 1 (t / 2 - 1), g s ≤
        Q * C₂ * Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
          ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / ((s : ℝ) + w) ^ (p + q) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsmem := Finset.mem_Icc.mp hs; have hhalf_ge : 2 ≤ t / 2 := by omega
      have hs_le : (s : ℝ) ≤ ((t / 2 : ℕ) : ℝ) - 1 := by
        have : (s : ℝ) ≤ ((t / 2 - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsmem.2
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have hsw_pos := rpow_pos_add_nat s hw_pos 1; rw [Real.rpow_one] at hsw_pos
      have hx_pos : 0 < ((t / 2 : ℕ) : ℝ) - 1 + w := by linarith
      have hy_pos : 0 < (t : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hxy : ((t / 2 : ℕ) : ℝ) - 1 + w ≤ (t : ℝ) + w := by
        have : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.div_le_self t 2); linarith
      have hpow_s := Real.rpow_le_rpow hsw_pos.le
        (by linarith : (s : ℝ) + w ≤ ((t / 2 : ℕ) : ℝ) - 1 + w) h1p.le
      have hmvt := (rpow_sub_rpow_bounds_mvt hp0 hp1 hx_pos hxy).1
      have hgap : (t : ℝ) / 2 ≤ ((t : ℝ) + w) - (((t / 2 : ℕ) : ℝ) - 1 + w) := by
        have h2 : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 2
        linarith
      have hlow : C₁ * (t : ℝ) / (2 * ((t : ℝ) + w) ^ p) ≤
          C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p)) := by
        have hden_pos : 0 < ((t : ℝ) + w) ^ p := Real.rpow_pos_of_pos hy_pos p
        have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap h1p.le) hden_pos.le
        have hm2 := mul_le_mul_of_nonneg_left
          (by linarith : (1 - p) * ((t : ℝ) / 2) / ((t : ℝ) + w) ^ p ≤
            ((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p)) (div_nonneg hC₁.le h1p.le)
        refine (Eq.le ?_).trans hm2; field_simp [h1p.ne', hden_pos.ne']
      have hexp_le :
          Real.exp (-C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p))) ≤
          Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) := by
        rw [neg_div, neg_div, neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hlow)
      dsimp only [g]
      rw [show Q * C₂ * Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
          (1 / ((s : ℝ) + w) ^ (p + q)) =
          Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
            (Q * C₂ / ((s : ℝ) + w) ^ (p + q)) by ring]
      exact mul_le_mul_of_nonneg_right hexp_le
        (div_nonneg (mul_nonneg hQ_nonneg hC₂) (rpow_nonneg_add_nat s hw_pos _))
    have hJ2 : ∑ s ∈ Finset.Icc (t / 2) t, g s ≤
        (Q * C₂ / C₁ * Real.exp (C₁ / w ^ p)) * (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-q) := by
      have hfact : ∑ s ∈ Finset.Icc (t / 2) t, g s =
          Q * C₂ * Real.exp (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p)) *
            ∑ s ∈ Finset.Icc (t / 2) t,
              Real.exp (C₁ / (1 - p) * ((s : ℝ) + w) ^ (1 - p)) / ((s : ℝ) + w) ^ (p + q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [g]
        rw [show -C₁ / (1 - p) * (((t : ℝ) + w) ^ (1 - p) - ((s : ℝ) + w) ^ (1 - p)) =
          (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p)) +
            (C₁ / (1 - p) * ((s : ℝ) + w) ^ (1 - p)) by ring, Real.exp_add]; ring
      rw [hfact]; have haw' : 0 < ((t / 2 : ℕ) : ℝ) - 1 + w := by linarith
      have hint_sum := integral_exp_rpow_ge_of_antitoneOn_monotoneOn hp0 hp1 hq hC₁
        (Nat.div_le_self t 2) haw'
      have hhalf_le : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.div_le_self t 2)
      have hibp := ibp_exp_rpow_bound (α := ((t / 2 : ℕ) : ℝ) - 1) (β := (t : ℝ) + 1)
        hp0 hp1 hq hC₁ (by linarith) haw'
      have hcomb := mul_le_mul_of_nonneg_left (hint_sum.trans hibp)
        (mul_nonneg (mul_nonneg hQ_nonneg hC₂)
          (Real.exp_nonneg (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p))))
      have htw_pos : 0 < (t : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hmvt_top := (rpow_sub_rpow_bounds_mvt hp0 hp1 htw_pos
        (by linarith : (t : ℝ) + w ≤ (t : ℝ) + 1 + w)).2
      rw [show (1 - p) * (((t : ℝ) + 1 + w) - ((t : ℝ) + w)) = 1 - p by ring] at hmvt_top
      have hgap_top := hmvt_top.trans (div_rpow_add_le_self h1p.le hp0.le hw_pos t)
      have hexp_top : Real.exp (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p)) *
          Real.exp (C₁ / (1 - p) * ((t : ℝ) + 1 + w) ^ (1 - p)) ≤ Real.exp (C₁ / w ^ p) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hgap_top (div_nonneg hC₁.le h1p.le)
        refine (Eq.le ?_).trans (hmul.trans (Eq.le ?_))
        · ring
        · field_simp [h1p.ne']
      rw [show ((t / 2 : ℕ) : ℝ) - 1 + w = ((t / 2 : ℕ) : ℝ) + w - 1 by ring] at hcomb
      have hm_top := mul_le_mul_of_nonneg_right hexp_top (mul_nonneg
        (div_nonneg (mul_nonneg hQ_nonneg hC₂) hC₁.le) (Real.rpow_nonneg htw.le (-q)))
      have hrearr : Q * C₂ * Real.exp (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p)) *
          (1 / C₁ * Real.exp (C₁ / (1 - p) * ((t : ℝ) + 1 + w) ^ (1 - p)) *
            (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-q)) =
          (Real.exp (-C₁ / (1 - p) * ((t : ℝ) + w) ^ (1 - p)) *
            Real.exp (C₁ / (1 - p) * ((t : ℝ) + 1 + w) ^ (1 - p))) *
            (Q * C₂ / C₁ * (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-q)) := by ring
      linarith
    dsimp only [recurrenceRemLtOne]; linarith

/-- **Proposition 5.1, Case 2 (`Unconstrained_DGD_with_general_stepsize.tex:645`, Eq. (5.1),
`p = 1`):**
If `A(t) ≤ (1 - C₁ / (t + w - 1)) * A(t - 1) + C₂ / (t + w - 1)^(1 + q)` for all `t ≥ 1`
with `0 < q`, `0 < C₁`, `0 ≤ C₂`, `1 ≤ w`, `C₁ / w < 1`, and `0 ≤ A 0`, then for all `t : ℕ`,
`A t ≤ (w / ((t : ℝ) + w)) ^ C₁ * A 0 + recurrenceRemEqOne q C₁ C₂ w t`. -/
theorem recurrence_rate_eq_one {q C₁ C₂ w : ℝ} {A : ℕ → ℝ} (hq : 0 < q) (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (hw : 1 ≤ w) (hstep : C₁ / w < 1) (hA0 : 0 ≤ A 0)
    (hrec : ∀ t ≥ 1, A t ≤ (1 - C₁ / ((t : ℝ) + w - 1)) * A (t - 1) +
      C₂ / (((t : ℝ) + w - 1) ^ (1 + q))) (t : ℕ) :
    A t ≤ (w / ((t : ℝ) + w)) ^ C₁ * A 0 + recurrenceRemEqOne q C₁ C₂ w t := by
  set Q := ((w + 1) / w) ^ (1 + q); have hw_pos : 0 < w := by linarith
  have hQ_nonneg : 0 ≤ Q := Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Nat.cast_zero, zero_add, div_self hw_pos.ne', Real.one_rpow, one_mul]
    have hrem0 : 0 ≤ recurrenceRemEqOne q C₁ C₂ w 0 := by
      rcases lt_trichotomy C₁ q with hlt | rfl | hgt
      · rw [recurrenceRemEqOne_of_lt hlt]; simp only [Nat.cast_zero, zero_add]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg hw_pos.le _) (sub_pos.mpr hlt).le)
          (div_nonneg (mul_nonneg hQ_nonneg hC₂) (Real.rpow_pos_of_pos hw_pos C₁).le)
      · rw [recurrenceRemEqOne_of_eq rfl]; simp [div_self hw_pos.ne']
      · rw [recurrenceRemEqOne_of_gt hgt]; simp only [Nat.cast_zero, zero_add]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (sub_pos.mpr hgt).le)
            (Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _))
          (div_nonneg (mul_nonneg hQ_nonneg hC₂)
            (Real.rpow_pos_of_pos (by linarith : 0 < w + 1) q).le)
    linarith
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hunroll := recurrence_unroll_exp zero_lt_one hq hC₁ hC₂ hw
      (by simpa only [Real.rpow_one] using hstep) hA0
      (fun s hs ↦ by simpa only [Real.rpow_one] using hrec s hs) t ht1
    simp only [Real.rpow_one] at hunroll
    have hfirst : Real.exp (-∑ s ∈ Finset.range t, C₁ / ((s : ℝ) + w)) * A 0 ≤
        (w / ((t : ℝ) + w)) ^ C₁ * A 0 := by
      refine mul_le_mul_of_nonneg_right ?_ hA0
      have hrng : Finset.range t = Finset.Icc 0 (t - 1) := by
        ext s; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrng]
      have hb := exp_neg_sum_div_add_le hC₁.le hw_pos (a := 0) (b := t - 1) (Nat.zero_le _)
      rwa [Nat.cast_zero, zero_add, cast_pred_add_one ht1] at hb
    have htw_pos : 0 < (t : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hsec : ∑ s ∈ Finset.Icc 1 t, Real.exp (-∑ k ∈ Finset.Ico s t, C₁ / ((k : ℝ) + w)) *
          (Q * C₂ / ((s : ℝ) + w) ^ (1 + q)) ≤
        Q * C₂ / ((t : ℝ) + w) ^ C₁ * ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ (1 + q - C₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsw_pos : 0 < (s : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) s]
      have hexp_s : Real.exp (-∑ k ∈ Finset.Ico s t, C₁ / ((k : ℝ) + w)) ≤
          (((s : ℝ) + w) / ((t : ℝ) + w)) ^ C₁ := by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs).2 with rfl | hslt
        · simp [div_self htw_pos.ne']
        · rw [Ico_eq_Icc_sub_one ht1]
          have hb := exp_neg_sum_div_add_le hC₁.le hw_pos (Nat.le_sub_one_of_lt hslt)
          rwa [cast_pred_add_one ht1] at hb
      refine (mul_le_mul_of_nonneg_right hexp_s (div_nonneg (mul_nonneg hQ_nonneg hC₂)
        (rpow_nonneg_add_nat s hw_pos _))).trans (Eq.le ?_)
      rw [Real.div_rpow hsw_pos.le htw_pos.le]
      have hpow_comb : ((s : ℝ) + w) ^ C₁ / ((s : ℝ) + w) ^ (1 + q) =
          1 / ((s : ℝ) + w) ^ (1 + q - C₁) := by
        rw [div_eq_mul_inv, one_div, ← Real.rpow_neg hsw_pos.le, ← Real.rpow_neg hsw_pos.le,
          ← Real.rpow_add hsw_pos]; congr 1; ring
      rw [show ((s : ℝ) + w) ^ C₁ / ((t : ℝ) + w) ^ C₁ * (Q * C₂ / ((s : ℝ) + w) ^ (1 + q)) =
        Q * C₂ / ((t : ℝ) + w) ^ C₁ * (((s : ℝ) + w) ^ C₁ / ((s : ℝ) + w) ^ (1 + q)) by ring,
        hpow_comb]
    have hpre_nonneg := div_nonneg (mul_nonneg hQ_nonneg hC₂) (Real.rpow_pos_of_pos htw_pos C₁).le
    rcases lt_trichotomy C₁ q with hlt | rfl | hgt
    · rw [recurrenceRemEqOne_of_lt hlt]
      have hsum_int := sum_Icc_div_rpow_add_le_integral (r := 1 + q - C₁) hw_pos t
      rw [integral_div_rpow_add (by linarith : 1 + q - C₁ ≠ 1) (by linarith) (by linarith),
        zero_add, show 1 - (1 + q - C₁) = C₁ - q by ring] at hsum_int
      have hqC : 0 < q - C₁ := sub_pos.mpr hlt
      have hbound_sum : ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ (1 + q - C₁) ≤
          w ^ (C₁ - q) / (q - C₁) := by
        have hrew : 1 / (C₁ - q) * (((t : ℝ) + 1 + w) ^ (C₁ - q) - w ^ (C₁ - q)) =
            w ^ (C₁ - q) / (q - C₁) - ((t : ℝ) + 1 + w) ^ (C₁ - q) / (q - C₁) := by
          rw [show C₁ - q = -(q - C₁) by ring]; field_simp [hqC.ne']; ring
        linarith [div_nonneg
          (Real.rpow_pos_of_pos (by linarith : 0 < (t : ℝ) + 1 + w) (C₁ - q)).le hqC.le]
      have hprod := mul_le_mul_of_nonneg_left hbound_sum hpre_nonneg
      linarith [show Q * C₂ / ((t : ℝ) + w) ^ C₁ * (w ^ (C₁ - q) / (q - C₁)) =
        w ^ (C₁ - q) / (q - C₁) * (Q * C₂ / ((t : ℝ) + w) ^ C₁) by ring]
    · rw [recurrenceRemEqOne_of_eq rfl]
      have hanti : AntitoneOn (fun v : ℝ ↦ 1 / (v + w)) (Set.Icc (0 : ℝ) ((0 : ℝ) + (t : ℝ))) := by
        rw [zero_add]; simpa only [Real.rpow_one] using
          antitoneOn_div_rpow_add (w := w) zero_le_one zero_le_one (by linarith)
      have hsum_int := hanti.sum_le_integral
      rw [zero_add, integral_div_add (Nat.cast_nonneg t) (by linarith), zero_add,
        ← Real.log_div htw_pos.ne' hw_pos.ne'] at hsum_int
      have hsum_eq : ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ (1 + C₁ - C₁) =
          ∑ i ∈ Finset.range t, 1 / ((0 : ℝ) + ((i + 1 : ℕ) : ℝ) + w) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 1 + C₁ - C₁ = 1 by ring, Real.rpow_one]; congr 2; push_cast; ring
      rw [hsum_eq] at hsec; have hprod := mul_le_mul_of_nonneg_left hsum_int hpre_nonneg
      linarith [show Q * C₂ / ((t : ℝ) + w) ^ C₁ * Real.log (((t : ℝ) + w) / w) =
        Real.log (((t : ℝ) + w) / w) * (Q * C₂ / ((t : ℝ) + w) ^ C₁) by ring]
    · rw [recurrenceRemEqOne_of_gt hgt]
      have hsum_int := sum_Icc_div_rpow_add_le_integral (r := 1 + q - C₁) hw_pos t
      rw [integral_div_rpow_add (by linarith : 1 + q - C₁ ≠ 1) (by linarith) (by linarith),
        zero_add, show 1 - (1 + q - C₁) = C₁ - q by ring] at hsum_int
      have hC₁q : 0 < C₁ - q := sub_pos.mpr hgt
      have hbound_sum : ∑ s ∈ Finset.Icc 1 t, 1 / ((s : ℝ) + w) ^ (1 + q - C₁) ≤
          ((t : ℝ) + w + 1) ^ (C₁ - q) / (C₁ - q) := by
        have hrew : 1 / (C₁ - q) * (((t : ℝ) + 1 + w) ^ (C₁ - q) - w ^ (C₁ - q)) =
            ((t : ℝ) + w + 1) ^ (C₁ - q) / (C₁ - q) - w ^ (C₁ - q) / (C₁ - q) := by
          rw [show (t : ℝ) + 1 + w = (t : ℝ) + w + 1 by ring]; ring
        linarith [div_nonneg (Real.rpow_nonneg hw_pos.le (C₁ - q)) hC₁q.le]
      have hprod := mul_le_mul_of_nonneg_left hbound_sum hpre_nonneg
      have htw1_pos : 0 < (t : ℝ) + w + 1 := by linarith
      have hratio : ((t : ℝ) + w + 1) / ((t : ℝ) + w) ≤ (w + 1) / w := by
        rw [div_le_div_iff₀ htw_pos hw_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
      have hratio_pow := Real.rpow_le_rpow (div_nonneg htw1_pos.le htw_pos.le) hratio hC₁.le
      have hrewrite : Q * C₂ / ((t : ℝ) + w) ^ C₁ * (((t : ℝ) + w + 1) ^ (C₁ - q) / (C₁ - q)) =
          1 / (C₁ - q) * (((t : ℝ) + w + 1) / ((t : ℝ) + w)) ^ C₁ *
            (Q * C₂ / ((t : ℝ) + w + 1) ^ q) := by
        rw [Real.div_rpow htw1_pos.le htw_pos.le]
        rw [show ((t : ℝ) + w + 1) ^ (C₁ - q) = ((t : ℝ) + w + 1) ^ C₁ / ((t : ℝ) + w + 1) ^ q by
          rw [sub_eq_add_neg, Real.rpow_add htw1_pos, Real.rpow_neg htw1_pos.le, div_eq_mul_inv]]
        field_simp [hC₁q.ne', (Real.rpow_pos_of_pos htw_pos C₁).ne',
          (Real.rpow_pos_of_pos htw1_pos q).ne']
      have hfinal := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio_pow (div_nonneg zero_le_one hC₁q.le))
        (div_nonneg (mul_nonneg hQ_nonneg hC₂) (Real.rpow_pos_of_pos htw1_pos q).le)
      linarith

end ConvergenceRate

/-! ### 3. Super-Polynomial Remainder Decay (Remark A.1) -/

section RemainderDecay

private lemma exists_pos_forall_rpow_mul_exp_neg_rpow_le {M c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ K > 0, ∀ x : ℝ, 1 ≤ x → x ^ M * Real.exp (-c * x ^ α) ≤ K := by
  have hlo := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (-M)
  have hev : ∀ᶠ x : ℝ in atTop, Real.exp (-c * x ^ α) ≤ x ^ (-M) := by
    filter_upwards [hlo.def zero_lt_one, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx; exact hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev; set X := max 1 X₀
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ M * Real.exp (-c * x ^ α)) (Set.Icc 1 X) :=
    fun x hx ↦ by
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ((continuousAt_id.rpow_const (p := M) (Or.inl hx_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_const (y := -c)).mul
          (continuousAt_id.rpow_const (p := α) (Or.inl hx_pos.ne'))))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 (max B 1), by positivity, fun x hx1 ↦ ?_⟩
  by_cases hxX : x ≤ X
  · exact (hB ⟨x, ⟨hx1, hxX⟩, rfl⟩).trans ((le_max_left B 1).trans (le_max_right 1 _))
  · push Not at hxX; have hx_pos : 0 < x := by linarith
    exact ((mul_le_mul_of_nonneg_left (hX₀ x ((le_max_right 1 X₀).trans hxX.le))
      (Real.rpow_nonneg hx_pos.le _)).trans_eq (by rw [← Real.rpow_add hx_pos]; simp)).trans
      (le_max_left 1 _)

/-- **Remark A.1 (`Unconstrained_DGD_with_general_stepsize.tex:1242`):** For `0 < p < 1`, `0 < q`,
`0 < C₁`, `0 ≤ C₂`, `1 ≤ w`, and `0 ≤ A₀`, the remainder `recurrenceRemLtOne p q C₁ C₂ w A₀ t`
decays faster than every power `t ^ (-N)` (`N : ℝ`) as `t → ∞`. -/
theorem recurrenceRemLtOne_superpoly_decay {p q C₁ C₂ w A₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hw : 1 ≤ w) (hA₀ : 0 ≤ A₀) (N : ℝ) :
    ∃ C_N > 0, ∀ t ≥ 1, recurrenceRemLtOne p q C₁ C₂ w A₀ t ≤ C_N * (t : ℝ) ^ (-N) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1; have hw_pos : 0 < w := by linarith
  have hc1 : 0 < C₁ / (1 - p) := div_pos hC₁ h1p
  have hc2 : 0 < C₁ / (2 * (w + 1) ^ p) :=
    div_pos hC₁ (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by linarith) p))
  obtain ⟨K₁, _, hbound1⟩ := exists_pos_forall_rpow_mul_exp_neg_rpow_le (M := N) hc1 h1p
  obtain ⟨K₂, _, hbound2⟩ := exists_pos_forall_rpow_mul_exp_neg_rpow_le (M := N + 1) hc2 h1p
  set Q := ((w + 1) / w) ^ (p + q)
  have hQ_nonneg : 0 ≤ Q := Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _
  set C_N := max 1 (A₀ * Real.exp (C₁ / (1 - p) * w ^ (1 - p)) * K₁ + Q * C₂ * K₂)
  refine ⟨C_N, by positivity, fun t ht1 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hfirst : Real.exp (-∑ s ∈ Finset.range t, C₁ / ((s : ℝ) + w) ^ p) * A₀ ≤
      A₀ * Real.exp (C₁ / (1 - p) * w ^ (1 - p)) * K₁ * (t : ℝ) ^ (-N) := by
    have hrng : Finset.range t = Finset.Icc 0 (t - 1) := by
      ext s; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    have hsum_ge := sum_ge_integral_rpow_add hC₁.le hp0 hp1.ne hw_pos (Nat.zero_le (t - 1))
    rw [Nat.cast_zero, zero_add, cast_pred_add_one ht1] at hsum_ge; rw [hrng]
    have hpow_ge := Real.rpow_le_rpow ht_pos.le (by linarith : (t : ℝ) ≤ (t : ℝ) + w) h1p.le
    have hexp_le : Real.exp (-∑ s ∈ Finset.Icc 0 (t - 1), C₁ / ((s : ℝ) + w) ^ p) ≤
        Real.exp (C₁ / (1 - p) * w ^ (1 - p)) * Real.exp (-(C₁ / (1 - p)) * (t : ℝ) ^ (1 - p)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hpow_ge hc1.le; linarith
    have hsplit_t : Real.exp (-(C₁ / (1 - p)) * (t : ℝ) ^ (1 - p)) =
        ((t : ℝ) ^ N * Real.exp (-(C₁ / (1 - p)) * (t : ℝ) ^ (1 - p))) * (t : ℝ) ^ (-N) := by
      rw [mul_comm ((t : ℝ) ^ N), mul_assoc, ← Real.rpow_add ht_pos]; simp
    have h1 := mul_le_mul_of_nonneg_right hexp_le hA₀; rw [hsplit_t] at h1
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound1 (t : ℝ) ht_ge1)
      (mul_nonneg hA₀ (Real.exp_nonneg (C₁ / (1 - p) * w ^ (1 - p)))))
      (Real.rpow_nonneg ht_pos.le (-N))
    linarith [show Real.exp (C₁ / (1 - p) * w ^ (1 - p)) *
      (((t : ℝ) ^ N * Real.exp (-(C₁ / (1 - p)) * (t : ℝ) ^ (1 - p))) * (t : ℝ) ^ (-N)) * A₀ =
      A₀ * Real.exp (C₁ / (1 - p) * w ^ (1 - p)) *
        ((t : ℝ) ^ N * Real.exp (-(C₁ / (1 - p)) * (t : ℝ) ^ (1 - p))) * (t : ℝ) ^ (-N) by ring]
  have hsecond : Q * C₂ * Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
      (∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / ((s : ℝ) + w) ^ (p + q)) ≤
      Q * C₂ * K₂ * (t : ℝ) ^ (-N) := by
    have hsum_le : ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / ((s : ℝ) + w) ^ (p + q) ≤ (t : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ ?_).trans ?_
      · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
        exact div_le_one_of_le₀ (Real.one_le_rpow (by linarith) (add_pos hp0 hq).le)
          (rpow_nonneg_add_nat s hw_pos _)
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (by omega : t / 2 - 1 + 1 - 1 ≤ t)
    have hpow_le : ((t : ℝ) + w) ^ p ≤ (w + 1) ^ p * (t : ℝ) ^ p :=
      (Real.rpow_le_rpow (by linarith) (by nlinarith) hp0.le).trans_eq
        (Real.mul_rpow (by linarith) ht_pos.le)
    have hexp_arg : C₁ / (2 * (w + 1) ^ p) * (t : ℝ) ^ (1 - p) ≤
        C₁ * (t : ℝ) / (2 * ((t : ℝ) + w) ^ p) := by
      have hden2 : 0 < 2 * ((t : ℝ) + w) ^ p :=
        mul_pos zero_lt_two (rpow_pos_add_nat t hw_pos p)
      refine (Eq.le ?_).trans (div_le_div_of_nonneg_left (mul_nonneg hC₁.le ht_pos.le) hden2
        (by nlinarith : 2 * ((t : ℝ) + w) ^ p ≤ 2 * (w + 1) ^ p * (t : ℝ) ^ p))
      rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_one, Real.rpow_neg ht_pos.le]
      field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < w + 1) p).ne',
        (Real.rpow_pos_of_pos ht_pos p).ne']
    have hexp_le : Real.exp (-(C₁ * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) ≤
        Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p)) := by
      rw [neg_div, neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
    have hsplit_t : (t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p)) =
        ((t : ℝ) ^ (N + 1) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p))) *
          (t : ℝ) ^ (-N) := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
      have hcancel : (t : ℝ) ^ N * (t : ℝ) ^ (-N) = 1 := by rw [← Real.rpow_add ht_pos]; simp
      linarith [show (t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p)) =
        ((t : ℝ) ^ N * (t : ℝ) ^ (-N)) *
          ((t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p))) by
          rw [hcancel]; ring,
        show ((t : ℝ) ^ N * (t : ℝ) ^ (-N)) *
          ((t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p))) =
        ((t : ℝ) ^ N * (t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p))) *
          (t : ℝ) ^ (-N) by ring]
    have hQC₂ : 0 ≤ Q * C₂ := mul_nonneg hQ_nonneg hC₂
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hQC₂) hsum_le
      (Finset.sum_nonneg fun s _ ↦ div_nonneg zero_le_one (rpow_nonneg_add_nat s hw_pos _))
      (mul_nonneg hQC₂ (Real.exp_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hbound2 (t : ℝ) ht_ge1) (Real.rpow_nonneg ht_pos.le (-N))) hQC₂
    rw [show Q * C₂ * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p)) * (t : ℝ) =
      Q * C₂ * ((t : ℝ) * Real.exp (-(C₁ / (2 * (w + 1) ^ p)) * (t : ℝ) ^ (1 - p))) by ring,
      hsplit_t] at h1
    linarith [show Q * C₂ * (K₂ * (t : ℝ) ^ (-N)) = Q * C₂ * K₂ * (t : ℝ) ^ (-N) by ring]
  dsimp only [recurrenceRemLtOne]
  have hcombine := mul_le_mul_of_nonneg_right (le_max_right 1
    (A₀ * Real.exp (C₁ / (1 - p) * w ^ (1 - p)) * K₁ + Q * C₂ * K₂))
    (Real.rpow_nonneg ht_pos.le (-N))
  linarith

end RemainderDecay

/-! ### 4. Exponentially Weighted Recurrence Bounds (Lemma A.2) -/

section ExponentialRecurrence

private lemma exp_recurrence_unroll {p a b w β : ℝ} {B : ℕ → ℝ} (hp : 0 < p) (ha : 0 < a)
    (hw : 0 < w) (hstep : a / w ^ p < 1) (hB0 : B 0 = 0)
    (hrec : ∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w) ^ p) * B t + b * β ^ t / ((t : ℝ) + w) ^ p) :
    ∀ t : ℕ, B (t + 1) ≤
      (∑ j ∈ Finset.range t, (∏ k ∈ Finset.Icc (j + 1) t, (1 - a / ((k : ℝ) + w) ^ p)) *
        (b * β ^ j / ((j : ℝ) + w) ^ p)) + b * β ^ t / ((t : ℝ) + w) ^ p := by
  have ha_nonneg : ∀ k : ℕ, 0 ≤ 1 - a / ((k : ℝ) + w) ^ p := fun k ↦ by
    linarith [div_rpow_add_le_self ha.le hp.le hw k]
  intro t; induction t with
  | zero => have h0 := hrec 0; rw [hB0, mul_zero, zero_add] at h0; simpa using h0
  | succ m ih =>
    have hrec_m := hrec (m + 1); have hmul := mul_le_mul_of_nonneg_left ih (ha_nonneg (m + 1))
    have hsplit : ∑ j ∈ Finset.range (m + 1),
        (∏ k ∈ Finset.Icc (j + 1) (m + 1), (1 - a / ((k : ℝ) + w) ^ p)) *
          (b * β ^ j / ((j : ℝ) + w) ^ p) =
        (∑ j ∈ Finset.range m, (∏ k ∈ Finset.Icc (j + 1) (m + 1), (1 - a / ((k : ℝ) + w) ^ p)) *
          (b * β ^ j / ((j : ℝ) + w) ^ p)) +
        (1 - a / (((m + 1 : ℕ) : ℝ) + w) ^ p) * (b * β ^ m / ((m : ℝ) + w) ^ p) := by
      rw [Finset.sum_range_succ, Finset.Icc_self, Finset.prod_singleton]
    have hsum_eq : (1 - a / (((m + 1 : ℕ) : ℝ) + w) ^ p) *
        (∑ j ∈ Finset.range m, (∏ k ∈ Finset.Icc (j + 1) m, (1 - a / ((k : ℝ) + w) ^ p)) *
          (b * β ^ j / ((j : ℝ) + w) ^ p)) =
        ∑ j ∈ Finset.range m, (∏ k ∈ Finset.Icc (j + 1) (m + 1), (1 - a / ((k : ℝ) + w) ^ p)) *
          (b * β ^ j / ((j : ℝ) + w) ^ p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j + 1 ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
      have hins : Finset.Icc (j + 1) (m + 1) = insert (m + 1) (Finset.Icc (j + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp)]; ring
    rw [hsplit, ← hsum_eq]
    linarith [mul_add (1 - a / (((m + 1 : ℕ) : ℝ) + w) ^ p)
      (∑ j ∈ Finset.range m, (∏ k ∈ Finset.Icc (j + 1) m, (1 - a / ((k : ℝ) + w) ^ p)) *
        (b * β ^ j / ((j : ℝ) + w) ^ p)) (b * β ^ m / ((m : ℝ) + w) ^ p)]

private lemma exp_recurrence_eq_one_partial {a b w β : ℝ} {B : ℕ → ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (hβ0 : 0 ≤ β) (hstep : a / w < 1) (hB0 : B 0 = 0)
    (hrec : ∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w)) * B t + b * β ^ t / ((t : ℝ) + w))
    (t : ℕ) :
    B (t + 1) ≤ ((w + 1) / w) * (∑ j ∈ Finset.range t,
      ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j) +
      b * β ^ t / ((t : ℝ) + w) := by
  have hunroll := exp_recurrence_unroll zero_lt_one ha hw
    (by simpa only [Real.rpow_one] using hstep) hB0
    (fun s ↦ by simpa only [Real.rpow_one] using hrec s) t
  simp only [Real.rpow_one] at hunroll
  have htw1 : 0 < (t : ℝ) + 1 + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hsum : ∑ j ∈ Finset.range t,
      (∏ k ∈ Finset.Icc (j + 1) t, (1 - a / ((k : ℝ) + w))) * (b * β ^ j / ((j : ℝ) + w)) ≤
      ((w + 1) / w) * ∑ j ∈ Finset.range t,
        ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjt : j + 1 ≤ t := by have := Finset.mem_range.mp hj; omega
    have hjw : 0 < (j : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hj1w : 0 < (j : ℝ) + 1 + w := by linarith
    have hprod_le : ∏ k ∈ Finset.Icc (j + 1) t, (1 - a / ((k : ℝ) + w)) ≤
        (((j : ℝ) + 1 + w) / ((t : ℝ) + 1 + w)) ^ a :=
      (prod_one_sub_le_exp_neg_sum (Finset.Icc (j + 1) t) (fun k ↦ a / ((k : ℝ) + w)) fun k _ ↦ by
        have := div_rpow_add_le_self ha.le zero_le_one hw k; simp only [Real.rpow_one] at this
        linarith).trans
        (by have := exp_neg_sum_div_add_le ha.le hw hjt; push_cast at this; exact this)
    have hratio_le : ((j : ℝ) + 1 + w) / ((j : ℝ) + w) ≤ (w + 1) / w := by
      rw [div_le_div_iff₀ hjw hw]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    refine (mul_le_mul_of_nonneg_right hprod_le
      (div_nonneg (mul_nonneg hb (pow_nonneg hβ0 j)) hjw.le)).trans ?_
    rw [Real.div_rpow hj1w.le htw1.le,
      show ((j : ℝ) + 1 + w) ^ a = ((j : ℝ) + 1 + w) * ((j : ℝ) + 1 + w) ^ (a - 1) by
        conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hj1w, Real.rpow_one],
      show ((j : ℝ) + 1 + w) * ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a *
        (b * β ^ j / ((j : ℝ) + w)) = (((j : ℝ) + 1 + w) / ((j : ℝ) + w)) *
          (((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j) by ring]
    exact mul_le_mul_of_nonneg_right hratio_le (mul_nonneg (mul_nonneg
      (div_nonneg (Real.rpow_nonneg hj1w.le _) (Real.rpow_pos_of_pos htw1 a).le) hb)
      (pow_nonneg hβ0 j))
  linarith

/-- **Lemma A.2, Part 1a (`Unconstrained_DGD_with_general_stepsize.tex:1299`, `p = 1`, series
bound):**
For `0 < a`, `0 ≤ b`, `0 < w`, `0 ≤ β < 1`, `a / w < 1`, `B 0 = 0`, and
`∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w)) * B t + b * β ^ t / ((t : ℝ) + w)`, the series
`j ↦ ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j` is summable and, setting
`J = ((w + 1) / w) * ∑' j, ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j`, we have
`B (t + 1) ≤ J * (b * w ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a) + b * β ^ t / ((t : ℝ) + w)`
and hence `B (t + 1) ≤ J * (b * w ^ (a - 1) / ((t : ℝ) + w) ^ a) + b * β ^ t / ((t : ℝ) + w)`. -/
theorem exp_recurrence_bound_eq_one_series {a b w β : ℝ} {B : ℕ → ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hstep : a / w < 1) (hB0 : B 0 = 0)
    (hrec : ∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w)) * B t + b * β ^ t / ((t : ℝ) + w)) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j) ∧
      ∀ t : ℕ,
        let J := ((w + 1) / w) * ∑' j : ℕ, ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j
        B (t + 1) ≤
          J * (b * w ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a) + b * β ^ t / ((t : ℝ) + w) ∧
        B (t + 1) ≤
          J * (b * w ^ (a - 1) / ((t : ℝ) + w) ^ a) + b * β ^ t / ((t : ℝ) + w) := by
  have hwa_pos : 0 < w ^ (a - 1) := Real.rpow_pos_of_pos hw _
  have hsum : Summable (fun j : ℕ ↦ ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j) := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        simp [zero_pow (by simpa using hj : j ≠ 0)]
    · let r := (1 + β) / 2
      have hr0 : 0 < r := by dsimp only [r]; linarith
      have hr1 : r < 1 := by dsimp only [r]; linarith
      have hβr : 0 < β / r := div_pos hβpos hr0; set c := -Real.log (β / r)
      have hc : 0 < c :=
        neg_pos.mpr (Real.log_neg hβr ((div_lt_one hr0).mpr (by dsimp only [r]; linarith)))
      obtain ⟨K, _, hK⟩ :=
        exists_pos_forall_rpow_mul_exp_neg_rpow_le (M := max (a - 1) 0) hc zero_lt_one
      have hw1_pos : 0 < 1 + w := by linarith
      set C := (1 + w) ^ max (a - 1) 0 * (K * (r / β)) / w ^ (a - 1)
      refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (div_nonneg
          (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) _) hwa_pos.le)
          (pow_nonneg hβpos.le j)) (fun j ↦ ?_)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
      have hj1_pos : 0 < (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hbase_le : ((j : ℝ) + 1 + w) ^ (a - 1) ≤
          (1 + w) ^ max (a - 1) 0 * ((j : ℝ) + 1) ^ max (a - 1) 0 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
          ((Real.rpow_le_rpow (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
            (le_max_right _ _)).trans_eq (Real.mul_rpow hw1_pos.le hj1_pos.le))
      have hexp_j : (β / r) ^ j = Real.exp (-c * ((j : ℝ) + 1)) * (r / β) := by
        have h1 : (β / r) ^ j = Real.exp (-c * (j : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβr]; congr 1; dsimp only [c]; ring
        rw [h1, show -c * ((j : ℝ) + 1) = -c * (j : ℝ) + -c by ring, Real.exp_add]
        dsimp only [c]; rw [neg_neg, Real.exp_log hβr]; field_simp [hβpos.ne', hr0.ne']
      have hterm_le : ((j : ℝ) + 1) ^ max (a - 1) 0 * (β / r) ^ j ≤ K * (r / β) := by
        rw [hexp_j, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hr0.le hβpos.le)
        simpa only [Real.rpow_one] using hK ((j : ℝ) + 1) (by linarith)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hbase_le hwa_pos.le)
        (pow_nonneg (div_nonneg hβpos.le hr0.le) j)) (pow_nonneg hr0.le j)
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hterm_le (Real.rpow_nonneg hw1_pos.le (max (a - 1) 0)))
        hwa_pos.le) (pow_nonneg hr0.le j)
      rw [show β ^ j = (β / r) ^ j * r ^ j by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr0.ne')]]
      dsimp only [C] at h2 ⊢
      linarith [show ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * ((β / r) ^ j * r ^ j) =
          ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * (β / r) ^ j * r ^ j by ring,
        show (1 + w) ^ max (a - 1) 0 * ((j : ℝ) + 1) ^ max (a - 1) 0 / w ^ (a - 1) *
          (β / r) ^ j * r ^ j = (1 + w) ^ max (a - 1) 0 *
          (((j : ℝ) + 1) ^ max (a - 1) 0 * (β / r) ^ j) / w ^ (a - 1) * r ^ j by ring]
  refine ⟨hsum, fun t ↦ ?_⟩; dsimp only
  set J := ((w + 1) / w) * ∑' j : ℕ, ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j
  have hpart := exp_recurrence_eq_one_partial ha hb hw hβ0 hstep hB0 hrec t
  have htw_pos : 0 < (t : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have htw1_pos : 0 < (t : ℝ) + 1 + w := by linarith
  have hbound1 : B (t + 1) ≤
      J * (b * w ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a) + b * β ^ t / ((t : ℝ) + w) := by
    have hsum_le := hsum.sum_le_tsum (Finset.range t) fun j _ ↦ mul_nonneg (div_nonneg
      (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) _) hwa_pos.le) (pow_nonneg hβ0 j)
    rw [show ((w + 1) / w) * (∑ j ∈ Finset.range t,
        ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j) =
        (((w + 1) / w) * ∑ j ∈ Finset.range t, ((j : ℝ) + 1 + w) ^ (a - 1) / w ^ (a - 1) * β ^ j) *
          (b * w ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hwa_pos.ne']] at hpart
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by linarith : 0 ≤ w + 1) hw.le))
      (div_nonneg (mul_nonneg hb hwa_pos.le) (Real.rpow_pos_of_pos htw1_pos a).le)]
  refine ⟨hbound1, hbound1.trans ?_⟩
  have hJ_nonneg : 0 ≤ J := mul_nonneg (div_nonneg (by linarith : 0 ≤ w + 1) hw.le)
    (tsum_nonneg fun j ↦ mul_nonneg
      (div_nonneg (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) _) hwa_pos.le)
      (pow_nonneg hβ0 j))
  linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hb hwa_pos.le)
    (Real.rpow_pos_of_pos htw_pos a)
    (Real.rpow_le_rpow htw_pos.le (by linarith : (t : ℝ) + w ≤ (t : ℝ) + 1 + w) ha.le)) hJ_nonneg]

/-- **Lemma A.2, Part 1b (`Unconstrained_DGD_with_general_stepsize.tex:1303`, `p = 1`, explicit
exponential bound):** under the hypotheses of Part 1 and `0 ≤ l ≤ a - 1` with
`β * Real.exp (l / (w + 1)) < 1`,
`B (t + 1) ≤ b * (w + 1) ^ (l + 1) / (w * ((t : ℝ) + 1 + w) ^ (l + 1) *`
`(1 - β * Real.exp (l / (w + 1)))) + b * β ^ t / ((t : ℝ) + w)`
(correcting the inverted prefactor `w * (w + 1) ^ (l - 1)` printed at line 1303 of
`arXiv:2203.09079v2`). -/
theorem exp_recurrence_bound_eq_one {a b w β l : ℝ} {B : ℕ → ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (hβ0 : 0 ≤ β) (_hβ1 : β < 1) (hstep : a / w < 1) (hB0 : B 0 = 0)
    (hrec : ∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w)) * B t + b * β ^ t / ((t : ℝ) + w))
    (hl0 : 0 ≤ l) (hla : l ≤ a - 1) (hlβ : β * Real.exp (l / (w + 1)) < 1) (t : ℕ) :
    B (t + 1) ≤
      b * (w + 1) ^ (l + 1) /
        (w * ((t : ℝ) + 1 + w) ^ (l + 1) * (1 - β * Real.exp (l / (w + 1)))) +
      b * β ^ t / ((t : ℝ) + w) := by
  have hpart := exp_recurrence_eq_one_partial ha hb hw hβ0 hstep hB0 hrec t
  have hw1_pos : 0 < w + 1 := by linarith
  have htw1_pos : 0 < (t : ℝ) + 1 + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
  set r := β * Real.exp (l / (w + 1))
  have hr0 : 0 ≤ r := mul_nonneg hβ0 (Real.exp_nonneg _)
  have hsum_le : ∑ j ∈ Finset.range t,
      ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j ≤
      b * (w + 1) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) * (1 / (1 - r)) := by
    have hterm : ∀ j ∈ Finset.range t,
        ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j ≤
          b * (w + 1) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) * r ^ j := fun j hj ↦ by
      have hjt : j + 1 ≤ t := by have := Finset.mem_range.mp hj; omega
      have hj1w_pos : 0 < (j : ℝ) + 1 + w := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hj1w_le : (j : ℝ) + 1 + w ≤ (t : ℝ) + 1 + w := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hjt; push_cast at this; linarith
      have hexp_rem := Real.rpow_le_rpow hj1w_pos.le hj1w_le (sub_nonneg.mpr hla)
      have hpow_j : ((j : ℝ) + 1 + w) ^ l ≤ (w + 1) ^ l * (Real.exp (l / (w + 1))) ^ j := by
        rw [show (j : ℝ) + 1 + w = (w + 1) * (1 + (j : ℝ) / (w + 1)) by
            field_simp [hw1_pos.ne']; ring, Real.mul_rpow hw1_pos.le (by positivity)]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
          (by linarith [Real.add_one_le_exp ((j : ℝ) / (w + 1))] :
            1 + (j : ℝ) / (w + 1) ≤ Real.exp ((j : ℝ) / (w + 1))) hl0).trans_eq ?_)
          (Real.rpow_nonneg hw1_pos.le l)
        rw [← Real.exp_mul, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (Real.exp_pos _) j, Real.log_exp]; congr 1; ring
      have hfrac_le : ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a ≤
          ((j : ℝ) + 1 + w) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) := by
        rw [show ((j : ℝ) + 1 + w) ^ (a - 1) =
            ((j : ℝ) + 1 + w) ^ l * ((j : ℝ) + 1 + w) ^ (a - 1 - l) by
            rw [← Real.rpow_add hj1w_pos]; congr 1; ring,
          show ((t : ℝ) + 1 + w) ^ a =
            ((t : ℝ) + 1 + w) ^ (l + 1) * ((t : ℝ) + 1 + w) ^ (a - 1 - l) by
            rw [← Real.rpow_add htw1_pos]; congr 1; ring]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_rem (Real.rpow_nonneg hj1w_pos.le l))
          (mul_nonneg (Real.rpow_pos_of_pos htw1_pos _).le
            (Real.rpow_pos_of_pos htw1_pos _).le)).trans_eq
          (mul_div_mul_right _ _ (Real.rpow_pos_of_pos htw1_pos _).ne')
      have hbβ_nonneg : 0 ≤ b * β ^ j := mul_nonneg hb (pow_nonneg hβ0 j)
      have h1 := mul_le_mul_of_nonneg_right hfrac_le hbβ_nonneg
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_j hbβ_nonneg)
        (Real.rpow_pos_of_pos htw1_pos (l + 1)).le
      rw [show ((j : ℝ) + 1 + w) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) * (b * β ^ j) =
        ((j : ℝ) + 1 + w) ^ l * (b * β ^ j) / ((t : ℝ) + 1 + w) ^ (l + 1) by ring] at h1
      rw [show (w + 1) ^ l * (Real.exp (l / (w + 1))) ^ j * (b * β ^ j) /
        ((t : ℝ) + 1 + w) ^ (l + 1) = b * (w + 1) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) * r ^ j by
        dsimp only [r]; rw [mul_pow]; ring] at h2
      linarith [show ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * b * β ^ j =
        ((j : ℝ) + 1 + w) ^ (a - 1) / ((t : ℝ) + 1 + w) ^ a * (b * β ^ j) by ring]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hlβ t)
      (div_nonneg (mul_nonneg hb (Real.rpow_nonneg hw1_pos.le l))
        (Real.rpow_pos_of_pos htw1_pos _).le)
  have hm := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hw1_pos.le hw.le)
  rw [show ((w + 1) / w) * (b * (w + 1) ^ l / ((t : ℝ) + 1 + w) ^ (l + 1) * (1 / (1 - r))) =
      b * (w + 1) ^ (l + 1) /
        (w * ((t : ℝ) + 1 + w) ^ (l + 1) * (1 - β * Real.exp (l / (w + 1)))) by
    dsimp only [r]; rw [Real.rpow_add hw1_pos, Real.rpow_one]
    field_simp [hw.ne', sub_ne_zero.mpr hlβ.ne', (Real.rpow_pos_of_pos htw1_pos (l + 1)).ne']] at hm
  linarith

/-- **Counterexample to the inverted prefactor in Lemma A.2, Part 1b
(`Unconstrained_DGD_with_general_stepsize.tex:1303`):** With `a = 1, b = 1, w = 3 / 2, β = 1 / 2,
l = 0, t = 1` and the exact recurrence `B(0) = 0`,
`B(s + 1) = (1 - a / (s + w)) * B(s) + b * β^s / (s + w)`, we have `B(1) = 2 / 3` and
`B(2) = 3 / 5 = 21 / 35`, whereas the printed upper bound
`b * w * (w + 1) ^ (l - 1) / ((t + 1 + w) ^ (l + 1) * (1 - β * exp (l / (w + 1)))) +`
`b * β^t / (t + w)` evaluates to `19 / 35 < 3 / 5 = B(2)`. -/
theorem exp_recurrence_bound_eq_one_paper_formula_counterexample :
    ∃ (a b w β l : ℝ) (B : ℕ → ℝ) (t : ℕ),
      0 < a ∧ 0 < b ∧ 1 ≤ w ∧ 0 < β ∧ β < 1 ∧ a / w < 1 ∧
      (∀ s, 0 ≤ B s) ∧ B 0 = 0 ∧
      (∀ s, B (s + 1) ≤ (1 - a / ((s : ℝ) + w)) * B s + b * β ^ s / ((s : ℝ) + w)) ∧
      0 ≤ l ∧ l ≤ a - 1 ∧ β * Real.exp (l / (w + 1)) < 1 ∧
      b * w * (w + 1) ^ (l - 1) /
          (((t : ℝ) + 1 + w) ^ (l + 1) * (1 - β * Real.exp (l / (w + 1)))) +
        b * β ^ t / ((t : ℝ) + w) < B (t + 1) := by
  let B : ℕ → ℝ := Nat.rec 0 fun s prev ↦
    (1 - 1 / ((s : ℝ) + 3 / 2)) * prev + 1 * (1 / 2 : ℝ) ^ s / ((s : ℝ) + 3 / 2)
  refine ⟨1, 1, 3 / 2, 1 / 2, 0, B, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, rfl, fun _ ↦ le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro s; induction s with
    | zero => simp [B]
    | succ m ih =>
      dsimp only [B]
      have hm : (0 : ℝ) < (m : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact add_nonneg (mul_nonneg (by rw [sub_nonneg, div_le_one hm]; linarith) ih)
        (div_nonneg (by positivity) hm.le)
  · have hB1 : B 1 = 2 / 3 := by dsimp only [B]; norm_num
    have hB2 : B 2 = 3 / 5 := by
      have : B 2 = (1 - 1 / (((1 : ℕ) : ℝ) + 3 / 2)) * B 1 +
          1 * (1 / 2 : ℝ) ^ 1 / (((1 : ℕ) : ℝ) + 3 / 2) := rfl
      rw [this, hB1]; norm_num
    rw [show (1 : ℕ) + 1 = 2 from rfl, hB2]; norm_num

/-- **Counterexample to the omitted factor `(w + 1) / w` in Lemma A.2, Part 1a
(`Unconstrained_DGD_with_general_stepsize.tex:1299-1301`):** With `a = 1 / 2, b = 1, w = 1,
β = 1 / 100, t = 1` and the exact recurrence `B(0) = 0`,
`B(s + 1) = (1 - a / (s + w)) * B(s) + b * β^s / (s + w)`, we have `B(1) = 1` and
`B(2) = 151 / 200`, whereas the printed series bound using
`J = ∑' j, ((j + w) ^ (a - 1) / w ^ (a - 1)) * β ^ j ≤ 100 / 99` evaluates to at most
`100 / (99 * √2) + 1 / 200 < 151 / 200 = B(2)`. -/
theorem exp_recurrence_bound_eq_one_series_paper_formula_counterexample :
    ∃ (a b w β : ℝ) (B : ℕ → ℝ) (t : ℕ),
      0 < a ∧ 0 < b ∧ 1 ≤ w ∧ 0 < β ∧ β < 1 ∧ a / w < 1 ∧
      (∀ s, 0 ≤ B s) ∧ B 0 = 0 ∧
      (∀ s, B (s + 1) ≤ (1 - a / ((s : ℝ) + w)) * B s + b * β ^ s / ((s : ℝ) + w)) ∧
      (∑' j : ℕ, ((j : ℝ) + w) ^ (a - 1) / w ^ (a - 1) * β ^ j) *
          (b * w ^ (a - 1) / ((t : ℝ) + w) ^ a) + b * β ^ t / ((t : ℝ) + w) < B (t + 1) := by
  let B : ℕ → ℝ := Nat.rec 0 fun s prev ↦
    (1 - (1 / 2 : ℝ) / ((s : ℝ) + 1)) * prev + 1 * (1 / 100 : ℝ) ^ s / ((s : ℝ) + 1)
  refine ⟨1 / 2, 1, 1, 1 / 100, B, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, rfl, fun _ ↦ le_rfl, ?_⟩
  · intro s; induction s with
    | zero => simp [B]
    | succ m ih =>
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact add_nonneg (mul_nonneg (by rw [sub_nonneg, div_le_one hm]; linarith) ih) (by positivity)
  · have hB1 : B 1 = 1 := by dsimp only [B]; norm_num
    have hB2 : B 2 = 151 / 200 := by
      have h : B 2 = (1 - (1 / 2 : ℝ) / (((1 : ℕ) : ℝ) + 1)) * B 1 +
          1 * (1 / 100 : ℝ) ^ 1 / (((1 : ℕ) : ℝ) + 1) := rfl
      rw [h, hB1]; norm_num
    have hterm_le : ∀ j : ℕ, ((j : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) / (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
        (1 / 100 : ℝ) ^ j ≤ (1 / 100 : ℝ) ^ j := fun j ↦ by
      rw [Real.one_rpow, div_one]
      exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num))
    have hsum_geom : Summable (fun j : ℕ ↦ (1 / 100 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_f : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) /
        (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (1 / 100 : ℝ) ^ j) :=
      Summable.of_nonneg_of_le (fun j ↦ by positivity) hterm_le hsum_geom
    have hJ_le : ∑' j : ℕ, ((j : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) /
        (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (1 / 100 : ℝ) ^ j ≤ 100 / 99 :=
      (hsum_f.tsum_le_tsum hterm_le hsum_geom).trans_eq
        (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h400 : (400 : ℝ) < 297 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2]
    have hmul_le : (∑' j : ℕ, ((j : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) /
        (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (1 / 100 : ℝ) ^ j) *
        (1 * (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) / (((1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ)) ≤
        100 / 99 * (1 / Real.sqrt 2) := by
      have hcoeff : 1 * (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) / (((1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) =
          1 / Real.sqrt 2 := by
        rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.one_rpow, mul_one]
      rw [hcoeff]; exact mul_le_mul_of_nonneg_right hJ_le (div_nonneg zero_le_one hsqrt2.le)
    have hlt : 100 / 99 * (1 / Real.sqrt 2) < 3 / 4 := by
      rw [mul_one_div, div_div, div_lt_div_iff₀ (mul_pos (by norm_num) hsqrt2) (by norm_num)]
      linarith
    rw [show (1 : ℕ) + 1 = 2 from rfl, hB2,
      show 1 * (1 / 100 : ℝ) ^ 1 / (((1 : ℕ) : ℝ) + 1) = 1 / 200 by norm_num]
    linarith

/-- **Lemma A.2, Part 2 (`Unconstrained_DGD_with_general_stepsize.tex:1311`, `0 < p < 1`):**
For `0 < p < 1`, `0 < a`, `0 ≤ b`, `0 < w`, `0 ≤ β < 1`, `a / w ^ p < 1`, `B 0 = 0`, and
`∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w) ^ p) * B t + b * β ^ t / ((t : ℝ) + w) ^ p`,
`B (t + 1) ≤ b / (w ^ p * (1 - β)) *`
`(Real.exp (-a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p)) + β ^ (t / 2))`. -/
theorem exp_recurrence_bound_lt_one {p a b w β : ℝ} {B : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hw : 0 < w) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hstep : a / w ^ p < 1)
    (hB0 : B 0 = 0)
    (hrec : ∀ t, B (t + 1) ≤ (1 - a / ((t : ℝ) + w) ^ p) * B t + b * β ^ t / ((t : ℝ) + w) ^ p)
    (t : ℕ) :
    B (t + 1) ≤
      b / (w ^ p * (1 - β)) *
        (Real.exp (-a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p)) + β ^ (t / 2)) := by
  have hunroll := exp_recurrence_unroll hp0 ha hw hstep hB0 hrec t
  let aseq : ℕ → ℝ := fun k ↦ 1 - a / ((k : ℝ) + w) ^ p
  let bseq : ℕ → ℝ := fun j ↦ b * β ^ j / ((j : ℝ) + w) ^ p
  have ha_bounds : ∀ k : ℕ, 0 ≤ aseq k ∧ aseq k ≤ 1 := fun k ↦ by
    have := div_rpow_add_le_self ha.le hp0.le hw k; dsimp only [aseq]
    exact ⟨by linarith, by linarith [div_nonneg ha.le (rpow_nonneg_add_nat k hw p)]⟩
  have hb_bounds : ∀ j : ℕ, 0 ≤ bseq j ∧ bseq j ≤ b / w ^ p * β ^ j := fun j ↦ by
    have hnum := mul_nonneg hb (pow_nonneg hβ0 j); dsimp only [bseq]
    refine ⟨div_nonneg hnum (rpow_nonneg_add_nat j hw p), ?_⟩
    have := div_rpow_add_le_self hnum hp0.le hw j
    linarith [show b * β ^ j / w ^ p = b / w ^ p * β ^ j by ring]
  have hsum_split : ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j =
      (∑ j ∈ Finset.range (t / 2), (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j) +
      (∑ j ∈ Finset.Ico (t / 2) t, (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j) := by
    have hsplit : Finset.range t = Finset.range (t / 2) ∪ Finset.Ico (t / 2) t := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have := Nat.div_le_self t 2; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega)]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hfirst : ∑ j ∈ Finset.range (t / 2), (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j ≤
      b / (w ^ p * (1 - β)) * ∏ k ∈ Finset.Icc (t / 2) t, aseq k := by
    have hprod_le : ∀ j ∈ Finset.range (t / 2),
        ∏ k ∈ Finset.Icc (j + 1) t, aseq k ≤ ∏ k ∈ Finset.Icc (t / 2) t, aseq k := fun j hj ↦ by
      have hj_lt : j + 1 ≤ t / 2 := by rw [Finset.mem_range] at hj; omega
      have hunion : Finset.Icc (j + 1) t = Finset.Ico (j + 1) (t / 2) ∪ Finset.Icc (t / 2) t := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        have := Nat.div_le_self t 2; omega
      rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2; omega)]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (ha_bounds k).1)
        (prod_le_one_of_bounds _ _ fun k _ ↦ ha_bounds k)
    have h1 := Finset.sum_le_sum fun j hj ↦ mul_le_mul (hprod_le j hj) (hb_bounds j).2
      (hb_bounds j).1 (Finset.prod_nonneg fun k _ ↦ (ha_bounds k).1)
    have h2 : ∑ j ∈ Finset.range (t / 2),
        (∏ k ∈ Finset.Icc (t / 2) t, aseq k) * (b / w ^ p * β ^ j) =
        (∏ k ∈ Finset.Icc (t / 2) t, aseq k) * (b / w ^ p) * ∑ j ∈ Finset.range (t / 2), β ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hβ0 hβ1 (t / 2))
      (mul_nonneg (Finset.prod_nonneg (s := Finset.Icc (t / 2) t) fun k _ ↦ (ha_bounds k).1)
        (div_nonneg hb (Real.rpow_pos_of_pos hw p).le))
    rw [show (∏ k ∈ Finset.Icc (t / 2) t, aseq k) * (b / w ^ p) * (1 / (1 - β)) =
      b / (w ^ p * (1 - β)) * ∏ k ∈ Finset.Icc (t / 2) t, aseq k by
      field_simp [h1β.ne', (Real.rpow_pos_of_pos hw p).ne']] at h3
    linarith
  have hsecond : (∑ j ∈ Finset.Ico (t / 2) t, (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j) +
      bseq t ≤ b / (w ^ p * (1 - β)) * β ^ (t / 2) := by
    have hico_le : ∑ j ∈ Finset.Ico (t / 2) t, (∏ k ∈ Finset.Icc (j + 1) t, aseq k) * bseq j ≤
        ∑ j ∈ Finset.Ico (t / 2) t, bseq j := Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (hb_bounds j).1 (prod_le_one_of_bounds _ _ fun k _ ↦ ha_bounds k)
    have hcombine_icc : (∑ j ∈ Finset.Ico (t / 2) t, bseq j) + bseq t =
        ∑ j ∈ Finset.Icc (t / 2) t, bseq j := by
      have hins : Finset.Icc (t / 2) t = insert t (Finset.Ico (t / 2) t) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
        have := Nat.div_le_self t 2; omega
      rw [hins, Finset.sum_insert (by simp), add_comm]
    have hgeom_shift : ∑ j ∈ Finset.Icc (t / 2) t, β ^ j ≤ β ^ (t / 2) * (1 / (1 - β)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp_rw [pow_add]; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hβ0 hβ1 _) (pow_nonneg hβ0 _)
    have h1 : ∑ j ∈ Finset.Icc (t / 2) t, bseq j ≤
        b / w ^ p * ∑ j ∈ Finset.Icc (t / 2) t, β ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hb_bounds j).2
    have h2 := mul_le_mul_of_nonneg_left hgeom_shift (div_nonneg hb (Real.rpow_pos_of_pos hw p).le)
    rw [show b / w ^ p * (β ^ (t / 2) * (1 / (1 - β))) = b / (w ^ p * (1 - β)) * β ^ (t / 2) by
      field_simp [h1β.ne', (Real.rpow_pos_of_pos hw p).ne']] at h2
    linarith
  have hprod_exp : ∏ k ∈ Finset.Icc (t / 2) t, aseq k ≤
      Real.exp (-a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p)) := by
    have h1 := prod_one_sub_le_exp_neg_sum (Finset.Icc (t / 2) t)
      (fun k ↦ a / ((k : ℝ) + w) ^ p) fun k _ ↦ (ha_bounds k).1
    have hsum_ge := sum_ge_integral_rpow_add ha.le hp0 hp1.ne hw (Nat.div_le_self t 2)
    have hy_pos : 0 < (t : ℝ) + 1 + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hxy : ((t / 2 : ℕ) : ℝ) + w ≤ (t : ℝ) + 1 + w := by
      have : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.div_le_self t 2); linarith
    have hmvt := (rpow_sub_rpow_bounds_mvt hp0 hp1
      (by linarith [Nat.cast_nonneg (α := ℝ) (t / 2)]) hxy).1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hgap : (t : ℝ) / 2 ≤ ((t : ℝ) + 1 + w) - (((t / 2 : ℕ) : ℝ) + w) := by
      have h2 : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 2
      linarith
    have hden_pos : 0 < ((t : ℝ) + 1 + w) ^ p := Real.rpow_pos_of_pos hy_pos p
    have hlow : a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p) ≤
        a / (1 - p) * (((t : ℝ) + 1 + w) ^ (1 - p) - (((t / 2 : ℕ) : ℝ) + w) ^ (1 - p)) := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap h1p.le) hden_pos.le
      have hm2 := mul_le_mul_of_nonneg_left
        (by linarith : (1 - p) * ((t : ℝ) / 2) / ((t : ℝ) + 1 + w) ^ p ≤
          ((t : ℝ) + 1 + w) ^ (1 - p) - (((t / 2 : ℕ) : ℝ) + w) ^ (1 - p))
        (div_nonneg ha.le h1p.le)
      refine (Eq.le ?_).trans hm2; field_simp [h1p.ne', hden_pos.ne']
    exact h1.trans (Real.exp_le_exp.mpr (by
      linarith [show -a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p) =
        -(a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p)) by ring]))
  have hfirst_exp := mul_le_mul_of_nonneg_left hprod_exp
    (div_nonneg hb (mul_nonneg (Real.rpow_pos_of_pos hw p).le h1β.le))
  dsimp only [aseq, bseq] at hsum_split hfirst hsecond hfirst_exp
  linarith [mul_add (b / (w ^ p * (1 - β)))
    (Real.exp (-a / 2 * ((t : ℝ) / ((t : ℝ) + 1 + w) ^ p))) (β ^ (t / 2))]

end ExponentialRecurrence

end Papers.arxiv_2203_09079
