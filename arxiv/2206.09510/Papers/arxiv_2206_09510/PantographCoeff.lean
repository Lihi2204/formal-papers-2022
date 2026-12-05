module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Analysis.SpecialFunctions.TangentSeries

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Recurrence Coefficients and Growth Bounds for the Mirror Pantograph Equation

This module defines the simplified and auxiliary mirror pantograph equations, the characteristic
similarity ratio `(k + 4) / 2 ^ (k + 3)`, the recurrence denominator and power-series coefficients
`auxPantographCoeff k a₀ a₁ m`, their parity and sign behavior, the closed-form `(z / sin z) ^ 4`
identification at `k = -4`, and geometric `(1 / 2) ^ m` and `(2 / π) ^ m` coefficient bounds under
standard Lean axioms.

## Main declarations

* `pantographRatio`, `IsSimpPantographSolOn`, `simpPantograph_zpow_iff`,
  `pantographRatio_eq_iff_of_ne`: characteristic ratio `(k + 4) / 2 ^ (k + 3)`, simplified
  pantograph `\eqref{LinPantQ}`, and `{-3, -2}` collision.
* `IsAuxPantographSolOn`, `IsComplexAuxPantographSolOn`, `auxPantographDenom`,
  `auxPantographCoeff`: auxiliary pantograph `\eqref{RefPantQ}`, denominator signs, and
  coefficient recursion with `_def`/`_zero`/`_one`/`_succ_succ` APIs.
* `auxPantographCoeff_odd_eq_zero`, `auxPantographCoeff_same_sign_of_one_le`,
  `auxPantographCoeff_zero_eq_zero`, `auxPantographCoeff_two_opposite_sign`: parity vanishing and
  coefficient sign behavior.
* `auxPantographCoeff_neg_four_eq`, `hasSum_auxPantographCoeff_neg_four`,
  `exists_pos_abs_auxPantographCoeff_le_half`, `exists_pos_abs_auxPantographCoeff_le`:
  `(z / sin z) ^ 4` closed form at `k = -4` and `(1 / 2) ^ m` and `(2 / π) ^ m` growth bounds.
-/

public section

open Filter Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2206_09510

/-! ### Characteristic ratio and simplified pantograph equation -/

/-- Characteristic similarity ratio `a = (k + 4) / 2 ^ (k + 3)` for integer exponent `k`. -/
noncomputable def pantographRatio (k : ℤ) : ℝ := ((k : ℝ) + 4) / (2 : ℝ) ^ (k + 3)

/-- Definitional unfolding of `pantographRatio`. -/
theorem pantographRatio_def (k : ℤ) : pantographRatio k = ((k : ℝ) + 4) / (2 : ℝ) ^ (k + 3) := by
  rw [pantographRatio]

@[simp, grind =] theorem pantographRatio_neg_four : pantographRatio (-4) = 0 := by
  rw [pantographRatio_def]; norm_num
@[simp, grind =] theorem pantographRatio_neg_three : pantographRatio (-3) = 1 := by
  rw [pantographRatio_def]; norm_num
@[simp, grind =] theorem pantographRatio_neg_two : pantographRatio (-2) = 1 := by
  rw [pantographRatio_def]; norm_num
@[simp, grind =] theorem pantographRatio_zero : pantographRatio 0 = 1 / 2 := by
  rw [pantographRatio_def]; norm_num
@[simp, grind =] theorem pantographRatio_one : pantographRatio 1 = 5 / 16 := by
  rw [pantographRatio_def]; norm_num
@[simp, grind =] theorem pantographRatio_two : pantographRatio 2 = 3 / 16 := by
  rw [pantographRatio_def]; norm_num

/-- Characterization of when `pantographRatio k = 0`. -/
@[simp, grind =]
theorem pantographRatio_eq_zero_iff (k : ℤ) : pantographRatio k = 0 ↔ k = -4 := by
  rw [pantographRatio_def, div_eq_zero_iff]
  simp only [zpow_ne_zero (k + 3) (by norm_num : (2 : ℝ) ≠ 0), or_false]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith : (k : ℝ) = -4), fun h ↦ by subst h; norm_num⟩

/-- Predicate stating `θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)` on `S : Set ℝ`. -/
def IsSimpPantographSolOn (S : Set ℝ) (a : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S, θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ

/-- Definitional unfolding of `IsSimpPantographSolOn`. -/
theorem isSimpPantographSolOn_def (S : Set ℝ) (a : ℝ) (Q : ℝ → ℝ) :
    IsSimpPantographSolOn S a Q = ∀ θ ∈ S, θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ := by
  rw [IsSimpPantographSolOn]

/-- Equivalence unfolding of `IsSimpPantographSolOn`. -/
@[simp, grind =] theorem isSimpPantographSolOn_iff {S : Set ℝ} {a : ℝ} {Q : ℝ → ℝ} :
    IsSimpPantographSolOn S a Q ↔ ∀ θ ∈ S, θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ := by
  rw [isSimpPantographSolOn_def]

/-- `θ ↦ θ ^ k` solves the simplified pantograph ODE away from `0` iff `a = pantographRatio k`. -/
theorem simpPantograph_zpow_iff (k : ℤ) (a : ℝ) :
    (∀ θ : ℝ, θ ≠ 0 → θ * deriv (fun t : ℝ ↦ t ^ k) θ = 8 * a * (2 * θ) ^ k - 4 * θ ^ k) ↔
      a = pantographRatio k := by
  have hderiv : ∀ θ : ℝ, θ ≠ 0 → θ * deriv (fun t : ℝ ↦ t ^ k) θ = (k : ℝ) * θ ^ k := fun θ hθ ↦ by
    rw [(hasDerivAt_zpow k θ (Or.inl hθ)).deriv]
    calc θ * ((k : ℝ) * θ ^ (k - 1)) = (k : ℝ) * (θ ^ (1 : ℤ) * θ ^ (k - 1)) := by
          rw [zpow_one]; ring
      _ = (k : ℝ) * θ ^ k := by rw [← zpow_add₀ hθ, show (1 : ℤ) + (k - 1) = k by omega]
  have h8 : (8 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, mul_comm, ← zpow_add₀ (by norm_num)]
  refine ⟨fun h ↦ ?_, fun h θ hθ ↦ ?_⟩
  · have h1 := h 1 one_ne_zero; rw [hderiv 1 one_ne_zero] at h1; simp only [one_zpow, mul_one] at h1
    rw [pantographRatio_def, ← h8]
    field_simp [zpow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]; linarith
  · subst h; rw [hderiv θ hθ, mul_zpow, pantographRatio_def]
    have h2k : (2 : ℝ) ^ (k + 3) ≠ 0 := zpow_ne_zero _ (by norm_num)
    calc (k : ℝ) * θ ^ k = (8 * (2 : ℝ) ^ k * (((k : ℝ) + 4) / (2 : ℝ) ^ (k + 3)) - 4) * θ ^ k := by
          rw [h8, mul_div_cancel₀ _ h2k]; ring
      _ = 8 * (((k : ℝ) + 4) / (2 : ℝ) ^ (k + 3)) * ((2 : ℝ) ^ k * θ ^ k) - 4 * θ ^ k := by ring

private lemma pantographRatio_lt_add_of_le_neg_three (a : ℤ) (n : ℕ) (h : a + (n + 1 : ℕ) ≤ -3) :
    pantographRatio a < pantographRatio (a + (n + 1 : ℕ)) := by
  have hstep : ∀ k : ℤ, k ≤ -4 → pantographRatio k < pantographRatio (k + 1) := fun k hk ↦ by
    rw [pantographRatio_def, pantographRatio_def, show k + 1 + 3 = (k + 3) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (k + 3) 1, zpow_one]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := zpow_pos (by norm_num) _
    have hk4 : (k : ℝ) ≤ -4 := by exact_mod_cast hk
    rw [div_lt_div_iff₀ hpos (mul_pos hpos two_pos)]; push_cast; nlinarith
  induction n with
  | zero => simpa using hstep a (by omega)
  | succ m ih =>
    simpa [add_assoc] using (ih (by omega)).trans (hstep (a + (m + 1 : ℕ)) (by omega))

private lemma pantographRatio_add_lt_of_neg_two_le (a : ℤ) (n : ℕ) (ha : -2 ≤ a) :
    pantographRatio (a + (n + 1 : ℕ)) < pantographRatio a := by
  have hstep : ∀ k : ℤ, -2 ≤ k → pantographRatio (k + 1) < pantographRatio k := fun k hk ↦ by
    rw [pantographRatio_def, pantographRatio_def, show k + 1 + 3 = (k + 3) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (k + 3) 1, zpow_one]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := zpow_pos (by norm_num) _
    have hk2 : (-2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_div_iff₀ (mul_pos hpos two_pos) hpos]; push_cast; nlinarith
  induction n with
  | zero => simpa using hstep a ha
  | succ m ih => simpa [add_assoc] using (hstep (a + (m + 1 : ℕ)) (by omega)).trans ih

/-- For `k₁ ≠ k₂`, `pantographRatio k₁ = pantographRatio k₂ ↔ {k₁, k₂} = {-3, -2}`. -/
theorem pantographRatio_eq_iff_of_ne {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    pantographRatio k₁ = pantographRatio k₂ ↔ (k₁ = -3 ∧ k₂ = -2) ∨ (k₁ = -2 ∧ k₂ = -3) := by
  have hpair : ∀ {a b : ℤ}, a < b → pantographRatio a = pantographRatio b → a = -3 ∧ b = -2 := by
    intro a b hab heq
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n + 1 : ℕ) := ⟨(b - a - 1).toNat, by omega⟩
    subst hn; by_cases ha4 : a ≤ -4
    · have hb3 : -3 ≤ a + (n + 1 : ℕ) := by
        by_contra hb; exact absurd heq (pantographRatio_lt_add_of_le_neg_three a n (by omega)).ne
      have hnp : pantographRatio a ≤ 0 := pantographRatio_def a ▸
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a + 4 ≤ 0))
          (zpow_nonneg (by norm_num) _)
      have hp : 0 < pantographRatio (a + (n + 1 : ℕ)) := pantographRatio_def _ ▸
        div_pos (by exact_mod_cast (by omega : 0 < a + (n + 1 : ℕ) + 4))
          (zpow_pos (by norm_num) _)
      linarith
    · by_cases ha2 : -2 ≤ a
      · exact absurd heq (pantographRatio_add_lt_of_neg_two_le a n ha2).ne.symm
      · have ha3 : a = -3 := by omega
        subst ha3; refine ⟨rfl, ?_⟩; cases n with
        | zero => omega
        | succ m =>
          have hlt := pantographRatio_add_lt_of_neg_two_le (-2) m le_rfl
          rw [pantographRatio_neg_three] at heq; rw [pantographRatio_neg_two] at hlt
          rw [show (-3 : ℤ) + ((m + 1 + 1 : ℕ) : ℤ) = (-2 : ℤ) + ((m + 1 : ℕ) : ℤ) by omega]
            at heq
          linarith
  refine ⟨fun heq ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hpair h heq)
  · exact Or.inr (let p := hpair h heq.symm; ⟨p.2, p.1⟩)

/-! ### Auxiliary pantograph equation, denominator, and exact recursion -/

/-- Predicate stating that `Q : ℝ → ℝ` satisfies `Real.tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)`
on `S : Set ℝ`. -/
def IsAuxPantographSolOn (S : Set ℝ) (a : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S, Real.tan θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ

/-- Definitional unfolding of `IsAuxPantographSolOn`. -/
theorem isAuxPantographSolOn_def (S : Set ℝ) (a : ℝ) (Q : ℝ → ℝ) :
    IsAuxPantographSolOn S a Q = ∀ θ ∈ S, Real.tan θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ := by
  rw [IsAuxPantographSolOn]

/-- Equivalence unfolding of `IsAuxPantographSolOn`. -/
@[simp, grind =] theorem isAuxPantographSolOn_iff {S : Set ℝ} {a : ℝ} {Q : ℝ → ℝ} :
    IsAuxPantographSolOn S a Q ↔ ∀ θ ∈ S, Real.tan θ * deriv Q θ = 8 * a * Q (2 * θ) - 4 * Q θ := by
  rw [isAuxPantographSolOn_def]

/-- Predicate stating `Complex.tan z * Q'(z) = 8 * a * Q(2 * z) - 4 * Q(z)` on `S : Set ℂ`. -/
def IsComplexAuxPantographSolOn (S : Set ℂ) (a : ℂ) (Q : ℂ → ℂ) : Prop :=
  ∀ z ∈ S, Complex.tan z * deriv Q z = 8 * a * Q (2 * z) - 4 * Q z

/-- Definitional unfolding of `IsComplexAuxPantographSolOn`. -/
theorem isComplexAuxPantographSolOn_def (S : Set ℂ) (a : ℂ) (Q : ℂ → ℂ) :
    IsComplexAuxPantographSolOn S a Q =
      ∀ z ∈ S, Complex.tan z * deriv Q z = 8 * a * Q (2 * z) - 4 * Q z := by
  rw [IsComplexAuxPantographSolOn]

/-- Equivalence unfolding of `IsComplexAuxPantographSolOn`. -/
@[simp, grind =] theorem isComplexAuxPantographSolOn_iff {S : Set ℂ} {a : ℂ} {Q : ℂ → ℂ} :
    IsComplexAuxPantographSolOn S a Q ↔
      ∀ z ∈ S, Complex.tan z * deriv Q z = 8 * a * Q (2 * z) - 4 * Q z := by
  rw [isComplexAuxPantographSolOn_def]

/-- Recurrence denominator `2 ^ (k + m + 3) * pantographRatio k - (k + m + 4)` for offset `m`. -/
noncomputable def auxPantographDenom (k : ℤ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + m + 3) * pantographRatio k - ((k : ℝ) + m + 4)

/-- Definitional unfolding of `auxPantographDenom`. -/
theorem auxPantographDenom_def (k : ℤ) (m : ℕ) :
    auxPantographDenom k m = (2 : ℝ) ^ (k + m + 3) * pantographRatio k - ((k : ℝ) + m + 4) := by
  rw [auxPantographDenom]

/-- Closed algebraic form `auxPantographDenom k m = 2 ^ m * (k + 4) - (k + m + 4)`. -/
theorem auxPantographDenom_eq (k : ℤ) (m : ℕ) :
    auxPantographDenom k m = (2 : ℝ) ^ m * ((k : ℝ) + 4) - ((k : ℝ) + m + 4) := by
  rw [auxPantographDenom_def, pantographRatio_def]
  have hpow : (2 : ℝ) ^ (k + (m : ℤ) + 3) = (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 3) := by
    rw [show k + (m : ℤ) + 3 = (m : ℤ) + (k + 3) by omega, zpow_add₀ (by norm_num), zpow_natCast]
  rw [hpow, mul_assoc, mul_div_cancel₀ _ (zpow_ne_zero (k + 3) (by norm_num : (2 : ℝ) ≠ 0))]

@[simp, grind =] theorem auxPantographDenom_zero (k : ℤ) : auxPantographDenom k 0 = 0 := by
  rw [auxPantographDenom_eq]; norm_num
@[simp, grind =] theorem auxPantographDenom_one (k : ℤ) : auxPantographDenom k 1 = (k : ℝ) + 3 := by
  rw [auxPantographDenom_eq]; push_cast; ring

private lemma add_two_lt_two_pow_succ {m : ℕ} (hm : 1 ≤ m) : m + 2 < 2 ^ (m + 1) := by
  have hge : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n ↦ by
    induction n with | zero => norm_num | succ j ih => have := Nat.one_le_two_pow (n := j); omega
  have h1 := Nat.mul_le_mul_left 2 (hge m); rw [← pow_succ'] at h1; omega

/-- For `k ≥ -2` and `m ≥ 1`, `auxPantographDenom k m > 0`. -/
theorem auxPantographDenom_pos_of_neg_two_le {k : ℤ} (hk : -2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    0 < auxPantographDenom k m := by
  rw [auxPantographDenom_eq]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast (by omega : 2 ≤ k + 4)
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hlt : (m : ℝ) + 2 < (2 : ℝ) ^ (m + 1) := by exact_mod_cast add_two_lt_two_pow_succ hm
  calc (0 : ℝ) < (2 : ℝ) ^ (m + 1) - (m : ℝ) - 2 := by linarith
    _ = ((2 : ℝ) ^ m - 1) * 2 - (m : ℝ) := by rw [pow_succ']; ring
    _ ≤ ((2 : ℝ) ^ m - 1) * ((k : ℝ) + 4) - (m : ℝ) := by gcongr
    _ = (2 : ℝ) ^ m * ((k : ℝ) + 4) - ((k : ℝ) + (m : ℝ) + 4) := by ring

/-- At `k = -3` and `m = 1`, `auxPantographDenom (-3) 1 = 0`. -/
theorem auxPantographDenom_neg_three_one : auxPantographDenom (-3) 1 = 0 := by
  rw [auxPantographDenom_one]; norm_num

/-- At `k = -3` and `m ≥ 2`, `auxPantographDenom (-3) m > 0`. -/
theorem auxPantographDenom_neg_three_pos {m : ℕ} (hm : 2 ≤ m) : 0 < auxPantographDenom (-3) m := by
  rw [auxPantographDenom_eq]; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hgt : ((n + 2 : ℕ) : ℝ) + 1 < (2 : ℝ) ^ (n + 2) := by
    exact_mod_cast (by have := add_two_lt_two_pow_succ (by omega : 1 ≤ n + 1); omega :
      n + 2 + 1 < 2 ^ (n + 2))
  push_cast at hgt ⊢; linarith

/-- For `k ≤ -4` and `m ≥ 1`, `auxPantographDenom k m < 0`. -/
theorem auxPantographDenom_neg_of_le_neg_four {k : ℤ} (hk : k ≤ -4) {m : ℕ} (hm : 1 ≤ m) :
    auxPantographDenom k m < 0 := by
  rw [auxPantographDenom_eq]; have hk4 : (k : ℝ) + 4 ≤ 0 := by exact_mod_cast (by omega : k + 4 ≤ 0)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonpos_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)) hk4
  linarith

/-- For `m ≥ 1`, `auxPantographDenom k m ≠ 0` unless `(k, m) = (-3, 1)`. -/
theorem auxPantographDenom_ne_zero {k : ℤ} {m : ℕ} (hm : 1 ≤ m) (hne : ¬ (k = -3 ∧ m = 1)) :
    auxPantographDenom k m ≠ 0 := by
  rcases lt_trichotomy k (-3) with hk | rfl | hk
  · exact (auxPantographDenom_neg_of_le_neg_four (by omega) hm).ne
  · exact (auxPantographDenom_neg_three_pos (by omega)).ne'
  · exact (auxPantographDenom_pos_of_neg_two_le (by omega) hm).ne'

/-- Exact characterization of when `auxPantographDenom k m = 0`. -/
theorem auxPantographDenom_eq_zero_iff {k : ℤ} {m : ℕ} :
    auxPantographDenom k m = 0 ↔ m = 0 ∨ (k = -3 ∧ m = 1) :=
  ⟨fun h ↦ or_iff_not_imp_left.mpr (fun hm ↦ by_contra fun hne ↦
    auxPantographDenom_ne_zero (Nat.pos_of_ne_zero hm) hne h),
  by rintro (rfl | ⟨rfl, rfl⟩) <;> simp⟩

/-- Power-series coefficients `c_m` (`m : ℕ`) of the regular factor `f(θ) = ∑ c_m θ^m` in
`Q(θ) = θ ^ k * f(θ)` solving the auxiliary pantograph ODE (`a₀ = c₀`, `a₁ = c₁` if `k = -3`). -/
noncomputable def auxPantographCoeff (k : ℤ) (a₀ a₁ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => if k = -3 then a₁ else 0
  | m + 2 =>
    (∑ i ∈ Finset.Icc 1 ((m + 2) / 2), if _ : 1 ≤ i then Real.tanSeriesCoeff i *
      ((k : ℝ) + ((m + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ ((m + 2) - 2 * i)
    else 0) / auxPantographDenom k (m + 2)
termination_by n => n
decreasing_by simp_wf; omega

@[simp, grind =] theorem auxPantographCoeff_zero (k : ℤ) (a₀ a₁ : ℝ) :
    auxPantographCoeff k a₀ a₁ 0 = a₀ := by rw [auxPantographCoeff]

@[simp, grind =] theorem auxPantographCoeff_one (k : ℤ) (a₀ a₁ : ℝ) :
    auxPantographCoeff k a₀ a₁ 1 = if k = -3 then a₁ else 0 := by rw [auxPantographCoeff]

/-- Step-two recurrence equation for `auxPantographCoeff`. -/
theorem auxPantographCoeff_succ_succ (k : ℤ) (a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographCoeff k a₀ a₁ (m + 2) = (∑ i ∈ Finset.Icc 1 ((m + 2) / 2), Real.tanSeriesCoeff i *
      ((k : ℝ) + ((m + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ ((m + 2) - 2 * i)) /
      auxPantographDenom k (m + 2) := by
  rw [auxPantographCoeff]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; split_ifs; rfl

/-- Definitional unfolding of `auxPantographCoeff` for arbitrary `m : ℕ`. -/
theorem auxPantographCoeff_def (k : ℤ) (a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographCoeff k a₀ a₁ m = match m with
      | 0 => a₀ | 1 => if k = -3 then a₁ else 0
      | n + 2 => (∑ i ∈ Finset.Icc 1 ((n + 2) / 2), Real.tanSeriesCoeff i * ((k : ℝ) +
        ((n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ ((n + 2) - 2 * i)) /
        auxPantographDenom k (n + 2) := by
  rcases m with _ | _ | n
  · exact auxPantographCoeff_zero k a₀ a₁
  · exact auxPantographCoeff_one k a₀ a₁
  · exact auxPantographCoeff_succ_succ k a₀ a₁ n

/-- Recurrence equation for `auxPantographCoeff` at any index `m ≥ 2`. -/
theorem auxPantographCoeff_eq_of_two_le (k : ℤ) (a₀ a₁ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    auxPantographCoeff k a₀ a₁ m = (∑ i ∈ Finset.Icc 1 (m / 2), Real.tanSeriesCoeff i *
      ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ (m - 2 * i)) /
      auxPantographDenom k m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Nat.cast_add] using auxPantographCoeff_succ_succ k a₀ a₁ n

/-- Multiplicative form of the `auxPantographCoeff` recurrence valid for every `m : ℕ`. -/
theorem auxPantographDenom_mul_auxPantographCoeff (k : ℤ) (a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographDenom k m * auxPantographCoeff k a₀ a₁ m = ∑ i ∈ Finset.Icc 1 (m / 2),
      Real.tanSeriesCoeff i * ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) *
        auxPantographCoeff k a₀ a₁ (m - 2 * i) := by
  rcases m with _ | _ | n
  · simp
  · by_cases hk : k = -3 <;> simp [hk]
  · rw [auxPantographCoeff_succ_succ,
      mul_div_cancel₀ _ (auxPantographDenom_ne_zero (k := k) (m := n + 2) (by omega) (by omega))]

/-- Linearity of `auxPantographCoeff` in the initial parameters `(a₀, a₁)`. -/
theorem auxPantographCoeff_smul (k : ℤ) (c a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographCoeff k (c * a₀) (c * a₁) m = c * auxPantographCoeff k a₀ a₁ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · rw [auxPantographCoeff_zero, auxPantographCoeff_zero]
    · rw [show (0 + 1 : ℕ) = 1 by rfl, auxPantographCoeff_one, auxPantographCoeff_one]
      split_ifs <;> ring
    · rw [auxPantographCoeff_succ_succ, auxPantographCoeff_succ_succ, mul_div_assoc',
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; rw [ih ((n + 2) - 2 * i) (by omega)]; ring

/-- When `k ≠ -3`, `auxPantographCoeff k a₀ a₁ m` is independent of the second parameter `a₁`. -/
theorem auxPantographCoeff_eq_zero_second {k : ℤ} (hk : k ≠ -3) (a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographCoeff k a₀ a₁ m = auxPantographCoeff k a₀ 0 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · simp
    · simp [hk]
    · rw [auxPantographCoeff_succ_succ, auxPantographCoeff_succ_succ]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; rw [ih ((n + 2) - 2 * i) (by omega)]

/-! ### Structural properties of `auxPantographCoeff` -/

/-- Parity vanishing: whenever `k ≠ -3` or `a₁ = 0`, all odd-indexed coefficients vanish. -/
theorem auxPantographCoeff_odd_eq_zero {k : ℤ} {a₀ a₁ : ℝ} (hk : k ≠ -3 ∨ a₁ = 0) (j : ℕ) :
    auxPantographCoeff k a₀ a₁ (2 * j + 1) = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | n
    · simp only [mul_zero, zero_add, auxPantographCoeff_one]
      rcases hk with hne | rfl <;> simp [*]
    · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, auxPantographCoeff_succ_succ]
      rw [Finset.sum_eq_zero fun i hi ↦ ?_, zero_div]
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ n + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [show (2 * n + 1) + 2 - 2 * i = 2 * (n + 1 - i) + 1 by omega,
        ih (n + 1 - i) (by omega), mul_zero]

/-- For `k ≥ 1` and `a₀ ≠ 0`, every even-indexed coefficient `auxPantographCoeff k a₀ a₁ (2 * j)`
is nonzero and has the same sign as `a₀`. -/
theorem auxPantographCoeff_same_sign_of_one_le {k : ℤ} (hk : 1 ≤ k) {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (a₁ : ℝ) (j : ℕ) : 0 < a₀ * auxPantographCoeff k a₀ a₁ (2 * j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | n
    · simpa using mul_self_pos.mpr ha₀
    · rw [show 2 * (n + 1) = 2 * n + 2 by omega, auxPantographCoeff_succ_succ,
        mul_div_assoc', Finset.mul_sum]
      refine div_pos (Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
        (auxPantographDenom_pos_of_neg_two_le (by omega : -2 ≤ k) (by omega : 1 ≤ 2 * n + 2))
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ n + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
      have hfac : 0 < (k : ℝ) + ((2 * n + 2 : ℕ) : ℝ) - 2 * (i : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hle : (2 * i : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * i ≤ 2 * n + 2)
        linarith
      have hih : 0 < a₀ * auxPantographCoeff k a₀ a₁ ((2 * n + 2) - 2 * i) := by
        rw [show (2 * n + 2) - 2 * i = 2 * (n + 1 - i) by omega]; exact ih (n + 1 - i) (by omega)
      rw [show a₀ * (Real.tanSeriesCoeff i * ((k : ℝ) + ((2 * n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) *
          auxPantographCoeff k a₀ a₁ (2 * n + 2 - 2 * i)) = Real.tanSeriesCoeff i *
          ((k : ℝ) + ((2 * n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) *
            (a₀ * auxPantographCoeff k a₀ a₁ (2 * n + 2 - 2 * i)) by ring]
      exact mul_pos (mul_pos (Real.tanSeriesCoeff_pos i) hfac) hih

/-- Cycloidal case `k = 0`: every coefficient with `m ≥ 1` vanishes, so `Q(θ) = a₀` is
constant. -/
theorem auxPantographCoeff_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) (a₀ a₁ : ℝ) :
    auxPantographCoeff 0 a₀ a₁ m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · omega
    · simp
    · rw [auxPantographCoeff_succ_succ, Finset.sum_eq_zero fun i hi ↦ ?_, zero_div]
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : 2 * i ≤ n + 2 := by have := (Finset.mem_Icc.mp hi).2; omega
      rcases eq_or_lt_of_le hi2 with hEq | hLt
      · have hfac : ((0 : ℤ) : ℝ) + ((n + 2 : ℕ) : ℝ) - 2 * (i : ℝ) = 0 := by
          have hR : (2 * i : ℝ) = ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hEq
          push_cast at hR ⊢; linarith
        rw [hfac, mul_zero, zero_mul]
      · rw [ih ((n + 2) - 2 * i) (by omega) (by omega), mul_zero]

/-- Explicit closed form `((1 / 3) * k * a₀) / auxPantographDenom k 2` for `m = 2`. -/
theorem auxPantographCoeff_two_eq (k : ℤ) (a₀ a₁ : ℝ) :
    auxPantographCoeff k a₀ a₁ 2 = ((1 / 3 : ℝ) * (k : ℝ) * a₀) / auxPantographDenom k 2 := by
  rw [auxPantographCoeff_eq_of_two_le k a₀ a₁ le_rfl,
    show Finset.Icc 1 (2 / 2) = {1} by decide, Finset.sum_singleton, Real.tanSeriesCoeff_one]
  push_cast; rw [auxPantographCoeff_zero]; ring_nf

/-- For `-3 ≤ k ≤ -1` and `a₀ ≠ 0`, `auxPantographCoeff k a₀ 0 2` has opposite sign to `a₀`. -/
theorem auxPantographCoeff_two_opposite_sign {k : ℤ} (hk1 : -3 ≤ k) (hk2 : k ≤ -1)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) : a₀ * auxPantographCoeff k a₀ 0 2 < 0 := by
  rw [auxPantographCoeff_two_eq, mul_div_assoc']
  have hden : 0 < auxPantographDenom k 2 := by
    rcases eq_or_lt_of_le hk1 with rfl | hkgt
    · exact auxPantographDenom_neg_three_pos le_rfl
    · exact auxPantographDenom_pos_of_neg_two_le (by omega) (by omega)
  have hkneg : (k : ℝ) < 0 := by exact_mod_cast (by omega : k < 0)
  rw [show a₀ * ((1 / 3 : ℝ) * (k : ℝ) * a₀) = (1 / 3 : ℝ) * (k : ℝ) * (a₀ * a₀) by ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hkneg)
    (mul_self_pos.mpr ha₀)) hden

/-! ### Complex analytic setup for `(z / sin z) ^ 4` (`k = -4`) and Cauchy-product helpers -/

/-- Removable-singularity extension of `(z / Complex.sin z) ^ 4` on `ℂ` with value `1` at `0`. -/
noncomputable def invSincPow4 (z : ℂ) : ℂ :=
  if z = 0 then 1 else (z / Complex.sin z) ^ 4

/-- Definitional unfolding of `invSincPow4`. -/
theorem invSincPow4_def (z : ℂ) :
    invSincPow4 z = if z = 0 then 1 else (z / Complex.sin z) ^ 4 := by
  rw [invSincPow4]

@[simp, grind =] theorem invSincPow4_zero : invSincPow4 0 = 1 := by
  rw [invSincPow4_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `invSincPow4` away from `0`. -/
theorem invSincPow4_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    invSincPow4 z = (z / Complex.sin z) ^ 4 := by
  rw [invSincPow4_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

private lemma invSincPow4_neg (z : ℂ) : invSincPow4 (-z) = invSincPow4 z := by
  by_cases hz : z = 0 <;> simp [invSincPow4, hz, neg_div_neg_eq]

private lemma invSincPow4_ofReal (θ : ℝ) :
    invSincPow4 (θ : ℂ) = ((if θ = 0 then 1 else (θ / Real.sin θ) ^ 4 : ℝ) : ℂ) := by
  by_cases hθ : θ = 0 <;> simp [invSincPow4, hθ]

private lemma continuousAt_invSincPow4_zero : ContinuousAt invSincPow4 0 := by
  rw [← continuousWithinAt_compl_self]
  have hslope : Tendsto (slope Complex.sin 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa [Complex.cos_zero] using (hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_sin 0))
  have heq : (fun z : ℂ ↦ (slope Complex.sin 0 z)⁻¹ ^ 4) =ᶠ[𝓝[≠] (0 : ℂ)] invSincPow4 := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp only [invSincPow4, ite_eq_right hz, slope_def_field, sub_zero, Complex.sin_zero, inv_div]
  have hlim' : Tendsto invSincPow4 (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    rw [show (1 : ℂ) = (1 : ℂ)⁻¹ ^ 4 by norm_num]
    exact ((hslope.inv₀ one_ne_zero).pow 4).congr' heq
  simpa [ContinuousWithinAt, invSincPow4] using hlim'

private lemma differentiableOn_invSincPow4 :
    DifferentiableOn ℂ invSincPow4 (Metric.ball (0 : ℂ) Real.pi) := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 Real.pi_pos)]
  refine ⟨fun z hz ↦ ?_, continuousAt_invSincPow4_zero⟩
  have hsin := Complex.sin_ne_zero_of_norm_lt_pi hz.2
    (by simpa [Metric.mem_ball, dist_zero_right] using hz.1)
  have hdiff := ((differentiableAt_id.div Complex.differentiableAt_sin hsin).pow 4 :
    DifferentiableAt ℂ (fun w : ℂ ↦ (w / Complex.sin w) ^ 4) z)
  have heq : invSincPow4 =ᶠ[𝓝 z] fun w : ℂ ↦ (w / Complex.sin w) ^ 4 :=
    Eventually.mono (isOpen_ne.mem_nhds hz.2) fun _ hw ↦ by simp [invSincPow4, hw]
  exact (hdiff.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma invSincPow4_ode {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (Real.pi / 2)) :
    Complex.tan z * (z * deriv invSincPow4 z - 4 * invSincPow4 z) + 4 * z * invSincPow4 z = 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hnorm : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hcos := Complex.cos_ne_zero_of_norm_lt_pi_div_two hnorm
    have hsin := Complex.sin_ne_zero_of_norm_lt_pi hz0 (lt_trans hnorm (by linarith [Real.pi_pos]))
    have hd_pow : HasDerivAt (fun w : ℂ ↦ (w / Complex.sin w) ^ 4)
        ((4 : ℕ) * (z / Complex.sin z) ^ 3 *
          ((1 * Complex.sin z - z * Complex.cos z) / Complex.sin z ^ 2)) z := by
      simpa using ((hasDerivAt_id z).div (Complex.hasDerivAt_sin z) hsin).fun_pow 4
    have heq : invSincPow4 =ᶠ[𝓝 z] fun w : ℂ ↦ (w / Complex.sin w) ^ 4 :=
      Eventually.mono (isOpen_ne.mem_nhds hz0) fun _ hw ↦ by simp [invSincPow4, hw]
    rw [heq.deriv_eq, hd_pow.deriv]
    simp only [invSincPow4, hz0, ↓reduceIte, Complex.tan_eq_sin_div_cos, Nat.cast_ofNat]
    field_simp [hcos, hsin]; ring

private lemma norm_natCast_le_self {𝕜 : Type*} [NontriviallyNormedField 𝕜] (k : ℕ) :
    ‖(k : 𝕜)‖ ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast; exact (norm_add_le (n : 𝕜) 1).trans (by simpa [norm_one] using add_le_add_right ih 1)

private lemma hasFPowerSeriesOnBall_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {w : 𝕜 → 𝕜} {α : ℕ → 𝕜} {r : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (FormalMultilinearSeries.ofScalars 𝕜 α) 0 r) :
    HasFPowerSeriesOnBall (fun z ↦ z * deriv w z)
      (FormalMultilinearSeries.ofScalars 𝕜 fun k ↦ (k : 𝕜) * α k) 0 r := by
  let q := FormalMultilinearSeries.ofScalars 𝕜 (fun k ↦ (k : 𝕜) * α k)
  have hrad : r ≤ q.radius := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    obtain ⟨ρ₁, hρ_lt, hρ₁_lt⟩ := exists_between hρ; let r₁ : ℝ≥0 := ρ₁.toNNReal
    have hr₁_eq : (r₁ : ℝ≥0∞) = ρ₁ := ENNReal.coe_toNNReal (ne_top_of_lt hρ₁_lt)
    have hρ_r₁ : (ρ : ℝ) < (r₁ : ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.mp (hr₁_eq ▸ hρ_lt))
    have hr₁_pos : (0 : ℝ) < r₁ := lt_of_le_of_lt ρ.2 hρ_r₁
    obtain ⟨C₁, _, hC₁⟩ := (FormalMultilinearSeries.ofScalars 𝕜 α).norm_mul_pow_le_of_lt_radius
      (hr₁_eq ▸ hρ₁_lt.trans_le hw.r_le)
    obtain ⟨C₂, hC₂⟩ := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg ρ.2 hr₁_pos.le)
      ((div_lt_one hr₁_pos).mpr hρ_r₁)).bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ (C₂ * C₁) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul]
    have hk_nat := norm_natCast_le_self (𝕜 := 𝕜) k
    have hk₁ : ‖α k‖ * (r₁ : ℝ) ^ k ≤ C₁ := by
      simpa [FormalMultilinearSeries.ofScalars_norm] using hC₁ k
    calc ‖(k : 𝕜)‖ * ‖α k‖ * (ρ : ℝ) ^ k ≤ (k : ℝ) * ‖α k‖ * (ρ : ℝ) ^ k := by gcongr
      _ = ((k : ℝ) * ((ρ : ℝ) / (r₁ : ℝ)) ^ k) * (‖α k‖ * (r₁ : ℝ) ^ k) := by
          rw [div_pow]; field_simp [hr₁_pos.ne']
      _ ≤ C₂ * C₁ := mul_le_mul (hC₂ ⟨k, rfl⟩) hk₁ (by positivity) (by simpa using hC₂ ⟨0, rfl⟩)
  refine ⟨hrad, hw.r_pos, fun {y} hy ↦ ?_⟩
  have hy' : ‖y‖ₑ < r := by simpa [Metric.mem_eball, edist_zero_right] using hy
  have hd : deriv w y = ∑' k : ℕ, (k : 𝕜) * α k * y ^ (k - 1) := by
    simpa [iteratedDeriv_one, Nat.descFactorial_one] using
      hw.iteratedDeriv_eq_tsum_descFactorial_mul_pow hy' 1
  have hsum : Summable (fun k : ℕ ↦ ((k : 𝕜) * α k) * y ^ k) := Summable.of_norm (by
    simpa [q, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      q.summable_norm_mul_pow (r := ‖y‖₊) (by simpa [eNorm_eq_nnNorm] using hy'.trans_le hrad))
  rw [zero_add, hd, ← tsum_mul_left, show (∑' k : ℕ, y * ((k : 𝕜) * α k * y ^ (k - 1))) =
      ∑' k : ℕ, ((k : 𝕜) * α k) * y ^ k from
    tsum_congr fun k ↦ by cases k with | zero => simp | succ m => simp [pow_succ]; ring]
  exact hsum.hasSum.congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Formal power series of `z ↦ c * w z + z * deriv w z` from the power series of `w`. -/
theorem hasFPowerSeriesOnBall_smul_add_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (c : 𝕜) {w : 𝕜 → 𝕜} {α : ℕ → 𝕜} {r : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (FormalMultilinearSeries.ofScalars 𝕜 α) 0 r) :
    HasFPowerSeriesOnBall (fun z ↦ c * w z + z * deriv w z)
      (FormalMultilinearSeries.ofScalars 𝕜 fun k ↦ (c + (k : 𝕜)) * α k) 0 r := by
  have h1 := hw.const_smul (c := c); rw [← FormalMultilinearSeries.ofScalars_smul] at h1
  have hsum := h1.add (hasFPowerSeriesOnBall_mul_deriv hw)
  rw [← FormalMultilinearSeries.ofScalars_add] at hsum
  convert hsum using 2; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every univariate formal multilinear series equals `ofScalars` of its scalar coefficients. -/
theorem formalMultilinearSeries_eq_ofScalars {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : FormalMultilinearSeries 𝕜 𝕜 𝕜) :
    p = FormalMultilinearSeries.ofScalars 𝕜 (fun n ↦ p.coeff n) := by
  ext n; rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    FormalMultilinearSeries.coeff]; rfl

/-- Formal power series of `z ↦ z * f z` obtained by shifting the scalar coefficients of `f`. -/
theorem hasFPowerSeriesOnBall_mul_id {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {α : ℕ → 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 α) 0 r) :
    HasFPowerSeriesOnBall (fun z ↦ z * f z)
      (FormalMultilinearSeries.ofScalars 𝕜 fun m ↦ if m = 0 then 0 else α (m - 1)) 0 r := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_, hf.r_pos, fun {y} hy ↦ ?_⟩
  · obtain ⟨C, _, hC⟩ := (FormalMultilinearSeries.ofScalars 𝕜 α).norm_mul_pow_le_of_lt_radius
      (hρ.trans_le hf.r_le)
    refine FormalMultilinearSeries.le_radius_of_bound _ ((ρ : ℝ) * C + 1) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]; cases m with
    | zero => simp only [↓reduceIte, norm_zero, pow_zero, mul_one]; positivity
    | succ n =>
      have hCn : ‖α n‖ * (ρ : ℝ) ^ n ≤ C := by
        simpa [FormalMultilinearSeries.ofScalars_norm] using hC n
      rw [Nat.succ_sub_one, ite_eq_right (Nat.succ_ne_zero n), pow_succ']
      calc ‖α n‖ * ((ρ : ℝ) * (ρ : ℝ) ^ n) = (ρ : ℝ) * (‖α n‖ * (ρ : ℝ) ^ n) := by ring
        _ ≤ (ρ : ℝ) * C := mul_le_mul_of_nonneg_left hCn ρ.2
        _ ≤ (ρ : ℝ) * C + 1 := by linarith
  · rw [zero_add]
    have hfy : HasSum (fun n : ℕ ↦ α n * y ^ n) (f y) := by
      have hs := hf.hasSum hy; rw [zero_add] at hs
      exact hs.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hshift : HasSum (fun m : ℕ ↦ (if m = 0 then 0 else α (m - 1)) * y ^ m) (y * f y) :=
      (hasSum_nat_add_iff' 1).mp (by
        simpa using (hfy.mul_left y).congr_fun fun n ↦ by rw [pow_succ']; ring)
    exact hshift.congr_fun fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Restriction of a complex power series with real coefficients to the real line. -/
theorem hasFPowerSeriesOnBall_re_of_complex {f : ℂ → ℂ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (c m : ℂ)) 0 r) :
    HasFPowerSeriesOnBall (fun θ : ℝ ↦ (f (θ : ℂ)).re)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 r := by
  refine ⟨hf.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_norm,
        Complex.norm_real]), hf.r_pos, fun {y} hy ↦ ?_⟩
  have hyC : (y : ℂ) ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real] using hy
  have hC := hf.hasSum hyC; simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at hC
  have hR := Complex.reCLM.hasSum hC; simp only [Complex.reCLM_apply] at hR; rw [zero_add]
  exact hR.congr_fun fun m ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Cauchy product decomposition along `Finset.antidiagonal (n + 1)` when `b` vanishes at even
indices. -/
theorem sum_antidiagonal_succ_even_odd {R : Type*} [CommRing R] (n : ℕ)
    (b g : ℕ → R) (hbeven : ∀ i, b (2 * i) = 0) :
    ∑ xy ∈ Finset.antidiagonal (n + 1), b xy.1 * g xy.2 =
      b 1 * g n + ∑ i ∈ Finset.Icc 1 (n / 2), b (2 * i + 1) * g (n - 2 * i) := by
  let s : Finset (ℕ × ℕ) := (Finset.range (n / 2 + 1)).image (fun i ↦ (2 * i + 1, n - 2 * i))
  have hs_sub : s ⊆ Finset.antidiagonal (n + 1) := fun xy hxy ↦ by
    rcases Finset.mem_image.mp hxy with ⟨i, hi, rfl⟩
    rw [Finset.mem_antidiagonal]; have := Finset.mem_range.mp hi; omega
  have hs_zero : ∀ xy ∈ Finset.antidiagonal (n + 1), xy ∉ s → b xy.1 * g xy.2 = 0 := by
    intro ⟨u, v⟩ huv hnot; rw [Finset.mem_antidiagonal] at huv
    rcases Nat.even_or_odd u with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i by omega, hbeven i, zero_mul]
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Prod.ext rfl (by omega)⟩))
  rw [← Finset.sum_subset hs_sub hs_zero, Finset.sum_image (fun _ _ _ _ h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega),
    show Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), mul_zero, zero_add, Nat.sub_zero]

/-- Cauchy product expansion of `Complex.tanSeriesFPS` against `(c₀ + r) * α r`. -/
theorem sum_antidiagonal_complexTanSeries (n : ℕ) (c₀ : ℂ) (α : ℕ → ℂ) :
    ∑ xy ∈ Finset.antidiagonal (n + 1),
        Complex.tanSeriesFPS.coeff xy.1 * ((c₀ + (xy.2 : ℂ)) * α xy.2) =
      (c₀ + (n : ℂ)) * α n + ∑ i ∈ Finset.Icc 1 (n / 2),
        (Real.tanSeriesCoeff i : ℂ) * ((c₀ + (n : ℂ) - 2 * (i : ℂ)) * α (n - 2 * i)) := by
  rw [sum_antidiagonal_succ_even_odd n Complex.tanSeriesFPS.coeff
    (fun r ↦ (c₀ + (r : ℂ)) * α r) Complex.tanSeriesFPS_coeff_two_mul,
    Complex.tanSeriesFPS_coeff, ite_eq_left (by decide : Odd 1),
    show (1 : ℕ) / 2 = 0 by norm_num, Real.tanSeriesCoeff_zero, Complex.ofReal_one, one_mul]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 * i ≤ n := by have := (Finset.mem_Icc.mp hi).2; omega
  rw [Complex.tanSeriesFPS_coeff_two_mul_add_one i, Nat.cast_sub hi2]; push_cast; ring

/-- Cauchy power series of `invSincPow4` at `0` on radius `3`. -/
noncomputable def invSincPow4Series : FormalMultilinearSeries ℂ ℂ ℂ :=
  cauchyPowerSeries invSincPow4 0 (3 : ℝ≥0)

/-- Definitional unfolding of `invSincPow4Series`. -/
theorem invSincPow4Series_def :
    invSincPow4Series = cauchyPowerSeries invSincPow4 0 (3 : ℝ≥0) := by
  rw [invSincPow4Series]

private lemma hasFPowerSeriesOnBall_invSincPow4_three :
    HasFPowerSeriesOnBall invSincPow4 invSincPow4Series 0 (3 : ℝ≥0) := by
  refine (differentiableOn_invSincPow4.mono fun z hz ↦ ?_).hasFPowerSeriesOnBall (by norm_num)
  rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (by simpa using hz) Real.pi_gt_three

/-- Power-series expansion of `invSincPow4` at `0` on radius `2`. -/
theorem hasFPowerSeriesOnBall_invSincPow4_two :
    HasFPowerSeriesOnBall invSincPow4 invSincPow4Series 0 (2 : ℝ≥0) :=
  hasFPowerSeriesOnBall_invSincPow4_three.mono (by norm_num)
    (by exact_mod_cast (by norm_num : (2 : ℝ≥0) ≤ 3))

private lemma invSincPow4_deriv_zero : deriv invSincPow4 0 = 0 := by
  have hd : HasDerivAt invSincPow4 (deriv invSincPow4 0) 0 :=
    (differentiableOn_invSincPow4.differentiableAt (Metric.ball_mem_nhds 0 Real.pi_pos)).hasDerivAt
  have hd0 : HasDerivAt invSincPow4 (deriv invSincPow4 0) (-0) := by simpa only [neg_zero] using hd
  have hd_eq : HasDerivAt invSincPow4 (-deriv invSincPow4 0) 0 := by
    simpa only [Function.comp_def, invSincPow4_neg, mul_neg_one] using
      hd0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have : (2 : ℂ) * deriv invSincPow4 0 = 0 := by linear_combination hd.unique hd_eq
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

private lemma invSincPow4Series_coeff_succ_succ (n : ℕ) :
    ((n + 2 : ℕ) : ℂ) * invSincPow4Series.coeff (n + 2) +
      ∑ i ∈ Finset.Icc 1 ((n + 2) / 2), (Real.tanSeriesCoeff i : ℂ) *
        (((-4 : ℂ) + ((n + 2 : ℕ) : ℂ) - 2 * (i : ℂ)) *
          invSincPow4Series.coeff ((n + 2) - 2 * i)) = 0 := by
  have hfps : HasFPowerSeriesOnBall invSincPow4
      (FormalMultilinearSeries.ofScalars ℂ invSincPow4Series.coeff) 0 (2 : ℝ≥0) := by
    simpa only [← formalMultilinearSeries_eq_ofScalars invSincPow4Series] using
      hasFPowerSeriesOnBall_invSincPow4_two
  let c := invSincPow4Series.coeff
  have hsub := (hasFPowerSeriesOnBall_smul_add_mul_deriv (-4 : ℂ) hfps).hasFPowerSeriesAt
  have hid4 : HasFPowerSeriesAt (fun z ↦ 4 * z * invSincPow4 z)
      (FormalMultilinearSeries.ofScalars ℂ fun j ↦ if j = 0 then 0 else 4 * c (j - 1)) 0 := by
    have hmi := (hasFPowerSeriesOnBall_mul_id hfps).hasFPowerSeriesAt.const_smul (c := (4 : ℂ))
    rw [← FormalMultilinearSeries.ofScalars_smul] at hmi; convert hmi using 1
    · ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · congr 1; ext j; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have htan := Complex.hasFPowerSeriesOnBall_tan.hasFPowerSeriesAt
  obtain ⟨rprod, hrprod⟩ := htan.analyticAt.mul hsub.analyticAt
  have hzero : (fun z ↦ Complex.tan z * (-4 * invSincPow4 z + z * deriv invSincPow4 z) +
      4 * z * invSincPow4 z) =ᶠ[𝓝 0] 0 :=
    Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by positivity [Real.pi_pos] : 0 < Real.pi / 2))
      fun _ hz ↦ by simpa [sub_eq_add_neg, add_comm, mul_comm] using invSincPow4_ode hz
  have hcoeff0 := congrArg (fun p ↦ FormalMultilinearSeries.coeff p (n + 3))
    ((hrprod.add hid4).eq_zero_of_eventually hzero)
  rw [FormalMultilinearSeries.coeff_add, FormalMultilinearSeries.coeff_ofScalars,
    ite_eq_right (by omega : n + 3 ≠ 0), show n + 3 - 1 = n + 2 by omega] at hcoeff0
  have hcm := htan.coeff_mul hsub hrprod (n + 3)
  simp_rw [FormalMultilinearSeries.coeff_ofScalars] at hcm
  rw [sum_antidiagonal_complexTanSeries (n + 2) (-4) c] at hcm
  rw [show (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff (n + 3) = 0 by
    simp [FormalMultilinearSeries.coeff], hcm] at hcoeff0
  dsimp only [c] at hcoeff0; linear_combination hcoeff0

/-- Identification of the `m`-th coefficient of `invSincPow4Series` with
`auxPantographCoeff (-4) 1 0 m`. -/
theorem invSincPow4Series_coeff_eq (m : ℕ) :
    invSincPow4Series.coeff m = (auxPantographCoeff (-4) 1 0 m : ℂ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · have h0 := hasFPowerSeriesOnBall_invSincPow4_two.coeff_zero 1
      change invSincPow4Series.coeff 0 = _; rw [FormalMultilinearSeries.coeff, h0]
      simp [invSincPow4]
    · have h1 := hasFPowerSeriesOnBall_invSincPow4_two.factorial_smul 1 1
      rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one, invSincPow4_deriv_zero,
        Nat.factorial_one, one_smul] at h1
      change invSincPow4Series 1 (fun _ ↦ 1) = _; rw [h1]; simp
    · have hlin := invSincPow4Series_coeff_succ_succ n
      have hih_sum : ∑ i ∈ Finset.Icc 1 ((n + 2) / 2), (Real.tanSeriesCoeff i : ℂ) *
          (((-4 : ℂ) + ((n + 2 : ℕ) : ℂ) - 2 * (i : ℂ)) *
            invSincPow4Series.coeff ((n + 2) - 2 * i)) =
          ((∑ i ∈ Finset.Icc 1 ((n + 2) / 2), Real.tanSeriesCoeff i * (((-4 : ℤ) : ℝ) +
            ((n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff (-4) 1 0 ((n + 2) - 2 * i) :
            ℝ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; rw [ih ((n + 2) - 2 * i) (by omega)]; ring
      rw [hih_sum] at hlin
      have hdiv : invSincPow4Series.coeff (n + 2) = -((∑ i ∈ Finset.Icc 1 ((n + 2) / 2),
          Real.tanSeriesCoeff i * (((-4 : ℤ) : ℝ) + ((n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) *
            auxPantographCoeff (-4) 1 0 ((n + 2) - 2 * i) : ℝ) : ℂ) / ((n + 2 : ℕ) : ℂ) :=
        eq_div_of_mul_eq (by exact_mod_cast (by omega : n + 2 ≠ 0)) (by linear_combination hlin)
      rw [hdiv, auxPantographCoeff_succ_succ,
        show auxPantographDenom (-4) (n + 2) = -((n + 2 : ℕ) : ℝ) by
          rw [auxPantographDenom_eq]; norm_num, div_neg, neg_div]
      push_cast; rfl

/-- Explicit closed-form Taylor match for `k = -4` (`pantographRatio (-4) = 0`):
`auxPantographCoeff (-4) a₀ a₁ m` equals `a₀` times the `m`-th Maclaurin coefficient of
`θ ↦ (θ / Real.sin θ) ^ 4` (extended by `1` at `0`). -/
theorem auxPantographCoeff_neg_four_eq (a₀ a₁ : ℝ) (m : ℕ) :
    auxPantographCoeff (-4) a₀ a₁ m = a₀ * ((m.factorial : ℝ)⁻¹ *
      iteratedDeriv m (fun θ : ℝ ↦ if θ = 0 then 1 else (θ / Real.sin θ) ^ 4) 0) := by
  have hfps_C : HasFPowerSeriesOnBall invSincPow4 (FormalMultilinearSeries.ofScalars ℂ fun n ↦
      (auxPantographCoeff (-4) 1 0 n : ℂ)) 0 (2 : ℝ≥0) := by
    have h := formalMultilinearSeries_eq_ofScalars invSincPow4Series ▸
      hasFPowerSeriesOnBall_invSincPow4_two
    simpa only [invSincPow4Series_coeff_eq] using h
  have hfps_R := hasFPowerSeriesOnBall_re_of_complex hfps_C
  have hfun : (fun θ : ℝ ↦ (invSincPow4 (θ : ℂ)).re) =
      fun θ : ℝ ↦ if θ = 0 then 1 else (θ / Real.sin θ) ^ 4 := by
    ext θ; rw [invSincPow4_ofReal, Complex.ofReal_re]
  rw [hfun] at hfps_R
  have hfac := hfps_R.factorial_smul 1 m
  rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq,
    one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [← hfac, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    auxPantographCoeff_eq_zero_second (by norm_num) a₀ a₁ m,
    ← auxPantographCoeff_smul (-4) a₀ 1 0 m, mul_one, mul_zero]

/-- On `|θ| < π`, the `k = -4` series sums to `a₀ * (θ / Real.sin θ) ^ 4` for `θ ≠ 0`. -/
theorem hasSum_auxPantographCoeff_neg_four {a₀ a₁ θ : ℝ} (hθ0 : θ ≠ 0) (hθ : |θ| < Real.pi) :
    HasSum (fun m : ℕ ↦ auxPantographCoeff (-4) a₀ a₁ m * θ ^ m) (a₀ * (θ / Real.sin θ) ^ 4) := by
  have hz : (θ : ℂ) ∈ Metric.ball (0 : ℂ) Real.pi := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have hcoeff : ∀ m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m invSincPow4 0 =
      (auxPantographCoeff (-4) 1 0 m : ℂ) := fun m ↦ by
    have hfac := hasFPowerSeriesOnBall_invSincPow4_two.factorial_smul 1 m
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hcoef_eq : invSincPow4Series.coeff m =
        (m.factorial : ℂ)⁻¹ * iteratedDeriv m invSincPow4 0 := by
      change invSincPow4Series m (fun _ ↦ 1) = _; rw [← hfac, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    rw [← hcoef_eq, invSincPow4Series_coeff_eq]
  have hC : HasSum (fun m : ℕ ↦ (auxPantographCoeff (-4) 1 0 m : ℂ) * (θ : ℂ) ^ m)
      (invSincPow4 (θ : ℂ)) :=
    (Complex.hasSum_taylorSeries_on_ball differentiableOn_invSincPow4 hz).congr_fun fun m ↦ by
      simp only [sub_zero, smul_eq_mul, ← hcoeff m]; ring
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply, invSincPow4_ofReal, ite_eq_right hθ0, Complex.ofReal_re] at hre
  have hR : HasSum (fun m : ℕ ↦ auxPantographCoeff (-4) 1 0 m * θ ^ m) ((θ / Real.sin θ) ^ 4) :=
    hre.congr_fun fun m ↦ by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine (hR.mul_left a₀).congr_fun fun m ↦ ?_
  have hsmul := auxPantographCoeff_smul (-4) a₀ 1 0 m; rw [mul_one, mul_zero] at hsmul
  rw [← mul_assoc, ← hsmul, auxPantographCoeff_eq_zero_second (by norm_num) a₀ a₁ m]

/-! ### Geometric `(1 / 2) ^ m` and `(2 / π) ^ m` growth bounds for all `k : ℤ` -/

private lemma abs_auxPantographDenom_ge {k : ℤ} (hk : k ≠ -4) {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ m - m - 1 ≤ |auxPantographDenom k m| := by
  have _ := hm; rw [auxPantographDenom_eq]
  have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rcases lt_or_gt_of_ne hk with hklt | hkgt
  · have hkR : (1 : ℝ) ≤ -((k : ℝ) + 4) := by exact_mod_cast (by omega : 1 ≤ -(k + 4))
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact (calc (2 : ℝ) ^ m - (m : ℝ) - 1 ≤ ((2 : ℝ) ^ m - 1) * 1 + (m : ℝ) := by linarith
      _ ≤ ((2 : ℝ) ^ m - 1) * (-((k : ℝ) + 4)) + (m : ℝ) := by gcongr
      _ = -((2 : ℝ) ^ m * ((k : ℝ) + 4) - ((k : ℝ) + (m : ℝ) + 4)) := by ring).trans
      (neg_le_abs _)
  · have hkR : (1 : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast (by omega : 1 ≤ k + 4)
    exact (calc (2 : ℝ) ^ m - (m : ℝ) - 1 = ((2 : ℝ) ^ m - 1) * 1 - (m : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ m - 1) * ((k : ℝ) + 4) - (m : ℝ) := by gcongr
      _ = (2 : ℝ) ^ m * ((k : ℝ) + 4) - ((k : ℝ) + (m : ℝ) + 4) := by ring).trans
      (le_abs_self _)

private lemma nat_cube_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2n : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h3n : 3 * n ^ 2 + 3 * n + 1 ≤ n ^ 3 := calc
      3 * n ^ 2 + 3 * n + 1 ≤ 3 * n ^ 2 + n ^ 2 + n ^ 2 := by nlinarith
      _ ≤ 10 * n ^ 2 := by nlinarith
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn
      _ = n ^ 3 := by ring
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      rw [show (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + 3 * n + 1) by ring]; omega
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma exists_pos_abs_auxPantographCoeff_le_half_of_ne_neg_four {k : ℤ} (hk : k ≠ -4)
    (a₀ a₁ : ℝ) : ∃ M > 0, ∀ m : ℕ, |auxPantographCoeff k a₀ a₁ m| ≤ M * (1 / 2) ^ m := by
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (2 / Real.pi) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity [Real.pi_pos])
      ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 3 / 16)))
  let N : ℕ := max (max 10 (k.natAbs + 2)) N₀
  let M : ℝ := 1 + ∑ r ∈ Finset.range (N + 1), |auxPantographCoeff k a₀ a₁ r| * (2 : ℝ) ^ r
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range (N + 1), |auxPantographCoeff k a₀ a₁ r| * (2 : ℝ) ^ r :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨M, by linarith, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmN : m ≤ N
    · have hle : |auxPantographCoeff k a₀ a₁ m| * (2 : ℝ) ^ m ≤
          ∑ r ∈ Finset.range (N + 1), |auxPantographCoeff k a₀ a₁ r| * (2 : ℝ) ^ r :=
        Finset.single_le_sum (f := fun r ↦ |auxPantographCoeff k a₀ a₁ r| * (2 : ℝ) ^ r)
          (fun r _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      rw [show |auxPantographCoeff k a₀ a₁ m| =
          (|auxPantographCoeff k a₀ a₁ m| * (2 : ℝ) ^ m) * (1 / 2) ^ m by
        rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hm10 : 10 ≤ m := le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_of_not_ge hmN)
      have hmk : k.natAbs + 2 ≤ m :=
        le_trans ((le_max_right _ _).trans (le_max_left _ _)) (le_of_not_ge hmN)
      have hmN₀ : N₀ ≤ m := le_trans (le_max_right _ _) (le_of_not_ge hmN)
      rw [auxPantographCoeff_eq_of_two_le k a₀ a₁ (by omega), abs_div]
      have hcube : (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_cube_le_two_pow hm10
      have hmR : (10 : ℝ) ≤ m := by exact_mod_cast hm10
      have hden_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ m ≤ |auxPantographDenom k m| := by
        have hm2 : (10 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hm3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
        have h1 : (m : ℝ) + 1 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by linarith
        linarith [abs_auxPantographDenom_ge hk (by omega : 2 ≤ m)]
      have hden_pos : (0 : ℝ) < |auxPantographDenom k m| := lt_of_lt_of_le (by positivity) hden_ge
      have h4pi_ge : (1 : ℝ) ≤ 4 / Real.pi :=
        (one_le_div Real.pi_pos).mpr Real.pi_lt_four.le
      have hterm : ∀ i ∈ Finset.Icc 1 (m / 2), |Real.tanSeriesCoeff i *
          ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ (m - 2 * i)| ≤
          (8 / 3 : ℝ) * (m : ℝ) * (4 / Real.pi) ^ m * M * (1 / 2) ^ m := fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : 2 * i ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
        have htau : |Real.tanSeriesCoeff i| ≤
            (4 / 3 : ℝ) * (4 / Real.pi) ^ m * (1 / 2) ^ (2 * i) := by
          rw [abs_of_nonneg (Real.tanSeriesCoeff_nonneg i)]
          calc Real.tanSeriesCoeff i ≤ (4 / 3 : ℝ) * (2 / Real.pi) ^ (2 * i) :=
                Real.tanSeriesCoeff_le i
            _ = (4 / 3 : ℝ) * ((4 / Real.pi) ^ (2 * i) * (1 / 2) ^ (2 * i)) := by
                rw [← mul_pow]; congr 2; ring
            _ ≤ (4 / 3 : ℝ) * ((4 / Real.pi) ^ m * (1 / 2) ^ (2 * i)) := by
                gcongr
            _ = (4 / 3 : ℝ) * (4 / Real.pi) ^ m * (1 / 2) ^ (2 * i) := by ring
        have hlin : |(k : ℝ) + (m : ℝ) - 2 * (i : ℝ)| ≤ 2 * (m : ℝ) := by
          have hk_le : |(k : ℝ)| ≤ (m : ℝ) := by
            rw [show |(k : ℝ)| = (k.natAbs : ℝ) by simp]; exact_mod_cast (by omega : k.natAbs ≤ m)
          have hsub_nn : (0 : ℝ) ≤ (m : ℝ) - 2 * (i : ℝ) := by
            have h2i : (2 * i : ℝ) ≤ m := by exact_mod_cast hi2
            linarith
          have hsub_le : |(m : ℝ) - 2 * (i : ℝ)| ≤ m := by
            rw [abs_of_nonneg hsub_nn]; linarith [Nat.cast_nonneg (α := ℝ) i]
          rw [show (k : ℝ) + (m : ℝ) - 2 * (i : ℝ) = (k : ℝ) + ((m : ℝ) - 2 * (i : ℝ)) by ring]
          exact (abs_add_le _ _).trans (by linarith)
        have hih := ih (m - 2 * i) (by omega); rw [abs_mul, abs_mul]
        calc |Real.tanSeriesCoeff i| * |(k : ℝ) + (m : ℝ) - 2 * (i : ℝ)| *
              |auxPantographCoeff k a₀ a₁ (m - 2 * i)|
            ≤ ((4 / 3 : ℝ) * (4 / Real.pi) ^ m * (1 / 2) ^ (2 * i)) * (2 * (m : ℝ)) *
                (M * (1 / 2) ^ (m - 2 * i)) := by gcongr
          _ = (8 / 3 : ℝ) * (m : ℝ) * (4 / Real.pi) ^ m * M *
                ((1 / 2) ^ (2 * i) * (1 / 2) ^ (m - 2 * i)) := by ring
          _ = (8 / 3 : ℝ) * (m : ℝ) * (4 / Real.pi) ^ m * M * (1 / 2) ^ m := by
              rw [← pow_add, Nat.add_sub_of_le hi2]
      have hsum_abs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
      rw [nsmul_eq_mul] at hsum_abs
      have hcard : ((Finset.Icc 1 (m / 2)).card : ℝ) ≤ (m : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : m / 2 + 1 - 1 ≤ m)
      have hcoeff_le : (8 / 3 : ℝ) * (m : ℝ) ^ 2 * (4 / Real.pi) ^ m ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
        have hsmall := hN₀ m hmN₀
        calc (8 / 3 : ℝ) * (m : ℝ) ^ 2 * (4 / Real.pi) ^ m
            = (1 / 2 : ℝ) * (2 : ℝ) ^ m * ((16 / 3 : ℝ) * ((m : ℝ) ^ 2 * (2 / Real.pi) ^ m)) := by
              rw [show (4 / Real.pi : ℝ) = 2 * (2 / Real.pi) by ring, mul_pow]; ring
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m * 1 := by gcongr; linarith
          _ = (1 / 2 : ℝ) * (2 : ℝ) ^ m := mul_one _
      have hnum_le : |∑ i ∈ Finset.Icc 1 (m / 2), Real.tanSeriesCoeff i *
          ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) * auxPantographCoeff k a₀ a₁ (m - 2 * i)| ≤
          |auxPantographDenom k m| * (M * (1 / 2) ^ m) := calc
        _ ≤ (m : ℝ) * ((8 / 3 : ℝ) * (m : ℝ) * (4 / Real.pi) ^ m * M * (1 / 2) ^ m) :=
            hsum_abs.trans (mul_le_mul_of_nonneg_right hcard (by positivity [Real.pi_pos]))
        _ = ((8 / 3 : ℝ) * (m : ℝ) ^ 2 * (4 / Real.pi) ^ m) * (M * (1 / 2) ^ m) := by ring
        _ ≤ |auxPantographDenom k m| * (M * (1 / 2) ^ m) := by
            gcongr; exact hcoeff_le.trans hden_ge
      exact (div_le_iff₀ hden_pos).mpr (by simpa [mul_comm] using hnum_le)

/-- Geometric `(1 / 2) ^ m` growth bound for `auxPantographCoeff k a₀ a₁` for all `k : ℤ`
(giving convergence radius at least `2 > π / 2`). -/
theorem exists_pos_abs_auxPantographCoeff_le_half (k : ℤ) (a₀ a₁ : ℝ) :
    ∃ M > 0, ∀ m : ℕ, |auxPantographCoeff k a₀ a₁ m| ≤ M * (1 / 2) ^ m := by
  by_cases hk : k = -4
  · subst hk
    have hr_lt : ((2 : ℝ≥0) : ℝ≥0∞) < invSincPow4Series.radius :=
      lt_of_lt_of_le (by exact_mod_cast (by norm_num : (2 : ℝ≥0) < 3))
        hasFPowerSeriesOnBall_invSincPow4_three.r_le
    obtain ⟨C, _, hC⟩ := invSincPow4Series.norm_mul_pow_le_of_lt_radius hr_lt
    let M : ℝ := (|a₀| + 1) * (C + 1)
    have hC0 : 0 ≤ C := by
      have h0 := hC 0; simp only [pow_zero, mul_one] at h0
      exact (norm_nonneg (invSincPow4Series 0)).trans h0
    refine ⟨M, by positivity, fun m ↦ ?_⟩
    have hC_m : |auxPantographCoeff (-4) 1 0 m| * (2 : ℝ) ^ m ≤ C := by
      have hnorm : ‖invSincPow4Series m‖ = |auxPantographCoeff (-4) 1 0 m| := by
        rw [formalMultilinearSeries_eq_ofScalars invSincPow4Series,
          FormalMultilinearSeries.ofScalars_norm, invSincPow4Series_coeff_eq, Complex.norm_real,
          Real.norm_eq_abs]
      simpa [hnorm] using hC m
    have hsmul : auxPantographCoeff (-4) a₀ a₁ m = a₀ * auxPantographCoeff (-4) 1 0 m := by
      rw [auxPantographCoeff_eq_zero_second (by norm_num) a₀ a₁ m]
      simpa [mul_one, mul_zero] using auxPantographCoeff_smul (-4) a₀ 1 0 m
    have h1 : |auxPantographCoeff (-4) 1 0 m| ≤ (C + 1) * (1 / 2) ^ m := by
      rw [show |auxPantographCoeff (-4) 1 0 m| =
          (|auxPantographCoeff (-4) 1 0 m| * (2 : ℝ) ^ m) * (1 / 2) ^ m by
        rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]]
      exact mul_le_mul_of_nonneg_right (hC_m.trans (by linarith)) (by positivity)
    calc |auxPantographCoeff (-4) a₀ a₁ m| = |a₀| * |auxPantographCoeff (-4) 1 0 m| := by
          rw [hsmul, abs_mul]
      _ ≤ (|a₀| + 1) * ((C + 1) * (1 / 2) ^ m) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
      _ = M * (1 / 2) ^ m := by simp only [M]; ring
  · exact exists_pos_abs_auxPantographCoeff_le_half_of_ne_neg_four hk a₀ a₁

/-- Geometric `(2 / π) ^ m` growth bound for `auxPantographCoeff k a₀ a₁` for all `k : ℤ`. -/
theorem exists_pos_abs_auxPantographCoeff_le (k : ℤ) (a₀ a₁ : ℝ) :
    ∃ M > 0, ∀ m : ℕ, |auxPantographCoeff k a₀ a₁ m| ≤ M * (2 / Real.pi) ^ m := by
  obtain ⟨M, hM, hhalf⟩ := exists_pos_abs_auxPantographCoeff_le_half k a₀ a₁
  have hle : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  refine ⟨M, hM, fun m ↦ (hhalf m).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hle m) hM.le

end Papers.arxiv_2206_09510
