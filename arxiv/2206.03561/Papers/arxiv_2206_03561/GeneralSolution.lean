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

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic

/-!
# General Solution of the Generalized Reciprocal Equation for `arXiv:2206.03561`

This module formalizes the Section 2 general solution of the generalized reciprocal functional
Eq. (1.10) and explicit counterexamples to the unamended hypotheses and proof steps
of Section 2 from Idir Sadani's *"Stability of a new generalized reciprocal type functional
equation"* (`arXiv:2206.03561`). The concluding Section 5 functional Eq. (5.1) is
formalized in `Papers.arxiv_2206_03561.ConclusionEquation`.

## Main declarations

- `Papers.arxiv_2206_03561.counterexample_sec2_theo1_unrestricted_domain`:
  shows that for every `l ≥ 1` and `c ≠ 0` (`0 < c ∨ ¬ 4 ∣ l`), the denominator expression
  `4 * (f y)^(2/l) - (f x)^(2/l)` for `f(x) = c / x^l` vanishes at `(x, y) = (1, 2)`.
- `Papers.arxiv_2206_03561.counterexample_sec2_theo1_discontinuous`:
  illustrates why the proof in `main.tex` lines 134–142 cannot deduce `f(x) = c / x^l` from
  diagonal scaling `f(3x) = 3^(-l) f(x)` alone without off-diagonal evaluations and continuity
  (not a counterexample to Theorem 1's statement, which assumes both continuity and
  Eq. (1.10)): `f(x) = (if ∃ k : ℤ, x = 3^k then 2 else 1) / |x|^l` satisfies `0 < f x` and
  `f(3x) = 3^(-l) f(x)` everywhere, yet is neither of the form `c / x^l` nor a solution of
  Eq. (1.10).
- `Papers.arxiv_2206_03561.general_solution_eq0`,
  `Papers.arxiv_2206_03561.general_solution_eq0_iff`,
  `Papers.arxiv_2206_03561.general_solution_eq0_witness`:
  repaired Section 2 characterization showing that every continuous nowhere-zero solution `f`
  of `IsReciprocalEqReal l f` (`l ≥ 1`, with `¬ 4 ∣ l ∨ ∀ x, 0 < f x`) has the form
  `f(x) = c / x^l` for a unique `c ≠ 0`, together with the non-vacuity witness `f(x) = 1 / x^l`.
- `Papers.arxiv_2206_03561.counterexample_sec2_theo1_vacuous_hypotheses`:
  shows that requiring `4 * (f y)^(2/l) - (f x)^(2/l) ≠ 0` for all `x, y ∈ ℝˣ` makes the
  hypotheses of Theorem 1 vacuous for every `l ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`):
  - Section 2, Theorem 1 (lines 129–142):
    `counterexample_sec2_theo1_unrestricted_domain`,
    `counterexample_sec2_theo1_discontinuous`,
    `general_solution_eq0`, `counterexample_sec2_theo1_vacuous_hypotheses`,
    `general_solution_eq0_iff`, `general_solution_eq0_witness`.

## Formalization notes

- Section 2, Theorem 1 (`main.tex` lines 129–142):
  1. Requiring `4 f(y)^(2/l) - f(x)^(2/l) ≠ 0` for all `x, y ∈ ℝˣ` makes the hypotheses
     vacuous on `f(x) = c / x^l` at `(x, y) = (1, 2)`
     (`counterexample_sec2_theo1_vacuous_hypotheses`).
  2. When `4 ∣ l`, `2/l` has an even reduced denominator, so real-valued fractional powers
     require `0 < f x` on `ℝˣ`.
  3. The proof (`main.tex` lines 134–142) deduces `f(x) = c / x^l` solely from diagonal scaling
     `f(3x) = 3^(-l) f(x)` without invoking continuity or off-diagonal evaluations
     (`counterexample_sec2_theo1_discontinuous`).
  See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md`.
-/

public section

namespace Papers.arxiv_2206_03561

open Finset Filter Topology

/-! ### Part 1: Section 2 Domain and Proof-Step Counterexamples -/

private theorem realRatPow_two_double {u : ℝ} (m : ℕ) :
    realRatPow u 2 (m + m) = realRatPow u 1 m := by
  have hg2 : Nat.gcd (2 * 1) (2 * m) = 2 * Nat.gcd 1 m := Nat.gcd_mul_left 2 1 m
  have hp2 : 2 / Nat.gcd 2 (m + m) = 1 / Nat.gcd 1 m := by
    have h2 : (2 : ℕ) = 2 * 1 := rfl
    rw [← two_mul m, h2, hg2, Nat.mul_div_mul_left 1 (Nat.gcd 1 m) (by norm_num)]
  have hq2 : (m + m) / Nat.gcd 2 (m + m) = m / Nat.gcd 1 m := by
    have h2 : (2 : ℕ) = 2 * 1 := rfl
    rw [← two_mul m, h2, hg2, Nat.mul_div_mul_left m (Nat.gcd 1 m) (by norm_num)]
  have hexp : ((2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = ((1 : ℕ) : ℝ) / (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      push_cast
      field_simp
      ring
  simp only [realRatPow_def, hp2, hq2, hexp]

private theorem odd_and_not_four_dvd_of_add_self {m : ℕ} (hm : 0 < m + m)
    (h4 : ¬ 4 ∣ m + m) : 0 < m ∧ Odd m ∧ ¬ 4 ∣ m := by
  have hm_pos : 0 < m := by omega
  have hm_odd : Odd m := by
    by_contra hme
    rw [Nat.not_odd_iff_even] at hme
    obtain ⟨k, rfl⟩ := hme
    exact h4 ⟨k, by ring⟩
  have h4m : ¬ 4 ∣ m := fun ⟨k, hk⟩ ↦
    (Nat.not_even_iff_odd.mpr hm_odd) ⟨2 * k, by omega⟩
  exact ⟨hm_pos, hm_odd, h4m⟩

/-- For every `l ≥ 1` and `c ≠ 0` (`0 < c ∨ ¬ 4 ∣ l`), the denominator
`4 * (f y)^(2/l) - (f x)^(2/l)` for `f(x) = c / x^l` vanishes at `(1, 2)`. -/
theorem counterexample_sec2_theo1_unrestricted_domain {l : ℕ} (hl : 1 ≤ l) {c : ℝ}
    (hc : c ≠ 0) (hdom : 0 < c ∨ ¬ 4 ∣ l) :
    ¬ ∀ x y : ℝˣ,
      4 * realRatPow (c / (y : ℝ) ^ l) 2 l - realRatPow (c / (x : ℝ) ^ l) 2 l ≠ 0 := by
  intro hall
  have h12 := hall 1 (nzReal 2 (by norm_num))
  simp only [Units.val_one, one_pow, div_one, coe_nzReal] at h12
  apply h12
  by_cases hcpos : 0 < c
  · have h2pos : 0 ≤ c / (2 : ℝ) ^ l := by positivity
    rw [realRatPow_of_nonneg hcpos.le, realRatPow_of_nonneg h2pos,
      Real.div_rpow hcpos.le (by positivity)]
    have h2pow : ((2 : ℝ) ^ l) ^ (((2 : ℕ) : ℝ) / (l : ℝ)) = 4 := by
      have hbase : ((2 : ℝ) ^ l) = (2 : ℝ) ^ (l : ℝ) := (Real.rpow_natCast (2 : ℝ) l).symm
      rw [hbase, ← Real.rpow_mul (by norm_num)]
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : (l : ℝ) * (((2 : ℕ) : ℝ) / (l : ℝ)) = (2 : ℝ) := by
        push_cast
        field_simp
      rw [hexp]
      norm_num
    rw [h2pow]
    ring
  · have hcneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hcpos) hc
    have h4 : ¬ 4 ∣ l := hdom.resolve_left hcpos
    by_cases hl_odd : Odd l
    · set c0 : ℝ := -((-c) ^ (1 / (l : ℝ)))
      have hc0l : c0 ^ l = c := by
        rw [hl_odd.neg_pow ((-c) ^ (1 / (l : ℝ))),
          ← Real.rpow_natCast ((-c) ^ (1 / (l : ℝ))) l, ← Real.rpow_mul (by linarith)]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hl0]
      have h1 : realRatPow c 2 l = c0 ^ 2 := by
        rw [← hc0l]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inl even_two)
      have h2 : realRatPow (c / (2 : ℝ) ^ l) 2 l = (c0 / 2) ^ 2 := by
        have hdiv : c / (2 : ℝ) ^ l = (c0 / 2) ^ l := by rw [div_pow, hc0l]
        rw [hdiv]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inl even_two)
      rw [h1, h2]
      ring
    · have hl_even : Even l := Nat.not_odd_iff_even.mp hl_odd
      obtain ⟨m, rfl⟩ := hl_even
      obtain ⟨hm_pos, hm_odd, h4m⟩ := odd_and_not_four_dvd_of_add_self hl h4
      set c0 : ℝ := -((-c) ^ (1 / (m : ℝ)))
      have hc0m : c0 ^ m = c := by
        rw [hm_odd.neg_pow ((-c) ^ (1 / (m : ℝ))),
          ← Real.rpow_natCast ((-c) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul (by linarith)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp [hm0]
      have h1 : realRatPow c 2 (m + m) = c0 := by
        rw [realRatPow_two_double, ← hc0m]
        simpa using realRatPow_pow_of_not_four_dvd (a := c0) (p := 1) hm_pos h4m (Or.inr hm_odd)
      have h2 : realRatPow (c / (2 : ℝ) ^ (m + m)) 2 (m + m) = c0 / 4 := by
        rw [realRatPow_two_double]
        have hdiv : c / (2 : ℝ) ^ (m + m) = (c0 / 4) ^ m := by
          rw [div_pow, hc0m, ← two_mul m, pow_mul]
          norm_num
        rw [hdiv]
        simpa using
          realRatPow_pow_of_not_four_dvd (a := c0 / 4) (p := 1) hm_pos h4m (Or.inr hm_odd)
      rw [h1, h2]
      ring

/-- Non-reciprocal positive witness `f(x) = (if ∃ k : ℤ, x = 3^k then 2 else 1) / |x|^l`
satisfying `f(3x) = 3^(-l) * f(x)` everywhere on `ℝˣ`. -/
noncomputable def discontinuousPowAbsWitness (l : ℕ) (x : ℝˣ) : ℝ := by
  classical
  exact (if ∃ k : ℤ, (x : ℝ) = (3 : ℝ) ^ k then (2 : ℝ) else (1 : ℝ)) / |(x : ℝ)| ^ l

theorem discontinuousPowAbsWitness_def (l : ℕ) (x : ℝˣ) :
    discontinuousPowAbsWitness l x =
      (by
        classical
        exact (if ∃ k : ℤ, (x : ℝ) = (3 : ℝ) ^ k then (2 : ℝ) else (1 : ℝ)) /
          |(x : ℝ)| ^ l) := by
  rfl

private theorem discontinuousPowAbsWitness_eq_two {l : ℕ} {x : ℝˣ}
    (h : ∃ k : ℤ, (x : ℝ) = (3 : ℝ) ^ k) :
    discontinuousPowAbsWitness l x = 2 / |(x : ℝ)| ^ l := by
  rw [discontinuousPowAbsWitness_def]
  split_ifs
  rfl

private theorem discontinuousPowAbsWitness_eq_one {l : ℕ} {x : ℝˣ}
    (h : ¬ ∃ k : ℤ, (x : ℝ) = (3 : ℝ) ^ k) :
    discontinuousPowAbsWitness l x = 1 / |(x : ℝ)| ^ l := by
  rw [discontinuousPowAbsWitness_def]
  split_ifs
  rfl

private theorem exists_zpow_three_mul_iff (x : ℝ) :
    (∃ k : ℤ, 3 * x = (3 : ℝ) ^ k) ↔ (∃ k : ℤ, x = (3 : ℝ) ^ k) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, ← hk]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, ← hk]
    ring

private theorem not_exists_zpow_three_of_between {x : ℝ} {k : ℤ}
    (hlo : (3 : ℝ) ^ k < x) (hhi : x < (3 : ℝ) ^ (k + 1)) :
    ¬ ∃ m : ℤ, x = (3 : ℝ) ^ m := by
  rintro ⟨m, rfl⟩
  have h3gt : (1 : ℝ) < 3 := by norm_num
  rcases le_or_gt m k with hmk | hkm
  · have hle : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ k :=
      (zpow_le_zpow_iff_right₀ h3gt).mpr hmk
    linarith
  · have hle : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ m :=
      (zpow_le_zpow_iff_right₀ h3gt).mpr (by omega)
    linarith

private theorem discontinuousPowAbsWitness_mul_three (l : ℕ) (x : ℝˣ) :
    discontinuousPowAbsWitness l (nzReal 3 (by norm_num) * x) =
      (1 / (3 : ℝ) ^ l) * discontinuousPowAbsWitness l x := by
  have hiff := exists_zpow_three_mul_iff (x : ℝ)
  have habs : |((nzReal 3 (by norm_num) * x : ℝˣ) : ℝ)| ^ l =
      (3 : ℝ) ^ l * |(x : ℝ)| ^ l := by
    simp only [Units.val_mul, coe_nzReal]
    rw [abs_mul, abs_of_pos (by norm_num), mul_pow]
  by_cases hex : ∃ k : ℤ, (x : ℝ) = (3 : ℝ) ^ k
  · have hex' : ∃ k : ℤ, ((nzReal 3 (by norm_num) * x : ℝˣ) : ℝ) = (3 : ℝ) ^ k := by
      simpa only [Units.val_mul, coe_nzReal] using hiff.mpr hex
    rw [discontinuousPowAbsWitness_eq_two hex', discontinuousPowAbsWitness_eq_two hex, habs]
    ring
  · have hex' : ¬ ∃ k : ℤ, ((nzReal 3 (by norm_num) * x : ℝˣ) : ℝ) = (3 : ℝ) ^ k := by
      simpa only [Units.val_mul, coe_nzReal] using fun h ↦ hex (hiff.mp h)
    rw [discontinuousPowAbsWitness_eq_one hex', discontinuousPowAbsWitness_eq_one hex, habs]
    ring

/-- Diagonal scaling `f(3x) = 3^(-l) * f(x)` alone does not imply `f(x) = c / x^l` without
off-diagonal evaluations and continuity: `discontinuousPowAbsWitness l` is strictly positive and
satisfies `f(3x) = 3^(-l) * f(x)` (and `diffOpReal l f x x = 0`) for all `x : ℝˣ`, yet is
neither of the form `c / x^l` nor a solution of `IsReciprocalEqReal l`. -/
theorem counterexample_sec2_theo1_discontinuous {l : ℕ} (hl : 0 < l) :
    ∃ f : ℝˣ → ℝ,
      (∀ x : ℝˣ, 0 < f x) ∧
      (∀ x : ℝˣ, f (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * f x) ∧
      (∀ x : ℝˣ, diffOpReal l f x x = 0) ∧
      (¬ ∃ c : ℝ, ∀ x : ℝˣ, f x = c / (x : ℝ) ^ l) ∧
      ¬ IsReciprocalEqReal l f := by
  classical
  refine ⟨discontinuousPowAbsWitness l, ?_, discontinuousPowAbsWitness_mul_three l, ?_, ?_, ?_⟩
  · intro x
    rw [discontinuousPowAbsWitness_def]
    have habs : 0 < |(x : ℝ)| ^ l := pow_pos (abs_pos.mpr x.ne_zero) l
    split_ifs
    · exact div_pos (by norm_num) habs
    · exact div_pos one_pos habs
  · intro x
    have hpos : 0 < discontinuousPowAbsWitness l x := by
      rw [discontinuousPowAbsWitness_def]
      have habs : 0 < |(x : ℝ)| ^ l := pow_pos (abs_pos.mpr x.ne_zero) l
      split_ifs
      · exact div_pos (by norm_num) habs
      · exact div_pos one_pos habs
    rw [diffOpReal_self_of_pos hl (discontinuousPowAbsWitness l) hpos,
      discontinuousPowAbsWitness_mul_three l x, sub_self]
  · rintro ⟨c, hc⟩
    have h1 := hc 1
    have h2 := hc (nzReal 2 (by norm_num))
    have hex1 : ∃ k : ℤ, ((1 : ℝˣ) : ℝ) = (3 : ℝ) ^ k := ⟨0, by norm_num⟩
    have hex2 : ¬ ∃ k : ℤ, ((nzReal 2 (by norm_num) : ℝˣ) : ℝ) = (3 : ℝ) ^ k := by
      simp only [coe_nzReal]
      exact not_exists_zpow_three_of_between (k := 0) (by norm_num) (by norm_num)
    rw [discontinuousPowAbsWitness_eq_two hex1] at h1
    rw [discontinuousPowAbsWitness_eq_one hex2] at h2
    simp only [Units.val_one, abs_one, one_pow, div_one, coe_nzReal] at h1 h2
    have habs2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [habs2, ← h1] at h2
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    have hnum : (1 : ℝ) = 2 := by
      calc
        (1 : ℝ) = (1 / (2 : ℝ) ^ l) * (2 : ℝ) ^ l := by field_simp
        _ = (2 / (2 : ℝ) ^ l) * (2 : ℝ) ^ l := by rw [h2]
        _ = 2 := by field_simp
    norm_num at hnum
  · intro hrec
    set x4 : ℝˣ := nzReal 4 (by norm_num)
    set y5 : ℝˣ := nzReal 5 (by norm_num)
    have hp : 2 * (x4 : ℝ) + (y5 : ℝ) ≠ 0 := by
      simp only [x4, y5, coe_nzReal]
      norm_num
    have hm : 2 * (x4 : ℝ) - (y5 : ℝ) ≠ 0 := by
      simp only [x4, y5, coe_nzReal]
      norm_num
    have hx4_not : ¬ ∃ k : ℤ, (x4 : ℝ) = (3 : ℝ) ^ k := by
      simp only [x4, coe_nzReal]
      exact not_exists_zpow_three_of_between (k := 1) (by norm_num) (by norm_num)
    have hy5_not : ¬ ∃ k : ℤ, (y5 : ℝ) = (3 : ℝ) ^ k := by
      simp only [y5, coe_nzReal]
      exact not_exists_zpow_three_of_between (k := 1) (by norm_num) (by norm_num)
    have hp_not : ¬ ∃ k : ℤ, ((nzReal (2 * (x4 : ℝ) + (y5 : ℝ)) hp : ℝˣ) : ℝ) = (3 : ℝ) ^ k := by
      simp only [coe_nzReal, x4, y5]
      exact not_exists_zpow_three_of_between (k := 2) (by norm_num) (by norm_num)
    have hm_yes : ∃ k : ℤ, ((nzReal (2 * (x4 : ℝ) - (y5 : ℝ)) hm : ℝˣ) : ℝ) = (3 : ℝ) ^ k := by
      refine ⟨1, ?_⟩
      simp only [coe_nzReal, x4, y5]
      norm_num
    have hfx4 : discontinuousPowAbsWitness l x4 = 1 / (4 : ℝ) ^ l := by
      rw [discontinuousPowAbsWitness_eq_one hx4_not]
      simp only [x4, coe_nzReal, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hfy5 : discontinuousPowAbsWitness l y5 = 1 / (5 : ℝ) ^ l := by
      rw [discontinuousPowAbsWitness_eq_one hy5_not]
      simp only [y5, coe_nzReal, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hfp : discontinuousPowAbsWitness l (nzReal (2 * (x4 : ℝ) + (y5 : ℝ)) hp) =
        1 / (13 : ℝ) ^ l := by
      rw [discontinuousPowAbsWitness_eq_one hp_not]
      simp only [coe_nzReal, x4, y5]
      have h13 : |(2 * (4 : ℝ) + 5)| = 13 := by norm_num
      rw [h13]
    have hfm : discontinuousPowAbsWitness l (nzReal (2 * (x4 : ℝ) - (y5 : ℝ)) hm) =
        2 / (3 : ℝ) ^ l := by
      rw [discontinuousPowAbsWitness_eq_two hm_yes]
      simp only [coe_nzReal, x4, y5]
      have h3 : |(2 * (4 : ℝ) - 5)| = 3 := by norm_num
      rw [h3]
    have hr4 : realRatPow (1 / (4 : ℝ) ^ l) 2 l = 1 / 16 := by
      have hdiv : (1 : ℝ) / (4 : ℝ) ^ l = (1 / 4 : ℝ) ^ l := by rw [one_div_pow]
      rw [hdiv, realRatPow_pow_of_nonneg (by norm_num) 2 l hl]
      norm_num
    have hr5 : realRatPow (1 / (5 : ℝ) ^ l) 2 l = 1 / 25 := by
      have hdiv : (1 : ℝ) / (5 : ℝ) ^ l = (1 / 5 : ℝ) ^ l := by rw [one_div_pow]
      rw [hdiv, realRatPow_pow_of_nonneg (by norm_num) 2 l hl]
      norm_num
    have hden : 4 * realRatPow (discontinuousPowAbsWitness l y5) 2 l -
        realRatPow (discontinuousPowAbsWitness l x4) 2 l ≠ 0 := by
      rw [hfx4, hfy5, hr4, hr5]
      norm_num
    have hdiff := hrec x4 y5 hp hm hden
    rw [diffOpReal_eq_of_ne l (discontinuousPowAbsWitness l) hp hm, hfx4, hfy5, hfp, hfm] at hdiff
    have hg := (isReciprocalEqReal_iff l (fun z : ℝˣ ↦ (1 : ℝ) / (z : ℝ) ^ l)).mp
      (isReciprocalEqReal_const_div_pow hl one_pos) x4 y5 hp hm (by
        simp only [x4, y5, coe_nzReal]
        rw [hr4, hr5]
        norm_num)
    simp only [x4, y5, coe_nzReal] at hg hdiff
    have hnum13 : (2 : ℝ) * 4 + 5 = 13 := by norm_num
    have hnum3 : (2 : ℝ) * 4 - 5 = 3 := by norm_num
    rw [hnum13, hnum3] at hg
    rw [← hg] at hdiff
    have hsub : (1 / (13 : ℝ) ^ l + 2 / (3 : ℝ) ^ l) -
        (1 / (13 : ℝ) ^ l + 1 / (3 : ℝ) ^ l) = 1 / (3 : ℝ) ^ l := by ring
    rw [hsub] at hdiff
    have hpos3 : (0 : ℝ) < 1 / (3 : ℝ) ^ l := by positivity
    linarith

/-! ### Part 2: Repaired Section 2 General Solution of Eq. (1.10) -/

private theorem realRatPow_mul_of_pos {c : ℝ} (hc : 0 < c) (u : ℝ) (p q : ℕ) :
    realRatPow (c * u) p q = c ^ ((p : ℝ) / (q : ℝ)) * realRatPow u p q := by
  rw [realRatPow_def, realRatPow_def]
  dsimp only
  have hcu : 0 ≤ c * u ↔ 0 ≤ u := mul_nonneg_iff_of_pos_left hc
  by_cases hu : 0 ≤ u
  · have hcu' : 0 ≤ c * u := hcu.mpr hu
    rw [ite_eq_left hcu', ite_eq_left hu, Real.mul_rpow hc.le hu]
  · have hcu' : ¬ 0 ≤ c * u := fun h ↦ hu (hcu.mp h)
    rw [ite_eq_right hcu', ite_eq_right hu]
    split_ifs with hodd heven
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
      ring
    · ring

private theorem realRatPow_two_pow_cancel {l : ℕ} (hl : 0 < l) {u : ℝ}
    (hdom : ¬ 4 ∣ l ∨ 0 < u) :
    (realRatPow u 2 l) ^ l = u ^ 2 := by
  rcases lt_trichotomy u 0 with huneg | rfl | hupos
  · have h4 : ¬ 4 ∣ l := hdom.resolve_right (not_lt.mpr huneg.le)
    by_cases hl_odd : Odd l
    · set r : ℝ := -((-u) ^ (1 / (l : ℝ)))
      have hrl : r ^ l = u := by
        rw [hl_odd.neg_pow ((-u) ^ (1 / (l : ℝ))),
          ← Real.rpow_natCast ((-u) ^ (1 / (l : ℝ))) l, ← Real.rpow_mul (by linarith)]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        simp [hl0]
      have h2 : realRatPow u 2 l = r ^ 2 := by
        rw [← hrl]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inl even_two)
      rw [h2, ← pow_mul, mul_comm 2 l, pow_mul, hrl]
    · have hl_even : Even l := Nat.not_odd_iff_even.mp hl_odd
      obtain ⟨m, rfl⟩ := hl_even
      obtain ⟨hm_pos, hm_odd, h4m⟩ := odd_and_not_four_dvd_of_add_self hl h4
      set r : ℝ := -((-u) ^ (1 / (m : ℝ)))
      have hrm : r ^ m = u := by
        rw [hm_odd.neg_pow ((-u) ^ (1 / (m : ℝ))),
          ← Real.rpow_natCast ((-u) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul (by linarith)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp [hm0]
      have h2 : realRatPow u 2 (m + m) = r := by
        rw [realRatPow_two_double, ← hrm]
        simpa using realRatPow_pow_of_not_four_dvd (a := r) (p := 1) hm_pos h4m (Or.inr hm_odd)
      rw [h2, ← two_mul m, pow_mul', hrm]
  · rw [realRatPow_of_nonneg le_rfl]
    have hexp : ((2 : ℕ) : ℝ) / (l : ℝ) ≠ 0 :=
      div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hl.ne')
    rw [Real.zero_rpow hexp, zero_pow hl.ne', zero_pow (by norm_num)]
  · rw [realRatPow_of_pos hupos, ← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    have hexp : (((2 : ℕ) : ℝ) / (l : ℝ)) * (l : ℝ) = (2 : ℝ) := by
      push_cast
      field_simp
    rw [hexp]
    norm_num

private theorem realRatPow_two_ne_zero {l : ℕ} (hl : 0 < l) {u : ℝ}
    (hu : u ≠ 0) (hdom : ¬ 4 ∣ l ∨ 0 < u) :
    realRatPow u 2 l ≠ 0 := by
  intro h0
  have hpow := realRatPow_two_pow_cancel hl hdom
  rw [h0, zero_pow hl.ne'] at hpow
  exact pow_ne_zero 2 hu hpow.symm

private theorem eq0_mul_three {l : ℕ} (hl : 0 < l) {f : ℝˣ → ℝ}
    (hne : ∀ x : ℝˣ, f x ≠ 0) (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x)
    (hrec : IsReciprocalEqReal l f) (x : ℝˣ) :
    f (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * f x := by
  have hp : 2 * (x : ℝ) + (x : ℝ) ≠ 0 := by
    have h3 : 2 * (x : ℝ) + (x : ℝ) = 3 * (x : ℝ) := by ring
    rw [h3]
    exact mul_ne_zero (by norm_num) x.ne_zero
  have hm : 2 * (x : ℝ) - (x : ℝ) ≠ 0 := by
    have h1 : 2 * (x : ℝ) - (x : ℝ) = (x : ℝ) := by ring
    rw [h1]
    exact x.ne_zero
  have hden : 4 * realRatPow (f x) 2 l - realRatPow (f x) 2 l ≠ 0 := by
    have h3 : 4 * realRatPow (f x) 2 l - realRatPow (f x) 2 l = 3 * realRatPow (f x) 2 l := by
      ring
    rw [h3]
    exact mul_ne_zero (by norm_num)
      (realRatPow_two_ne_zero hl (hne x) (hdom.imp_right (· x)))
  have hdiff := hrec x x hp hm hden
  rcases hdom with h4 | hpos
  · rw [diffOpReal_self_of_not_four_dvd hl h4 f x, sub_eq_zero] at hdiff
    exact hdiff
  · rw [diffOpReal_self_of_pos hl f (hpos x), sub_eq_zero] at hdiff
    exact hdiff

private theorem eq0_inv_three_pow_mul {l : ℕ} (hl : 0 < l) {f : ℝˣ → ℝ}
    (hne : ∀ x : ℝˣ, f x ≠ 0) (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x)
    (hrec : IsReciprocalEqReal l f) (n : ℕ) (y : ℝˣ) :
    f ((nzReal 3 (by norm_num))⁻¹ ^ n * y) = (3 : ℝ) ^ (l * n) * f y := by
  induction n with
  | zero => simp
  | succ n ih =>
    set u3 : ℝˣ := nzReal 3 (by norm_num)
    set z : ℝˣ := u3⁻¹ ^ (n + 1) * y
    have hz : u3 * z = u3⁻¹ ^ n * y := by
      simp only [z, pow_succ']
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have hmul := eq0_mul_three hl hne hdom hrec z
    rw [hz, ih] at hmul
    have h3l : (3 : ℝ) ^ l ≠ 0 := by positivity
    calc
      f z = (3 : ℝ) ^ l * ((1 / (3 : ℝ) ^ l) * f z) := by field_simp
      _ = (3 : ℝ) ^ l * ((3 : ℝ) ^ (l * n) * f y) := by rw [← hmul]
      _ = (3 : ℝ) ^ (l * (n + 1)) * f y := by
        rw [← mul_assoc, ← pow_add, mul_add, mul_one, add_comm l (l * n)]

private theorem realRatPow_three_pow_mul {l : ℕ} (hl : 0 < l) (u : ℝ) (n p : ℕ) :
    realRatPow ((3 : ℝ) ^ (l * n) * u) p l = (3 : ℝ) ^ (n * p) * realRatPow u p l := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (l * n) := by positivity
  rw [realRatPow_mul_of_pos hpos u p l]
  have hrpow : ((3 : ℝ) ^ (l * n)) ^ ((p : ℝ) / (l : ℝ)) = (3 : ℝ) ^ (n * p) := by
    have hbase : ((3 : ℝ) ^ (l * n)) = (3 : ℝ) ^ ((l * n : ℕ) : ℝ) :=
      (Real.rpow_natCast (3 : ℝ) (l * n)).symm
    rw [hbase, ← Real.rpow_mul (by norm_num)]
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    have hexp : ((l * n : ℕ) : ℝ) * ((p : ℝ) / (l : ℝ)) = ((n * p : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  rw [hrpow]

private theorem tendsto_finset_sum' {ι : Type*} (s : Finset ι)
    (g : ι → ℕ → ℝ) (L : ι → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (nhds (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_tend : Tendsto (g a) atTop (nhds (L a)) := hg a (Finset.mem_insert_self a s)
    have hs_tend : Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, L i)) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun n ↦ ∑ i ∈ insert a s, g i n) = fun n ↦ g a n + ∑ i ∈ s, g i n := by
      ext n
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ha_tend.add hs_tend

private theorem continuousAt_nzReal_affine (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ContinuousAt
      (fun t : ℝ ↦ if h : b + a * t = 0 then nzReal b hb else nzReal (b + a * t) h) 0 := by
  let U : Set ℝ := {t : ℝ | |t| < |b| / |a|}
  have hU_open : IsOpen U := isOpen_lt continuous_abs continuous_const
  have hU_nhds : U ∈ nhds (0 : ℝ) :=
    hU_open.mem_nhds (by simpa [U] using div_pos (abs_pos.mpr hb) (abs_pos.mpr ha))
  have hU_ne : ∀ t : U, b + a * t.1 ≠ 0 := by
    rintro ⟨t, ht⟩ heq
    have h1 : |b| = |a| * |t| := by
      have ht' : b = -(a * t) := by linarith
      rw [ht', abs_neg, abs_mul]
    have ht' : |t| < |b| / |a| := ht
    have hlt : |a| * |t| < |b| := (lt_div_iff₀' (abs_pos.mpr ha)).mp ht'
    linarith
  let gB : U → ℝˣ := fun t ↦ nzReal (b + a * t.1) (hU_ne t)
  have hgB_cont : Continuous gB := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have hval : Units.val ∘ gB = fun t : U ↦ b + a * t.1 := rfl
      rw [hval]
      exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · exact ((continuous_const.add (continuous_const.mul continuous_subtype_val)).inv₀ hU_ne).congr
        fun t ↦ by simp [gB]
  have hres : U.domRestrict
      (fun t : ℝ ↦ if h : b + a * t = 0 then nzReal b hb else nzReal (b + a * t) h) = gB := by
    ext t
    simp only [Set.domRestrict_apply, dite_eq_right (hU_ne t), gB]
  exact (continuousOn_iff_continuous_domRestrict.mpr (hres ▸ hgB_cont)).continuousAt hU_nhds

private theorem eq0_mul_two {l : ℕ} (hl : 0 < l) {f : ℝˣ → ℝ}
    (hcont : Continuous f) (hne : ∀ x : ℝˣ, f x ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x) (hrec : IsReciprocalEqReal l f) (x : ℝˣ) :
    f (nzReal 2 (by norm_num) * x) = (1 / (2 : ℝ) ^ l) * f x := by
  set u2 : ℝˣ := nzReal 2 (by norm_num)
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  let yseq : ℕ → ℝˣ := fun n ↦ u3⁻¹ ^ n
  have hy_val : Tendsto (fun n : ℕ ↦ ((yseq n : ℝˣ) : ℝ)) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ ((yseq n : ℝˣ) : ℝ)) = fun n : ℕ ↦ (1 / 3 : ℝ) ^ n := by
      ext n
      simp [yseq, u3]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2x_ne : 2 * (x : ℝ) ≠ 0 := mul_ne_zero (by norm_num) x.ne_zero
  have hp_tend : Tendsto (fun n : ℕ ↦ 2 * (x : ℝ) + ((yseq n : ℝˣ) : ℝ))
      atTop (nhds (2 * (x : ℝ))) := by
    simpa using tendsto_const_nhds.add hy_val
  have hm_tend : Tendsto (fun n : ℕ ↦ 2 * (x : ℝ) - ((yseq n : ℝˣ) : ℝ))
      atTop (nhds (2 * (x : ℝ))) := by
    simpa using tendsto_const_nhds.sub hy_val
  have hp_ev : ∀ᶠ n in atTop, 2 * (x : ℝ) + ((yseq n : ℝˣ) : ℝ) ≠ 0 :=
    hp_tend.eventually_ne h2x_ne
  have hm_ev : ∀ᶠ n in atTop, 2 * (x : ℝ) - ((yseq n : ℝˣ) : ℝ) ≠ 0 :=
    hm_tend.eventually_ne h2x_ne
  let gplus : ℝ → ℝˣ := fun t ↦
    if h : 2 * (x : ℝ) + 1 * t = 0 then nzReal (2 * (x : ℝ)) h2x_ne
    else nzReal (2 * (x : ℝ) + 1 * t) h
  let gminus : ℝ → ℝˣ := fun t ↦
    if h : 2 * (x : ℝ) + (-1) * t = 0 then nzReal (2 * (x : ℝ)) h2x_ne
    else nzReal (2 * (x : ℝ) + (-1) * t) h
  have hgplus0 : gplus 0 = u2 * x := by
    have h0 : 2 * (x : ℝ) + (1 : ℝ) * 0 ≠ 0 := by simp [h2x_ne]
    simp only [gplus, dite_eq_right h0]
    ext
    simp [u2]
  have hgminus0 : gminus 0 = u2 * x := by
    have h0 : 2 * (x : ℝ) + (-1 : ℝ) * 0 ≠ 0 := by simp [h2x_ne]
    simp only [gminus, dite_eq_right h0]
    ext
    simp [u2]
  have hgplus_cont : ContinuousAt gplus 0 :=
    continuousAt_nzReal_affine 1 (2 * (x : ℝ)) one_ne_zero h2x_ne
  have hgminus_cont : ContinuousAt gminus 0 :=
    continuousAt_nzReal_affine (-1) (2 * (x : ℝ)) (by norm_num) h2x_ne
  have hlhs_tend : Tendsto (fun n : ℕ ↦ f (gplus (yseq n : ℝ)) + f (gminus (yseq n : ℝ)))
      atTop (nhds (2 * f (u2 * x))) := by
    have h1 : Tendsto (fun n : ℕ ↦ f (gplus (yseq n : ℝ))) atTop (nhds (f (u2 * x))) := by
      rw [← hgplus0]
      exact (hcont.continuousAt.comp hgplus_cont).tendsto.comp hy_val
    have h2 : Tendsto (fun n : ℕ ↦ f (gminus (yseq n : ℝ))) atTop (nhds (f (u2 * x))) := by
      rw [← hgminus0]
      exact (hcont.continuousAt.comp hgminus_cont).tendsto.comp hy_val
    simpa [two_mul] using h1.add h2
  set α : ℝ := realRatPow (f 1) 2 l
  have hα_ne : α ≠ 0 := realRatPow_two_ne_zero hl (hne 1) (hdom.imp_right (· 1))
  let denSeq : ℕ → ℝ := fun n ↦ 4 * α - realRatPow (f x) 2 l * (1 / 9 : ℝ) ^ n
  have hden_tend : Tendsto denSeq atTop (nhds (4 * α)) := by
    have h9 : Tendsto (fun n : ℕ ↦ (1 / 9 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [denSeq] using tendsto_const_nhds.sub (tendsto_const_nhds.mul h9)
  have hden_ev : ∀ᶠ n in atTop, denSeq n ≠ 0 :=
    hden_tend.eventually_ne (mul_ne_zero (by norm_num) hα_ne)
  let S : Finset ℕ := (Finset.range (l + 1)).filter Even
  let term : ℕ → ℕ → ℝ := fun k n ↦
    (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * realRatPow (f x) k l *
      realRatPow (f 1) (l - k) l * ((1 / 3 : ℝ) ^ k) ^ n
  let numSeq : ℕ → ℝ := fun n ↦ 2 * f x * f 1 * ∑ k ∈ S, term k n
  have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ l), Even.zero⟩
  have hterm0 : ∀ n : ℕ, term 0 n = (2 : ℝ) ^ l * f 1 := by
    intro n
    simp only [term, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow,
      mul_one]
    rw [realRatPow_zero_left (f x) hl, realRatPow_self hl]
    ring
  have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ k ∈ S, term k n) atTop (nhds ((2 : ℝ) ^ l * f 1)) := by
    have hsplit : (fun n : ℕ ↦ ∑ k ∈ S, term k n) =
        fun n : ℕ ↦ (2 : ℝ) ^ l * f 1 + ∑ k ∈ S.erase 0, term k n := by
      ext n
      rw [← Finset.add_sum_erase S (fun k ↦ term k n) h0mem, hterm0 n]
    rw [hsplit]
    have herase : Tendsto (fun n : ℕ ↦ ∑ k ∈ S.erase 0, term k n) atTop (nhds 0) := by
      have hzero : (0 : ℝ) = ∑ _k ∈ S.erase 0, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_finset_sum' (S.erase 0) term (fun _ ↦ 0) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hlt1 : (1 / 3 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk0
      have hpow : Tendsto (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ k) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
      simpa [term] using tendsto_const_nhds.mul hpow
    simpa using tendsto_const_nhds.add herase
  have hnum_tend : Tendsto numSeq atTop (nhds (2 ^ (l + 1) * f x * (f 1) ^ 2)) := by
    have hlim : 2 * f x * f 1 * ((2 : ℝ) ^ l * f 1) = 2 ^ (l + 1) * f x * (f 1) ^ 2 := by
      rw [pow_succ']
      ring
    rw [← hlim]
    exact tendsto_const_nhds.mul hsum_tend
  have hrhs_tend : Tendsto (fun n : ℕ ↦ numSeq n / (denSeq n) ^ l) atTop
      (nhds (2 * f x / (2 : ℝ) ^ l)) := by
    have hdenl : Tendsto (fun n : ℕ ↦ (denSeq n) ^ l) atTop (nhds ((4 * α) ^ l)) :=
      hden_tend.pow l
    have h4αl : (4 * α) ^ l ≠ 0 := pow_ne_zero l (mul_ne_zero (by norm_num) hα_ne)
    have hdiv := hnum_tend.div hdenl h4αl
    have hlim_eq : (2 ^ (l + 1) * f x * (f 1) ^ 2) / (4 * α) ^ l = 2 * f x / (2 : ℝ) ^ l := by
      have hαl : α ^ l = (f 1) ^ 2 := realRatPow_two_pow_cancel hl (hdom.imp_right (· 1))
      have h4pow : (4 * α) ^ l = (2 : ℝ) ^ l * (2 : ℝ) ^ l * (f 1) ^ 2 := by
        rw [mul_pow, hαl]
        have h4 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4, mul_pow]
      rw [h4pow, pow_succ]
      have hf1_ne : f 1 ≠ 0 := hne 1
      have h2l_ne : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp
    rwa [hlim_eq] at hdiv
  have hev_eq : ∀ᶠ n in atTop,
      f (gplus (yseq n : ℝ)) + f (gminus (yseq n : ℝ)) = numSeq n / (denSeq n) ^ l := by
    filter_upwards [hp_ev, hm_ev, hden_ev] with n hpn hmn hdn
    have hfy : f (yseq n) = (3 : ℝ) ^ (l * n) * f 1 := by
      simpa [yseq, u3] using eq0_inv_three_pow_mul hl hne hdom hrec n 1
    have hden_full : 4 * realRatPow (f (yseq n)) 2 l - realRatPow (f x) 2 l =
        (3 : ℝ) ^ (2 * n) * denSeq n := by
      rw [hfy, realRatPow_three_pow_mul hl (f 1) n 2]
      simp only [denSeq, α]
      have h9 : (3 : ℝ) ^ (2 * n) * (1 / 9 : ℝ) ^ n = 1 := by
        have h32 : (3 : ℝ) ^ (2 * n) = (9 : ℝ) ^ n := by
          rw [pow_mul]
          norm_num
        rw [h32, ← mul_pow]
        norm_num
      rw [mul_comm n 2]
      calc
        4 * ((3 : ℝ) ^ (2 * n) * realRatPow (f 1) 2 l) - realRatPow (f x) 2 l
            = (3 : ℝ) ^ (2 * n) * (4 * realRatPow (f 1) 2 l) -
                realRatPow (f x) 2 l * 1 := by ring
        _ = (3 : ℝ) ^ (2 * n) * (4 * realRatPow (f 1) 2 l) -
              realRatPow (f x) 2 l * ((3 : ℝ) ^ (2 * n) * (1 / 9 : ℝ) ^ n) := by rw [h9]
        _ = (3 : ℝ) ^ (2 * n) * (4 * realRatPow (f 1) 2 l -
              realRatPow (f x) 2 l * (1 / 9 : ℝ) ^ n) := by ring
    have hden_ne : 4 * realRatPow (f (yseq n)) 2 l - realRatPow (f x) 2 l ≠ 0 := by
      rw [hden_full]
      exact mul_ne_zero (by positivity) hdn
    have hrec_n := (isReciprocalEqReal_iff l f).mp hrec x (yseq n) hpn hmn hden_ne
    have hg_eq : f (gplus (yseq n : ℝ)) + f (gminus (yseq n : ℝ)) =
        f (nzReal (2 * (x : ℝ) + ((yseq n : ℝˣ) : ℝ)) hpn) +
          f (nzReal (2 * (x : ℝ) - ((yseq n : ℝˣ) : ℝ)) hmn) := by
      have hp' : 2 * (x : ℝ) + 1 * ((yseq n : ℝˣ) : ℝ) ≠ 0 := by simpa using hpn
      have hm' : 2 * (x : ℝ) + (-1) * ((yseq n : ℝˣ) : ℝ) ≠ 0 := by
        simpa [sub_eq_add_neg] using hmn
      simp only [gplus, gminus, dite_eq_right hp', dite_eq_right hm']
      congr 1 <;> [congr 1; congr 1] <;> ext <;> simp [sub_eq_add_neg]
    rw [hg_eq, hrec_n]
    have hnum_full : 2 * f x * f (yseq n) *
        (∑ k ∈ S, (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow (f x) k l * realRatPow (f (yseq n)) (l - k) l) =
        (3 : ℝ) ^ (2 * n * l) * numSeq n := by
      rw [hfy]
      simp only [numSeq]
      have hsum_eq : (∑ k ∈ S, (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow (f x) k l * realRatPow ((3 : ℝ) ^ (l * n) * f 1) (l - k) l) =
          (3 : ℝ) ^ (n * l) * ∑ k ∈ S, term k n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ l :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        rw [realRatPow_three_pow_mul hl (f 1) n (l - k)]
        have h3eq : (3 : ℝ) ^ (n * (l - k)) = (3 : ℝ) ^ (n * l) * ((1 / 3 : ℝ) ^ k) ^ n := by
          have hadd : n * (l - k) + n * k = n * l := by
            rw [← mul_add, Nat.sub_add_cancel hk_le]
          have h3ne : (3 : ℝ) ^ (n * k) ≠ 0 := by positivity
          calc
            (3 : ℝ) ^ (n * (l - k))
                = (3 : ℝ) ^ (n * (l - k)) * (3 : ℝ) ^ (n * k) * ((3 : ℝ) ^ (n * k))⁻¹ := by
                  field_simp
            _ = (3 : ℝ) ^ (n * l) * ((3 : ℝ) ^ (n * k))⁻¹ := by rw [← pow_add, hadd]
            _ = (3 : ℝ) ^ (n * l) * ((1 / 3 : ℝ) ^ k) ^ n := by
              rw [one_div, ← inv_pow, ← pow_mul, mul_comm k n]
        rw [h3eq]
        simp only [term]
        ring
      rw [hsum_eq]
      have hexp : l * n + n * l = 2 * n * l := by ring
      calc
        2 * f x * ((3 : ℝ) ^ (l * n) * f 1) * ((3 : ℝ) ^ (n * l) * ∑ k ∈ S, term k n)
            = ((3 : ℝ) ^ (l * n) * (3 : ℝ) ^ (n * l)) *
                (2 * f x * f 1 * ∑ k ∈ S, term k n) := by ring
        _ = (3 : ℝ) ^ (2 * n * l) * (2 * f x * f 1 * ∑ k ∈ S, term k n) := by
          rw [← pow_add, hexp]
    have hden_pow : (4 * realRatPow (f (yseq n)) 2 l - realRatPow (f x) 2 l) ^ l =
        (3 : ℝ) ^ (2 * n * l) * (denSeq n) ^ l := by
      rw [hden_full, mul_pow, ← pow_mul]
    rw [hnum_full, hden_pow, mul_div_mul_left _ _ (by positivity)]
  have hlim := tendsto_nhds_unique (hlhs_tend.congr' hev_eq) hrhs_tend
  have h2l_ne : (2 : ℝ) ^ l ≠ 0 := by positivity
  calc
    f (u2 * x) = (2 * f (u2 * x)) / 2 := by ring
    _ = (2 * f x / (2 : ℝ) ^ l) / 2 := by rw [hlim]
    _ = (1 / (2 : ℝ) ^ l) * f x := by field_simp

private theorem pow2_ne_pow3 (a b : ℕ) (hb : 0 < b) : 2 ^ a ≠ 3 ^ b := by
  intro h
  have hodd : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h3 : 3 ≤ 3 ^ b := le_self_pow₀ (by norm_num) hb.ne'
    omega
  · have heven : Even (2 ^ a) := (by decide : Even 2).pow_of_ne_zero ha.ne'
    rw [h] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem pow2_ne_pow3_left (a b : ℕ) (ha : 0 < a) : 2 ^ a ≠ 3 ^ b := by
  intro h
  have hodd : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
  have heven : Even (2 ^ a) := (by decide : Even 2).pow_of_ne_zero ha.ne'
  rw [h] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem two_zpow_mul_three_zpow_eq_one {a b : ℤ}
    (h : (2 : ℝ) ^ a * (3 : ℝ) ^ b = 1) : a = 0 ∧ b = 0 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have hnat : 2 ^ m * 3 ^ n = 1 := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, one_mul] at hnat
      have hn : n = 0 := by
        by_contra hn0
        have h3 : 3 ≤ 3 ^ n := le_self_pow₀ (by norm_num) hn0
        omega
      simp [hn]
    · have h2 : 2 ≤ 2 ^ m := le_self_pow₀ (by norm_num) hm.ne'
      have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
      nlinarith
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hb).le
    have hn_pos : 0 < n := by omega
    have hb' : b = -(n : ℤ) := by omega
    rw [hb', zpow_neg] at h
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    have h' : (2 : ℝ) ^ m * ((3 : ℝ) ^ n)⁻¹ = 1 := by exact_mod_cast h
    have hreal : (2 : ℝ) ^ m = (3 : ℝ) ^ n := by
      calc
        (2 : ℝ) ^ m = ((2 : ℝ) ^ m * ((3 : ℝ) ^ n)⁻¹) * (3 : ℝ) ^ n := by field_simp
        _ = 1 * (3 : ℝ) ^ n := by rw [h']
        _ = (3 : ℝ) ^ n := one_mul _
    exact False.elim (pow2_ne_pow3 m n hn_pos (by exact_mod_cast hreal))
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr ha).le
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have hm_pos : 0 < m := by omega
    have ha' : a = -(m : ℤ) := by omega
    rw [ha', zpow_neg] at h
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h' : ((2 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ n = 1 := by exact_mod_cast h
    have hreal : (3 : ℝ) ^ n = (2 : ℝ) ^ m := by
      calc
        (3 : ℝ) ^ n = (((2 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ n) * (2 : ℝ) ^ m := by field_simp
        _ = 1 * (2 : ℝ) ^ m := by rw [h']
        _ = (2 : ℝ) ^ m := one_mul _
    have hnat : 3 ^ n = 2 ^ m := by exact_mod_cast hreal
    exact False.elim (pow2_ne_pow3_left m n hm_pos hnat.symm)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr ha).le
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hb).le
    have ha' : a = -(m : ℤ) := by omega
    have hb' : b = -(n : ℤ) := by omega
    rw [ha', hb', zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at h
    have h' : ((2 : ℝ) ^ m)⁻¹ * ((3 : ℝ) ^ n)⁻¹ = 1 := by exact_mod_cast h
    have hreal : (2 : ℝ) ^ m * (3 : ℝ) ^ n = 1 := by
      rw [← inv_eq_one, mul_inv]
      exact h'
    have hnat : 2 ^ m * 3 ^ n = 1 := by exact_mod_cast hreal
    have h2 : 2 ≤ 2 ^ m := le_self_pow₀ (by norm_num) (by omega)
    have h3 : 3 ≤ 3 ^ n := le_self_pow₀ (by norm_num) (by omega)
    nlinarith

private theorem log2_log3_lin_indep {a b : ℤ}
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) : a = 0 ∧ b = 0 := by
  have hexp : Real.exp ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3) = 1 := by
    rw [h, Real.exp_zero]
  rw [Real.exp_add] at hexp
  have h2 : Real.exp ((a : ℝ) * Real.log 2) = (2 : ℝ) ^ a := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast]
  have h3 : Real.exp ((b : ℝ) * Real.log 3) = (3 : ℝ) ^ b := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast]
  rw [h2, h3] at hexp
  exact two_zpow_mul_three_zpow_eq_one hexp

private theorem exists_small_pos_log_comb {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 ∧
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 < ε := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.log 3 / ε)
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos hlog3 hε) hN_gt
  have hN_lt : Real.log 3 / (N : ℝ) < ε := (div_lt_comm₀ hN_pos_real hε).mpr hN_gt
  let α : ℝ := Real.log 2 / Real.log 3
  let idx : ℕ → ℕ := fun i ↦ Nat.floor ((N : ℝ) * Int.fract ((i : ℝ) * α))
  have hmaps : ∀ i ∈ Finset.range (N + 1), idx i ∈ Finset.range N := by
    intro i _
    rw [Finset.mem_range, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))]
    calc
      (N : ℝ) * Int.fract ((i : ℝ) * α) < (N : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos_real
      _ = N := mul_one _
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by simp
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  set k : ℕ := idx i
  have hik_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hik_hi : (N : ℝ) * Int.fract ((i : ℝ) * α) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjk_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) := by
    rw [heq]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hjk_hi : (N : ℝ) * Int.fract ((j : ℝ) * α) < (k : ℝ) + 1 := by
    rw [heq]
    exact Nat.lt_floor_add_one _
  have hN_diff : |(N : ℝ) * (Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α))| < 1 := by
    rw [mul_sub, abs_sub_lt_iff]
    constructor <;> linarith
  have hdiff_abs : |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| < 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hN_pos_real] at hN_diff
    exact (lt_div_iff₀' hN_pos_real).mpr hN_diff
  let a0 : ℤ := (i : ℤ) - (j : ℤ)
  let b0 : ℤ := -(⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋)
  have hδ_eq : (a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3 =
      (Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)) * Real.log 3 := by
    have hfr : ∀ x : ℝ, Int.fract x = x - ⌊x⌋ := fun _ ↦ rfl
    rw [hfr, hfr]
    simp only [a0, b0, α]
    push_cast
    have hlog3_ne : Real.log 3 ≠ 0 := hlog3.ne'
    field_simp
    ring
  have ha0 : a0 ≠ 0 := by omega
  have hδ_ne : (a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3 ≠ 0 := fun h ↦
    ha0 (log2_log3_lin_indep h).1
  have hδ_abs : |(a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3| < ε := by
    rw [hδ_eq, abs_mul, abs_of_pos hlog3]
    calc
      |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * Real.log 3
          < (1 / (N : ℝ)) * Real.log 3 := mul_lt_mul_of_pos_right hdiff_abs hlog3
      _ = Real.log 3 / (N : ℝ) := by ring
      _ < ε := hN_lt
  rcases lt_trichotomy ((a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3) 0 with hneg | hzero | hpos
  · refine ⟨-a0, -b0, ?_, ?_⟩
    · push_cast
      linarith
    · have heq_neg : ((-a0 : ℤ) : ℝ) * Real.log 2 + ((-b0 : ℤ) : ℝ) * Real.log 3 =
          -((a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3) := by
        push_cast
        ring
      rw [heq_neg, ← abs_of_neg hneg]
      exact hδ_abs
  · exact False.elim (hδ_ne hzero)
  · refine ⟨a0, b0, hpos, ?_⟩
    rwa [← abs_of_pos hpos]

private theorem periodic_zsmul {φ : ℝ → ℝ} {p : ℝ} (hp : ∀ s : ℝ, φ (s + p) = φ s) :
    ∀ (m : ℤ) (s : ℝ), φ (s + (m : ℝ) * p) = φ s := by
  have hnat : ∀ (n : ℕ) (s : ℝ), φ (s + (n : ℝ) * p) = φ s := by
    intro n
    induction n with
    | zero =>
      intro s
      simp
    | succ n ih =>
      intro s
      have heq : s + ((n + 1 : ℕ) : ℝ) * p = (s + (n : ℝ) * p) + p := by
        push_cast
        ring
      rw [heq, hp, ih]
  intro m s
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hnat n s
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hm' : m = -(n : ℤ) := by omega
    rw [hm']
    push_cast
    have heq : s = (s + -((n : ℝ) * p)) + (n : ℝ) * p := by ring
    conv_rhs => rw [heq, hnat n]
    ring_nf

private theorem eq_const_of_periodic_log2_log3 {φ : ℝ → ℝ} (hcont : Continuous φ)
    (h2 : ∀ t : ℝ, φ (t + Real.log 2) = φ t)
    (h3 : ∀ t : ℝ, φ (t + Real.log 3) = φ t) (t : ℝ) :
    φ t = φ 0 := by
  by_contra hne
  set ε : ℝ := |φ t - φ 0|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  obtain ⟨a, b, hδ_pos, hδ_lt⟩ := exists_small_pos_log_comb hη
  set δ : ℝ := (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3
  have hδ_per : ∀ s : ℝ, φ (s + δ) = φ s := by
    intro s
    have heq : s + δ = (s + (a : ℝ) * Real.log 2) + (b : ℝ) * Real.log 3 := by
      simp only [δ]
      ring
    rw [heq, periodic_zsmul h3 b, periodic_zsmul h2 a]
  set m : ℤ := ⌊t / δ⌋
  have hm_lo : (m : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ))
  have hm_hi : t < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (t / δ))
  have hdist : dist (t - (m : ℝ) * δ) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  have hlt := hball hdist
  rw [Real.dist_eq] at hlt
  have hper_t : φ t = φ (t - (m : ℝ) * δ) := by
    have heq : t = (t - (m : ℝ) * δ) + (m : ℝ) * δ := by ring
    conv_lhs => rw [heq, periodic_zsmul hδ_per m]
  rw [← hper_t] at hlt
  exact lt_irrefl ε hlt

private theorem realRatPow_even_double {u : ℝ} (j m : ℕ) :
    realRatPow u (2 * j) (m + m) = realRatPow u j m := by
  have hg : Nat.gcd (2 * j) (2 * m) = 2 * Nat.gcd j m := Nat.gcd_mul_left 2 j m
  have hp : (2 * j) / Nat.gcd (2 * j) (m + m) = j / Nat.gcd j m := by
    rw [← two_mul m, hg, Nat.mul_div_mul_left j (Nat.gcd j m) (by norm_num)]
  have hq : (m + m) / Nat.gcd (2 * j) (m + m) = m / Nat.gcd j m := by
    rw [← two_mul m, hg, Nat.mul_div_mul_left m (Nat.gcd j m) (by norm_num)]
  have hexp : ((2 * j : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = (j : ℝ) / (m : ℝ) := by
    push_cast
    rw [← two_mul (m : ℝ), mul_div_mul_left (j : ℝ) (m : ℝ) (by norm_num)]
  simp only [realRatPow_def, hp, hq, hexp]

private theorem signedOddRoot (c : ℝ) (hc : c ≠ 0) {n : ℕ} (hodd : Odd n) :
    ∃ r : ℝ, r ≠ 0 ∧ r ^ n = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hodd.pos.ne'
  by_cases h : 0 ≤ c
  · refine ⟨c ^ (1 / (n : ℝ)),
      (Real.rpow_pos_of_pos (lt_of_le_of_ne h hc.symm) _).ne', ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    simp [hn0]
  · refine ⟨-((-c) ^ (1 / (n : ℝ))),
      neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge h)) _).ne', ?_⟩
    rw [hodd.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    simp [hn0]

/-- Repaired characterization of continuous, nowhere-zero real solutions `f : ℝˣ → ℝ` of
`IsReciprocalEqReal l f` (`l ≥ 1`) satisfying `¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x`: every such
solution has the form `f(x) = c / x^l` for a nonzero constant `c`. -/
theorem general_solution_eq0 {l : ℕ} (hl : 0 < l) (f : ℝˣ → ℝ)
    (hcont : Continuous f) (hne : ∀ x : ℝˣ, f x ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x) (hrec : IsReciprocalEqReal l f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝˣ, f x = c / (x : ℝ) ^ l := by
  set u2 : ℝˣ := nzReal 2 (by norm_num)
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  let gpos : ℝ → ℝˣ := fun t ↦ nzReal (Real.exp t) (Real.exp_pos t).ne'
  let gneg : ℝ → ℝˣ := fun t ↦ -gpos t
  have hgpos_cont : Continuous gpos := by
    rw [Units.continuous_iff]
    refine ⟨Real.continuous_exp, ?_⟩
    exact (Real.continuous_exp.comp continuous_neg).congr fun t ↦ by simp [gpos, Real.exp_neg]
  have hgneg_cont : Continuous gneg := by
    rw [Units.continuous_iff]
    refine ⟨Real.continuous_exp.neg, ?_⟩
    exact (Real.continuous_exp.comp continuous_neg).neg.congr fun t ↦ by
      simp [gneg, gpos, Real.exp_neg]
  let φpos : ℝ → ℝ := fun t ↦ Real.exp ((l : ℝ) * t) * f (gpos t)
  let φneg : ℝ → ℝ := fun t ↦ Real.exp ((l : ℝ) * t) * f (gneg t)
  have hφpos_cont : Continuous φpos :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcont.comp hgpos_cont)
  have hφneg_cont : Continuous φneg :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcont.comp hgneg_cont)
  have hper_aux : ∀ (g : ℝ → ℝˣ) (u : ℝˣ) (p : ℝ),
      (∀ t : ℝ, g (t + p) = u * g t) →
      (Real.exp ((l : ℝ) * p) = (u : ℝ) ^ l) →
      (∀ z : ℝˣ, f (u * z) = (1 / (u : ℝ) ^ l) * f z) →
      ∀ t : ℝ, Real.exp ((l : ℝ) * (t + p)) * f (g (t + p)) =
        Real.exp ((l : ℝ) * t) * f (g t) := by
    intro g u p hg hexp hf t
    have hexp' : Real.exp ((l : ℝ) * (t + p)) = (u : ℝ) ^ l * Real.exp ((l : ℝ) * t) := by
      rw [mul_add, Real.exp_add, hexp, mul_comm]
    rw [hg t, hexp', hf (g t)]
    have hul : (u : ℝ) ^ l ≠ 0 := pow_ne_zero l u.ne_zero
    field_simp
  have hφpos_2 : ∀ t : ℝ, φpos (t + Real.log 2) = φpos t :=
    hper_aux gpos u2 (Real.log 2)
      (fun t ↦ by
        ext
        simp [gpos, u2, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring)
      (by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]; simp [u2])
      (eq0_mul_two hl hcont hne hdom hrec)
  have hφpos_3 : ∀ t : ℝ, φpos (t + Real.log 3) = φpos t :=
    hper_aux gpos u3 (Real.log 3)
      (fun t ↦ by
        ext
        simp [gpos, u3, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        ring)
      (by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]; simp [u3])
      (eq0_mul_three hl hne hdom hrec)
  have hφneg_2 : ∀ t : ℝ, φneg (t + Real.log 2) = φneg t :=
    hper_aux gneg u2 (Real.log 2)
      (fun t ↦ by
        ext
        simp [gneg, gpos, u2, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring)
      (by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]; simp [u2])
      (eq0_mul_two hl hcont hne hdom hrec)
  have hφneg_3 : ∀ t : ℝ, φneg (t + Real.log 3) = φneg t :=
    hper_aux gneg u3 (Real.log 3)
      (fun t ↦ by
        ext
        simp [gneg, gpos, u3, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        ring)
      (by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]; simp [u3])
      (eq0_mul_three hl hne hdom hrec)
  have hgpos0 : gpos 0 = 1 := by
    ext
    simp [gpos]
  have hgneg0 : gneg 0 = -1 := by
    ext
    simp [gneg, gpos]
  set c1 : ℝ := f 1
  set c2 : ℝ := f (-1)
  have hf_pos : ∀ z : ℝˣ, 0 < (z : ℝ) → f z = c1 / (z : ℝ) ^ l := by
    intro z hz
    have hconst := eq_const_of_periodic_log2_log3 hφpos_cont hφpos_2 hφpos_3 (Real.log (z : ℝ))
    have hgz : gpos (Real.log (z : ℝ)) = z := by
      ext
      simp [gpos, Real.exp_log hz]
    have hexpz : Real.exp ((l : ℝ) * Real.log (z : ℝ)) = (z : ℝ) ^ l := by
      rw [mul_comm, ← Real.rpow_def_of_pos hz, Real.rpow_natCast]
    simp only [φpos, hgz, hexpz, mul_zero, Real.exp_zero, one_mul, hgpos0] at hconst
    have hzl : (z : ℝ) ^ l ≠ 0 := pow_ne_zero l hz.ne'
    exact (eq_div_iff hzl).mpr (by rw [mul_comm]; exact hconst)
  have hf_neg : ∀ z : ℝˣ, (z : ℝ) < 0 → f z = c2 / (-(z : ℝ)) ^ l := by
    intro z hz
    have hnegz : 0 < -(z : ℝ) := neg_pos.mpr hz
    have hconst := eq_const_of_periodic_log2_log3 hφneg_cont hφneg_2 hφneg_3
      (Real.log (-(z : ℝ)))
    have hgz : gneg (Real.log (-(z : ℝ))) = z := by
      ext
      simp only [gneg, gpos, Units.val_neg, coe_nzReal, Real.exp_log hnegz, neg_neg]
    have hexpz : Real.exp ((l : ℝ) * Real.log (-(z : ℝ))) = (-(z : ℝ)) ^ l := by
      rw [mul_comm, ← Real.rpow_def_of_pos hnegz, Real.rpow_natCast]
    simp only [φneg, hgz, hexpz, mul_zero, Real.exp_zero, one_mul, hgneg0] at hconst
    have hzl : (-(z : ℝ)) ^ l ≠ 0 := pow_ne_zero l hnegz.ne'
    exact (eq_div_iff hzl).mpr (by rw [mul_comm]; exact hconst)
  have hc1_ne : c1 ≠ 0 := hne 1
  have hc2_ne : c2 ≠ 0 := hne (-1)
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ 1 / 2 := fun n ↦ by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hy_ne : ∀ n : ℕ, -2 + δ n ≠ 0 := fun n ↦ by linarith [hδ_le n]
  let yseq : ℕ → ℝˣ := fun n ↦ nzReal (-2 + δ n) (hy_ne n)
  have hy_neg : ∀ n : ℕ, ((yseq n : ℝˣ) : ℝ) < 0 := fun n ↦ by
    simp only [yseq, coe_nzReal]
    linarith [hδ_le n]
  have hδ_tend : Tendsto δ atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have eq0_neg_two_eq : ∀ (u v : ℝ) (S : Finset ℕ) (A : ℕ → ℝ) (B : ℕ → ℕ),
      (∀ n : ℕ, 4 * realRatPow (f (yseq n)) 2 l - realRatPow (f 1) 2 l =
        4 * (v / (2 - δ n) ^ 2) - u) →
      (∀ n : ℕ, (∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (f 1) k l * realRatPow (f (yseq n)) (l - k) l) =
        ∑ k ∈ S, A k / (2 - δ n) ^ B k) →
      v = u := by
    intro u v S A B hden_spec hsum_spec
    by_contra huv_ne
    have hp_ne : ∀ n : ℕ, 2 * ((1 : ℝˣ) : ℝ) + ((yseq n : ℝˣ) : ℝ) ≠ 0 := fun n ↦ by
      simp only [Units.val_one, yseq, coe_nzReal]
      linarith [hδ_pos n]
    have hm_ne : ∀ n : ℕ, 2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ) ≠ 0 := fun n ↦ by
      simp only [Units.val_one, yseq, coe_nzReal]
      linarith [hδ_le n]
    have h2m : Tendsto (fun n : ℕ ↦ 2 - δ n) atTop (nhds 2) := by
      simpa using tendsto_const_nhds.sub hδ_tend
    let denSeq : ℕ → ℝ := fun n ↦ 4 * (v / (2 - δ n) ^ 2) - u
    have hden_tend : Tendsto denSeq atTop (nhds (v - u)) := by
      have hq : Tendsto (fun n : ℕ ↦ v / (2 - δ n) ^ 2) atTop (nhds (v / 4)) := by
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [← h4]
        exact tendsto_const_nhds.div (h2m.pow 2) (by norm_num)
      have hlim : 4 * (v / 4) - u = v - u := by ring
      rw [← hlim]
      exact (tendsto_const_nhds.mul hq).sub tendsto_const_nhds
    have hden_ev : ∀ᶠ n in atTop, denSeq n ≠ 0 :=
      hden_tend.eventually_ne (sub_ne_zero.mpr huv_ne)
    let rhsSeq : ℕ → ℝ := fun n ↦
      (2 * f 1 * f (yseq n) * ∑ k ∈ S, A k / (2 - δ n) ^ B k) / (denSeq n) ^ l
    have hfy_tend : Tendsto (fun n : ℕ ↦ f (yseq n)) atTop (nhds (c2 / 2 ^ l)) := by
      have heq : (fun n : ℕ ↦ f (yseq n)) = fun n : ℕ ↦ c2 / (2 - δ n) ^ l := by
        ext n
        rw [hf_neg (yseq n) (hy_neg n)]
        simp only [yseq, coe_nzReal]
        have hneg : -(-2 + δ n) = 2 - δ n := by ring
        rw [hneg]
      rw [heq]
      exact tendsto_const_nhds.div (h2m.pow l) (by positivity)
    have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ k ∈ S, A k / (2 - δ n) ^ B k) atTop
        (nhds (∑ k ∈ S, A k / 2 ^ B k)) :=
      tendsto_finset_sum' S (fun k n ↦ A k / (2 - δ n) ^ B k) (fun k ↦ A k / 2 ^ B k)
        fun k _ ↦ tendsto_const_nhds.div (h2m.pow (B k)) (by positivity)
    have hrhs_tend : Tendsto rhsSeq atTop (nhds
        ((2 * f 1 * (c2 / 2 ^ l) * ∑ k ∈ S, A k / 2 ^ B k) / (v - u) ^ l)) :=
      ((tendsto_const_nhds.mul hfy_tend).mul hsum_tend).div (hden_tend.pow l)
        (pow_ne_zero l (sub_ne_zero.mpr huv_ne))
    have hm_tend : Tendsto (fun n : ℕ ↦ f (nzReal (2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ))
        (hm_ne n))) atTop (nhds (c1 / 4 ^ l)) := by
      have heq : (fun n : ℕ ↦ f (nzReal (2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ)) (hm_ne n))) =
          fun n : ℕ ↦ c1 / (4 - δ n) ^ l := by
        ext n
        have hpos_m : 0 < ((nzReal (2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ)) (hm_ne n) : ℝˣ) :
            ℝ) := by
          simp only [coe_nzReal, Units.val_one, yseq]
          linarith [hδ_le n]
        rw [hf_pos _ hpos_m]
        simp only [coe_nzReal, Units.val_one, yseq]
        have h4 : 2 * (1 : ℝ) - (-2 + δ n) = 4 - δ n := by ring
        rw [h4]
      rw [heq]
      have h4m : Tendsto (fun n : ℕ ↦ 4 - δ n) atTop (nhds 4) := by
        simpa using tendsto_const_nhds.sub hδ_tend
      exact tendsto_const_nhds.div (h4m.pow l) (by positivity)
    have hp_ev : ∀ᶠ n in atTop,
        f (nzReal (2 * ((1 : ℝˣ) : ℝ) + ((yseq n : ℝˣ) : ℝ)) (hp_ne n)) =
          rhsSeq n - f (nzReal (2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ)) (hm_ne n)) := by
      filter_upwards [hden_ev] with n hdn
      have hrec_n := (isReciprocalEqReal_iff l f).mp hrec 1 (yseq n) (hp_ne n) (hm_ne n)
        ((hden_spec n) ▸ hdn)
      rw [hden_spec n, hsum_spec n] at hrec_n
      change f (nzReal (2 * ((1 : ℝˣ) : ℝ) + ((yseq n : ℝˣ) : ℝ)) (hp_ne n)) +
          f (nzReal (2 * ((1 : ℝˣ) : ℝ) - ((yseq n : ℝˣ) : ℝ)) (hm_ne n)) = rhsSeq n at hrec_n
      linarith
    have hp_tend := (hrhs_tend.sub hm_tend).congr' (hp_ev.mono fun _ h ↦ h.symm)
    have hmul_tend := (hδ_tend.pow l).mul hp_tend
    rw [zero_pow hl.ne', zero_mul] at hmul_tend
    have hmul_const : (fun n : ℕ ↦
        (δ n) ^ l * f (nzReal (2 * ((1 : ℝˣ) : ℝ) + ((yseq n : ℝˣ) : ℝ)) (hp_ne n))) =
        fun _ ↦ c1 := by
      ext n
      have hpos_p : 0 < ((nzReal (2 * ((1 : ℝˣ) : ℝ) + ((yseq n : ℝˣ) : ℝ)) (hp_ne n) : ℝˣ) :
          ℝ) := by
        simp only [coe_nzReal, Units.val_one, yseq]
        linarith [hδ_pos n]
      rw [hf_pos _ hpos_p]
      simp only [coe_nzReal, Units.val_one, yseq]
      have h2p : 2 * (1 : ℝ) + (-2 + δ n) = δ n := by ring
      rw [h2p]
      have hδl : (δ n) ^ l ≠ 0 := pow_ne_zero l (hδ_pos n).ne'
      field_simp
    rw [hmul_const] at hmul_tend
    exact hc1_ne (tendsto_const_nhds_iff.mp hmul_tend)
  have hroots_impl :
      ∀ (a1 a2 : ℝ), a1 ≠ 0 → a2 ≠ 0 → a1 ^ l = c1 → a2 ^ l = c2 →
      (∀ p : ℕ, realRatPow (f 1) p l = a1 ^ p) →
      (∀ (z : ℝˣ), (z : ℝ) < 0 → ∀ p : ℕ, realRatPow (f z) p l = (a2 / (-(z : ℝ))) ^ p) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝˣ, f x = c / (x : ℝ) ^ l := by
    intro a1 a2 ha1_ne ha2_ne ha1l ha2l ha1_pow ha2_pow
    have ha_sq : a2 ^ 2 = a1 ^ 2 := by
      refine eq0_neg_two_eq (a1 ^ 2) (a2 ^ 2) ((Finset.range (l + 1)).filter Even)
        (fun k ↦ (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * a1 ^ k * a2 ^ (l - k))
        (fun k ↦ l - k) (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [ha2_pow (yseq n) (hy_neg n) 2, ha1_pow 2, div_pow]
        simp only [yseq, coe_nzReal]
        have hneg : -(-2 + δ n) = 2 - δ n := by ring
        rw [hneg]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ha1_pow k, ha2_pow (yseq n) (hy_neg n) (l - k), div_pow]
        simp only [yseq, coe_nzReal]
        have hneg : -(-2 + δ n) = 2 - δ n := by ring
        rw [hneg]
        ring
    have hc_sq : c2 ^ 2 = c1 ^ 2 := by
      calc
        c2 ^ 2 = (a2 ^ l) ^ 2 := by rw [ha2l]
        _ = (a2 ^ 2) ^ l := by rw [← pow_mul, mul_comm l 2, pow_mul]
        _ = (a1 ^ 2) ^ l := by rw [ha_sq]
        _ = (a1 ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
        _ = c1 ^ 2 := by rw [ha1l]
    by_cases hl_even : Even l
    · have hc1_pos : 0 < c1 := lt_of_le_of_ne (ha1l ▸ hl_even.pow_nonneg a1) hc1_ne.symm
      have hc2_pos : 0 < c2 := lt_of_le_of_ne (ha2l ▸ hl_even.pow_nonneg a2) hc2_ne.symm
      have hc_eq : c2 = c1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with h | h
        · exact h
        · linarith
      refine ⟨c1, hc1_ne, fun x ↦ ?_⟩
      rcases lt_trichotomy (x : ℝ) 0 with hxneg | hxzero | hxpos
      · rw [hf_neg x hxneg, hc_eq, hl_even.neg_pow]
      · exact False.elim (x.ne_zero hxzero)
      · exact hf_pos x hxpos
    · have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl_even
      have hc_neg : c2 = -c1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc_eq | hc_neg
        · exfalso
          have ha_eq : a2 = a1 := by
            obtain ⟨m, rfl⟩ := hl_odd
            have hpow1 : a2 * (a2 ^ 2) ^ m = a1 * (a2 ^ 2) ^ m := by
              calc
                a2 * (a2 ^ 2) ^ m = a2 ^ (2 * m + 1) := by
                  rw [← pow_mul, mul_comm 2 m, pow_succ']
                _ = c2 := ha2l
                _ = c1 := hc_eq
                _ = a1 ^ (2 * m + 1) := ha1l.symm
                _ = a1 * (a1 ^ 2) ^ m := by rw [← pow_mul, mul_comm 2 m, pow_succ']
                _ = a1 * (a2 ^ 2) ^ m := by rw [ha_sq]
            exact mul_right_cancel₀ (pow_ne_zero m (pow_ne_zero 2 ha2_ne)) hpow1
          set y3 : ℝˣ := nzReal (-3) (by norm_num)
          have hp : 2 * ((1 : ℝˣ) : ℝ) + (y3 : ℝ) ≠ 0 := by
            simp only [Units.val_one, y3, coe_nzReal]
            norm_num
          have hm : 2 * ((1 : ℝˣ) : ℝ) - (y3 : ℝ) ≠ 0 := by
            simp only [Units.val_one, y3, coe_nzReal]
            norm_num
          have hy3_neg : (y3 : ℝ) < 0 := by
            simp only [y3, coe_nzReal]
            norm_num
          have hden : 4 * realRatPow (f y3) 2 l - realRatPow (f 1) 2 l ≠ 0 := by
            rw [ha2_pow y3 hy3_neg 2, ha1_pow 2, ha_eq]
            simp only [y3, coe_nzReal]
            have hneg : -(-3 : ℝ) = 3 := by norm_num
            rw [hneg]
            have h5 : 4 * (a1 / 3) ^ 2 - a1 ^ 2 = -(5 / 9) * a1 ^ 2 := by ring
            rw [h5]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha1_ne)
          have hrec3 := (isReciprocalEqReal_iff l f).mp hrec 1 y3 hp hm hden
          have hfp : f (nzReal (2 * ((1 : ℝˣ) : ℝ) + (y3 : ℝ)) hp) = c1 := by
            have hnegp : ((nzReal (2 * ((1 : ℝˣ) : ℝ) + (y3 : ℝ)) hp : ℝˣ) : ℝ) < 0 := by
              simp only [coe_nzReal, Units.val_one, y3]
              norm_num
            rw [hf_neg _ hnegp, hc_eq]
            simp only [coe_nzReal, Units.val_one, y3]
            have h1 : -(2 * (1 : ℝ) + -3) = 1 := by norm_num
            rw [h1, one_pow, div_one]
          have hfm : f (nzReal (2 * ((1 : ℝˣ) : ℝ) - (y3 : ℝ)) hm) = c1 / 5 ^ l := by
            have hposm : 0 < ((nzReal (2 * ((1 : ℝˣ) : ℝ) - (y3 : ℝ)) hm : ℝˣ) : ℝ) := by
              simp only [coe_nzReal, Units.val_one, y3]
              norm_num
            rw [hf_pos _ hposm]
            simp only [coe_nzReal, Units.val_one, y3]
            have h5 : 2 * (1 : ℝ) - -3 = 5 := by norm_num
            rw [h5]
          have hf1 : f 1 = a1 ^ l := ha1l.symm
          have hfy3 : f y3 = (a1 / 3) ^ l := by
            rw [hf_neg y3 hy3_neg, hc_eq, ← ha1l, div_pow]
            simp only [y3, coe_nzReal]
            have h3 : -(-3 : ℝ) = 3 := by norm_num
            rw [h3]
          have hsum : (∑ k ∈ (Finset.range (l + 1)).filter Even,
              (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
                realRatPow (f 1) k l * realRatPow (f y3) (l - k) l) =
              ∑ k ∈ (Finset.range (l + 1)).filter Even,
                (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * a1 ^ k * (a1 / 3) ^ (l - k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [ha1_pow k, ha2_pow y3 hy3_neg (l - k), ha_eq]
            simp only [y3, coe_nzReal]
            have h3 : -(-3 : ℝ) = 3 := by norm_num
            rw [h3]
          rw [hfp, hfm, hsum, ha2_pow y3 hy3_neg 2, ha1_pow 2, ha_eq, hf1, hfy3] at hrec3
          simp only [y3, coe_nzReal] at hrec3
          have h3 : -(-3 : ℝ) = 3 := by norm_num
          rw [h3] at hrec3
          have hpab : 2 * (a1 / 3) + a1 ≠ 0 := by
            have heq : 2 * (a1 / 3) + a1 = (5 / 3) * a1 := by ring
            rw [heq]
            exact mul_ne_zero (by norm_num) ha1_ne
          have hmab : 2 * (a1 / 3) - a1 ≠ 0 := by
            have heq : 2 * (a1 / 3) - a1 = -(1 / 3) * a1 := by ring
            rw [heq]
            exact mul_ne_zero (by norm_num) ha1_ne
          rw [rationalRecip_eq_add_of_pow l (a := a1) (b := a1 / 3) hpab hmab] at hrec3
          have hab1 : a1 * (a1 / 3) / (2 * (a1 / 3) + a1) = a1 / 5 := by
            field_simp
            ring
          have hab2 : a1 * (a1 / 3) / (2 * (a1 / 3) - a1) = -a1 := by
            field_simp
            ring
          rw [hab1, hab2, div_pow, hl_odd.neg_pow, ha1l] at hrec3
          have h2c : 2 * c1 = 0 := by linarith
          exact hc1_ne (by linarith)
        · exact hc_neg
      refine ⟨c1, hc1_ne, fun x ↦ ?_⟩
      rcases lt_trichotomy (x : ℝ) 0 with hxneg | hxzero | hxpos
      · rw [hf_neg x hxneg, hc_neg, hl_odd.neg_pow]
        ring
      · exact False.elim (x.ne_zero hxzero)
      · exact hf_pos x hxpos
  by_cases hpos12 : 0 < c1 ∧ 0 < c2
  · obtain ⟨hc1_pos, hc2_pos⟩ := hpos12
    set a1 : ℝ := c1 ^ (1 / (l : ℝ))
    set a2 : ℝ := c2 ^ (1 / (l : ℝ))
    have ha1_pos : 0 < a1 := Real.rpow_pos_of_pos hc1_pos _
    have ha2_pos : 0 < a2 := Real.rpow_pos_of_pos hc2_pos _
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    have ha1l : a1 ^ l = c1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc1_pos.le]
      simp [hl0]
    have ha2l : a2 ^ l = c2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc2_pos.le]
      simp [hl0]
    refine hroots_impl a1 a2 ha1_pos.ne' ha2_pos.ne' ha1l ha2l ?_ ?_
    · intro p
      have hf1 : f 1 = a1 ^ l := ha1l.symm
      rw [hf1]
      exact realRatPow_pow_of_nonneg ha1_pos.le p l hl
    · intro z hz p
      rw [hf_neg z hz, ← ha2l, ← div_pow]
      exact realRatPow_pow_of_nonneg (div_nonneg ha2_pos.le (neg_pos.mpr hz).le) p l hl
  · have h4 : ¬ 4 ∣ l := by
      rcases hdom with h4 | hpos
      · exact h4
      · exact False.elim (hpos12 ⟨hpos 1, hpos (-1)⟩)
    by_cases hl_even : Even l
    · obtain ⟨m, rfl⟩ := hl_even
      obtain ⟨hm_pos, hm_odd, h4m⟩ := odd_and_not_four_dvd_of_add_self hl h4
      obtain ⟨b1, _, hb1m⟩ := signedOddRoot c1 hc1_ne hm_odd
      obtain ⟨b2, _, hb2m⟩ := signedOddRoot c2 hc2_ne hm_odd
      have hb1_even : ∀ j : ℕ, realRatPow (f 1) (2 * j) (m + m) = b1 ^ j := by
        intro j
        have hf1 : f 1 = b1 ^ m := hb1m.symm
        rw [realRatPow_even_double, hf1]
        exact realRatPow_pow_of_not_four_dvd hm_pos h4m (Or.inr hm_odd)
      have hb2_even : ∀ (z : ℝˣ), (z : ℝ) < 0 → ∀ j : ℕ,
          realRatPow (f z) (2 * j) (m + m) = (b2 / (-(z : ℝ)) ^ 2) ^ j := by
        intro z hz j
        rw [realRatPow_even_double, hf_neg z hz, ← hb2m]
        have hdiv : b2 ^ m / (-(z : ℝ)) ^ (m + m) = (b2 / (-(z : ℝ)) ^ 2) ^ m := by
          rw [div_pow, ← two_mul m, pow_mul]
        rw [hdiv]
        exact realRatPow_pow_of_not_four_dvd hm_pos h4m (Or.inr hm_odd)
      have hb_eq : b2 = b1 := by
        refine eq0_neg_two_eq b1 b2 ((Finset.range (m + m + 1)).filter Even)
          (fun k ↦ (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
            b1 ^ (k / 2) * b2 ^ (m - k / 2))
          (fun k ↦ 2 * (m - k / 2)) (fun n ↦ ?_) (fun n ↦ ?_)
        · change 4 * realRatPow (f (yseq n)) (2 * 1) (m + m) -
              realRatPow (f 1) (2 * 1) (m + m) = 4 * (b2 / (2 - δ n) ^ 2) - b1
          rw [hb2_even (yseq n) (hy_neg n) 1, hb1_even 1]
          simp only [yseq, coe_nzReal, pow_one]
          have hneg : -(-2 + δ n) = 2 - δ n := by ring
          rw [hneg]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
          have hk_eq : k = 2 * j := by omega
          have hrem_eq : m + m - k = 2 * (m - j) := by omega
          have hdiv2 : k / 2 = j := by omega
          rw [hdiv2, hrem_eq, hk_eq, hb1_even j, hb2_even (yseq n) (hy_neg n) (m - j), div_pow,
            ← pow_mul]
          simp only [yseq, coe_nzReal]
          have hneg : -(-2 + δ n) = 2 - δ n := by ring
          rw [hneg]
          ring
      have hc_eq : c2 = c1 := by rw [← hb2m, ← hb1m, hb_eq]
      refine ⟨c1, hc1_ne, fun x ↦ ?_⟩
      rcases lt_trichotomy (x : ℝ) 0 with hxneg | hxzero | hxpos
      · rw [hf_neg x hxneg, hc_eq, (Even.add_self m).neg_pow]
      · exact False.elim (x.ne_zero hxzero)
      · exact hf_pos x hxpos
    · have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl_even
      obtain ⟨a1, ha1_ne, ha1l⟩ := signedOddRoot c1 hc1_ne hl_odd
      obtain ⟨a2, ha2_ne, ha2l⟩ := signedOddRoot c2 hc2_ne hl_odd
      refine hroots_impl a1 a2 ha1_ne ha2_ne ha1l ha2l ?_ ?_
      · intro p
        have hf1 : f 1 = a1 ^ l := ha1l.symm
        rw [hf1]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inr hl_odd)
      · intro z hz p
        rw [hf_neg z hz, ← ha2l, ← div_pow]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inr hl_odd)

/-- Requiring the denominator `4 * (f y)^(2/l) - (f x)^(2/l)` to be nonzero for all
`x, y : ℝˣ` makes the continuity, nowhere-vanishing, and reciprocal-equation hypotheses
jointly vacuous for every `l ≥ 1`. -/
theorem counterexample_sec2_theo1_vacuous_hypotheses {l : ℕ} (hl : 0 < l) :
    ¬ ∃ f : ℝˣ → ℝ,
      Continuous f ∧
      (∀ x : ℝˣ, f x ≠ 0) ∧
      IsReciprocalEqReal l f ∧
      (∀ x y : ℝˣ, 4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0) := by
  rintro ⟨f, hcont, hne, hrec, hden⟩
  have hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x := by
    by_cases h4 : 4 ∣ l
    · refine Or.inr fun x ↦ lt_of_not_ge fun hx_le ↦ ?_
      have hx_neg : f x < 0 := lt_of_le_of_ne hx_le (hne x)
      have hgcd : Nat.gcd 2 l = 2 := Nat.gcd_eq_left (dvd_trans (by decide : 2 ∣ 4) h4)
      have hq_even : ¬ Odd (l / Nat.gcd 2 l) := by
        rw [hgcd, Nat.not_odd_iff_even]
        obtain ⟨k, hk⟩ := h4
        refine ⟨k, ?_⟩
        omega
      have hpow0 : realRatPow (f x) 2 l = 0 := by
        rw [realRatPow_def]
        simp [hx_neg.not_ge, hq_even]
      have hdiag := hden x x
      rw [hpow0] at hdiag
      norm_num at hdiag
    · exact Or.inl h4
  obtain ⟨c, hc, hf⟩ := general_solution_eq0 hl f hcont hne hdom hrec
  have hdom' : 0 < c ∨ ¬ 4 ∣ l := hdom.elim Or.inr fun hpos ↦ Or.inl (by
    have h1 := hpos 1
    rw [hf 1] at h1
    simpa using h1)
  refine counterexample_sec2_theo1_unrestricted_domain hl hc hdom' fun x y ↦ ?_
  simpa only [hf x, hf y] using hden x y

/-- Characterization of continuous, nowhere-zero solutions of `IsReciprocalEqReal l` (`l ≥ 1`)
under the domain condition `¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x`. -/
theorem general_solution_eq0_iff {l : ℕ} (hl : 0 < l) (f : ℝˣ → ℝ)
    (hcont : Continuous f) (hne : ∀ x : ℝˣ, f x ≠ 0)
    (hdom : ¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x) :
    IsReciprocalEqReal l f ↔ ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝˣ, f x = c / (x : ℝ) ^ l := by
  refine ⟨general_solution_eq0 hl f hcont hne hdom, ?_⟩
  rintro ⟨c, hc, hf⟩
  have hfeq : f = fun x : ℝˣ ↦ c / (x : ℝ) ^ l := funext hf
  rw [hfeq]
  rcases hdom with h4 | hpos
  · exact isReciprocalEqReal_const_div_pow_of_not_four_dvd hl h4 hc
  · have hcpos : 0 < c := by
      have h1 := hpos 1
      rw [hf 1] at h1
      simpa using h1
    exact isReciprocalEqReal_const_div_pow hl hcpos

/-- Non-vacuity witness showing that `f(x) = 1 / x^l` satisfies all hypotheses of
`general_solution_eq0` and `general_solution_eq0_iff` for every `l ≥ 1`. -/
theorem general_solution_eq0_witness {l : ℕ} (hl : 0 < l) :
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ l
    Continuous f ∧ (∀ x : ℝˣ, f x ≠ 0) ∧ (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < f x) ∧
    IsReciprocalEqReal l f := by
  refine ⟨?_, fun x ↦ div_ne_zero one_ne_zero (pow_ne_zero l x.ne_zero), ?_,
    isReciprocalEqReal_const_div_pow hl one_pos⟩
  · exact continuous_const.div (Units.continuous_val.pow l) fun x ↦ pow_ne_zero l x.ne_zero
  · by_cases hl_even : Even l
    · obtain ⟨m, rfl⟩ := hl_even
      refine Or.inr fun x ↦ div_pos one_pos ?_
      rw [← two_mul, pow_mul']
      exact sq_pos_of_ne_zero (pow_ne_zero m x.ne_zero)
    · exact Or.inl fun ⟨k, hk⟩ ↦ hl_even ⟨2 * k, by omega⟩

end Papers.arxiv_2206_03561
