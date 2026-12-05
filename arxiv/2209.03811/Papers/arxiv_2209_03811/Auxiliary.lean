module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Scalar Step-Size Recurrences (`arXiv:2209.03811v1`, Appendix E)

Scalar step-size recurrence inequalities `\label{lem:aux}` (`Lemma 5`) and `\label{lem:aux2}`
(`Lemma 6`) from Appendix E of Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative
Prediction with Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.«arxiv-2209.03811».stepSizeProdSum_le_p1`: exact `\label{lem:aux}` for exponent
  `p = 1` under `γ 1 < 2 / a` (also giving nonnegativity of the partial sums).
* `Papers.«arxiv-2209.03811».stepSizeProdSum_le_linearRatio`: repaired `\label{lem:aux}` for all
  `p ≥ 1` under `γ 1 ≤ 1 / a` and `(γ j)^p ≤ (1 + (a / 2) * γ (j + 1)) * (γ (j + 1))^p`.
* `Papers.«arxiv-2209.03811».stepSizeProdSum_le_unit`: literal-ratio `\label{lem:aux}` under the
  repaired step-size cap `γ 1 ≤ min 1 (1 / a)`.
* `Papers.«arxiv-2209.03811».stepSizeGeomSum_le`: `\label{lem:aux2}` (`Lemma 6`) for geometric
  decay `(1 - ρ / 2)` with `0 < ρ ≤ 1`.

## Source correspondence

* Appendix E (`L1171-1217`): `\label{lem:aux}` and `\label{lem:aux2}`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2209_03811

section StepSizeAux

/-- **Lemma 5 (`\label{lem:aux}`, `p = 1`)**: if `a > 0`, `γ : ℕ → ℝ` is nonnegative and
non-increasing on `j ≥ 1` with `γ 1 ≤ 2 / a` and `γ j ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1)`
for all `j ≥ 1`, then for every `t ≥ 1`,
`0 ≤ ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤ (2 / a) * γ t`. -/
theorem stepSizeProdSum_le_p1 {a : ℝ} (ha : 0 < a) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1 : γ 1 ≤ 2 / a) (hratio : ∀ j ≥ 1, γ j ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1))
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ∧
      ∑ j ∈ Finset.Icc 1 t, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
        (2 / a) * γ t := by
  let S : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)
  change 0 ≤ S t ∧ S t ≤ (2 / a) * γ t
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hS_succ : ∀ k ≥ 1, S (k + 1) = (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
    intro k hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hIcc_ins : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem' : k + 1 ∉ Finset.Icc (j + 1) k := by simp
    rw [hIcc_ins, Finset.prod_insert hnotmem']
    ring
  induction t, ht using Nat.le_induction with
  | base =>
    dsimp [S]
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.prod_empty, mul_one]
    have h0 := hγ_nn 1 le_rfl
    refine ⟨sq_nonneg (γ 1), ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right hγ1 h0
  | succ k hk ih =>
    obtain ⟨ih_nn, ih_ub⟩ := ih
    rw [hS_succ k hk]
    have hk_nn := hγ_nn k hk
    have hk1_nn := hγ_nn (k + 1) (by omega)
    have hk_le : γ k ≤ 2 / a := (hγ_le_first k hk).trans hγ1
    have hk1_le : γ (k + 1) ≤ 2 / a := (hγ_le_first (k + 1) (by omega)).trans hγ1
    by_cases hsign : γ (k + 1) ≤ 1 / a
    · have hfac_nn : 0 ≤ 1 - γ (k + 1) * a := by
        have := mul_le_mul_of_nonneg_right hsign ha.le
        rw [one_div_mul_cancel ha.ne'] at this
        linarith
      refine ⟨add_nonneg (mul_nonneg hfac_nn ih_nn) (sq_nonneg _), ?_⟩
      have h1 : (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 ≤
          (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 := by
        gcongr
      have h2 : (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 ≤
          (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
            γ (k + 1) ^ 2 := by
        have hpos2a : 0 ≤ (1 - γ (k + 1) * a) * (2 / a) :=
          mul_nonneg hfac_nn (div_nonneg zero_le_two ha.le)
        have := mul_le_mul_of_nonneg_left (hratio k hk) hpos2a
        linarith
      have halg : (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
            γ (k + 1) ^ 2 =
          (2 / a) * γ (k + 1) * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) := by
        field_simp [ha.ne']
        ring
      have hsub_le : (2 / a) * γ (k + 1) * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) ≤
          (2 / a) * γ (k + 1) := by
        have hsq_nn : 0 ≤ (a ^ 2 / 2) * γ (k + 1) ^ 2 := by positivity
        have hprod_nn : 0 ≤ (2 / a) * γ (k + 1) := by positivity
        nlinarith
      linarith
    · push Not at hsign
      have hfac_neg : 1 - γ (k + 1) * a ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hsign.le ha.le
        rw [one_div_mul_cancel ha.ne'] at this
        linarith
      have hlow : 0 ≤ (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
        have h1 : (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 ≤
            (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ 2 := by
          have := mul_le_mul_of_nonpos_left ih_ub hfac_neg
          linarith
        have h2 : (1 - γ (k + 1) * a) * ((2 / a) * (2 / a)) + γ (k + 1) ^ 2 ≤
            (1 - γ (k + 1) * a) * ((2 / a) * γ k) + γ (k + 1) ^ 2 := by
          have hmul : (2 / a) * γ k ≤ (2 / a) * (2 / a) :=
            mul_le_mul_of_nonneg_left hk_le (div_nonneg zero_le_two ha.le)
          have := mul_le_mul_of_nonpos_left hmul hfac_neg
          linarith
        have halg : (1 - γ (k + 1) * a) * ((2 / a) * (2 / a)) + γ (k + 1) ^ 2 =
            (2 / a - γ (k + 1)) ^ 2 := by
          field_simp [ha.ne']
          ring
        linarith [sq_nonneg (2 / a - γ (k + 1))]
      refine ⟨hlow, ?_⟩
      have h1 : (1 - γ (k + 1) * a) * S k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfac_neg ih_nn
      have h2 : γ (k + 1) ^ 2 ≤ (2 / a) * γ (k + 1) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hk1_le hk1_nn
      linarith

/-- **Repaired Lemma 5 (`\label{lem:aux}`, general `p ≥ 1`)**: if `a > 0`, `1 ≤ p`, `γ : ℕ → ℝ` is
nonnegative and non-increasing on `j ≥ 1` with `γ 1 ≤ 1 / a` and
`γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p` for all `j ≥ 1`, then for all `t ≥ 1`,
`∑ j ∈ Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Icc (j + 1) t, (1 - γ l * a) ≤ (2 / a) * γ t ^ p`. -/
theorem stepSizeProdSum_le_linearRatio {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1 : γ 1 ≤ 1 / a)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
      (2 / a) * γ t ^ p := by
  let S : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc 1 k, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)
  change S t ≤ (2 / a) * γ t ^ p
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hS_succ : ∀ k ≥ 1, S (k + 1) = (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ (p + 1) := by
    intro k hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hIcc_ins : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem' : k + 1 ∉ Finset.Icc (j + 1) k := by simp
    rw [hIcc_ins, Finset.prod_insert hnotmem']
    ring
  induction t, ht using Nat.le_induction with
  | base =>
    dsimp [S]
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.prod_empty, mul_one]
    have h0 := hγ_nn 1 le_rfl
    have h2a : γ 1 ≤ 2 / a := hγ1.trans (by
      rw [one_div, div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr ha.le) one_le_two)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h2a (pow_nonneg h0 p)
  | succ k hk ih =>
    rw [hS_succ k hk]
    have hk1_nn := hγ_nn (k + 1) (by omega)
    have hk1_le : γ (k + 1) ≤ 1 / a := (hγ_le_first (k + 1) (by omega)).trans hγ1
    have hfac_nn : 0 ≤ 1 - γ (k + 1) * a := by
      have := mul_le_mul_of_nonneg_right hk1_le ha.le
      rw [one_div_mul_cancel ha.ne'] at this
      linarith
    have h1 : (1 - γ (k + 1) * a) * S k + γ (k + 1) ^ (p + 1) ≤
        (1 - γ (k + 1) * a) * ((2 / a) * γ k ^ p) + γ (k + 1) ^ (p + 1) := by
      gcongr
    have h2 : (1 - γ (k + 1) * a) * ((2 / a) * γ k ^ p) + γ (k + 1) ^ (p + 1) ≤
        (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1) ^ p)) +
          γ (k + 1) ^ (p + 1) := by
      have hpos2a : 0 ≤ (1 - γ (k + 1) * a) * (2 / a) :=
        mul_nonneg hfac_nn (div_nonneg zero_le_two ha.le)
      have := mul_le_mul_of_nonneg_left (hratio k hk) hpos2a
      linarith
    have hp_ne : p ≠ 0 := by omega
    have halg : (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1) ^ p)) +
          γ (k + 1) ^ (p + 1) =
        (2 / a) * γ (k + 1) ^ p * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) := by
      rw [pow_succ']
      field_simp [ha.ne']
      ring
    have hsub_le : (2 / a) * γ (k + 1) ^ p * (1 - (a ^ 2 / 2) * γ (k + 1) ^ 2) ≤
        (2 / a) * γ (k + 1) ^ p := by
      have hsq_nn : 0 ≤ (a ^ 2 / 2) * γ (k + 1) ^ 2 := by positivity
      have hprod_nn : 0 ≤ (2 / a) * γ (k + 1) ^ p :=
        mul_nonneg (div_nonneg zero_le_two ha.le) (pow_nonneg hk1_nn p)
      nlinarith
    linarith

/-- **Repaired Lemma 5 (`\label{lem:aux}`, literal ratio under `γ 1 ≤ min 1 (1 / a)`)**:
when `γ 1 ≤ min 1 (1 / a)`, the paper's `p`-power step-size ratio condition
`γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p` suffices for
`stepSizeProdSum_le_linearRatio`. -/
theorem stepSizeProdSum_le_unit {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j) (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_one : γ 1 ≤ 1) (hγ1_a : γ 1 ≤ 1 / a)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
      (2 / a) * γ t ^ p := by
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  refine stepSizeProdSum_le_linearRatio ha hp hγ_nn hγ_anti hγ1_a (fun j hj ↦ ?_) ht
  have hj1_nn : 0 ≤ γ (j + 1) := hγ_nn (j + 1) (by omega)
  have hj1_le1 : γ (j + 1) ≤ 1 := (hγ_le_first (j + 1) (by omega)).trans hγ1_one
  have hpow_le : γ (j + 1) ^ p ≤ γ (j + 1) := pow_le_of_le_one hj1_nn hj1_le1 (by omega)
  have hlin : (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p ≤
      (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p := by
    gcongr
  exact (hratio j hj).trans hlin

/-- **Lemma 6 (`\label{lem:aux2}`)**: if `0 < ρ ≤ 1`, `γ : ℕ → ℝ` is nonnegative on `j ≥ 1`, and
`γ j ^ p ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1) ^ p` for all `j ≥ 1`, then for every `t : ℕ`,
`∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤ (4 / ρ) * γ (t + 1) ^ p`. -/
theorem stepSizeGeomSum_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (p : ℕ) {γ : ℕ → ℝ}
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hratio : ∀ j ≥ 1, γ j ^ p ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1) ^ p) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤
      (4 / ρ) * γ (t + 1) ^ p := by
  have h2ρ_ne : 2 - ρ ≠ 0 := by linarith
  have hden_pos : 0 < 4 - 2 * ρ := by linarith
  have h1ρ_nn : 0 ≤ 1 - ρ / 2 := by linarith
  have hstep_id : (1 - ρ / 2) * (1 + ρ / (4 - 2 * ρ)) = 1 - ρ / 4 := by
    have h1 : 1 - ρ / 2 = (2 - ρ) / 2 := by ring
    have h2 : 1 + ρ / (4 - 2 * ρ) = (4 - ρ) / (4 - 2 * ρ) := by
      rw [one_add_div hden_pos.ne']
      congr 1
      ring
    rw [h1, h2, div_mul_div_comm]
    have hden_eq : 2 * (4 - 2 * ρ) = (2 - ρ) * 4 := by ring
    rw [hden_eq, mul_comm (2 - ρ) 4, mul_comm (2 - ρ) (4 - ρ), mul_div_mul_right _ _ h2ρ_ne]
    ring
  induction t with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    have h1le : 1 ≤ 4 / ρ := by
      rw [one_le_div hρ0]
      linarith
    have hpow_nn : 0 ≤ γ 1 ^ p := pow_nonneg (hγ_nn 1 le_rfl) p
    nlinarith
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1 + 1) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : t + 2 ∉ Finset.Icc 1 (t + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hhead : (1 - ρ / 2) ^ (t + 1 + 1 - (t + 2)) * γ (t + 2) ^ p = γ (t + 2) ^ p := by
      rw [show t + 1 + 1 - (t + 2) = 0 by omega, pow_zero, one_mul]
    have htail :
        ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 + 1 - i) * γ i ^ p =
          (1 - ρ / 2) * ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ t + 1 := (Finset.mem_Icc.mp hi).2
      rw [show t + 1 + 1 - i = (t + 1 - i) + 1 by omega, pow_succ']
      ring
    rw [hhead, htail]
    have hih_scaled :
        (1 - ρ / 2) * ∑ i ∈ Finset.Icc 1 (t + 1), (1 - ρ / 2) ^ (t + 1 - i) * γ i ^ p ≤
          (1 - ρ / 2) * ((4 / ρ) * γ (t + 1) ^ p) :=
      mul_le_mul_of_nonneg_left ih h1ρ_nn
    have hratio_t := hratio (t + 1) (by omega)
    have hscale :
        (1 - ρ / 2) * ((4 / ρ) * γ (t + 1) ^ p) ≤
          (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) := by
      gcongr
    have halg : (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) +
          γ (t + 2) ^ p =
        (4 / ρ) * γ (t + 2) ^ p := by
      calc (1 - ρ / 2) * ((4 / ρ) * ((1 + ρ / (4 - 2 * ρ)) * γ (t + 2) ^ p)) + γ (t + 2) ^ p
          = ((1 - ρ / 2) * (1 + ρ / (4 - 2 * ρ))) * (4 / ρ) * γ (t + 2) ^ p +
              γ (t + 2) ^ p := by ring
        _ = (1 - ρ / 4) * (4 / ρ) * γ (t + 2) ^ p + γ (t + 2) ^ p := by rw [hstep_id]
        _ = (4 / ρ) * γ (t + 2) ^ p := by
            field_simp [hρ0.ne']
            ring
    linarith

end StepSizeAux

end Papers.arxiv_2209_03811
