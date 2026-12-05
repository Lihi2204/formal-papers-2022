module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BurstDeletion
public import PaperLib.InformationTheory.Coding.RunSyndrome
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Definitions, Equivalence, and Exact Burst Balls for `(t, s)`-Burst Codes

This module formalizes the definitions and initial results for `(t, s)`-deletion-insertion-burst
correcting codes under standard Lean axioms, building on `InformationTheory.Coding.burstEdit`,
`burstBall`, `IsBurstCorrecting`, `burstDeleteAt`, and `burstDeletionBall`.

## Main declarations

* `redundancy`, `redundancy_def`, `redundancy_le_iff_le_card`, `le_redundancy_iff_card_le`,
  `redundancy_lt_iff_lt_card`: base-2 code redundancy `n - log_2 |C|` and cardinality bridges.
* `exactBurstBall`, `exactBurstBall_def`, `mem_exactBurstBall_iff`, `exactBurstBall_zero_zero`,
  `exactBurstBall_subset_burstBall`, `exactBurstBall_zero_right_eq_burstDeletionBall`,
  `exactBurstBall_zero_left_eq_burstBall`: exact `(k, l)`-burst ball `B'_{k, l}(x)`.
* `example_one_burstBall_witness`: explicit computation of `B_{4, 1}(101000111)`.
* `isBurstCorrecting_comm`, `isBurstCorrecting_iff_swap`: equivalence of `(t, s)`-burst and
  `(s, t)`-burst correcting codes for `max t s ≤ n` (handling both `j < t` and `t ≤ j`).
* `remark_nonEquiv_three_one_two_two`, `remark_nonEquiv_three_one_two_two_append`: explicit
  witnesses (length `5` and arbitrary prefix/suffix `u`, `v`) separating `(3, 1)` and `(2, 2)`.

## Source correspondence (`main.tex`, `arXiv:2201.10259`)

* Section 2.1 (`main.tex:124-134`): `example_one_burstBall_witness`, `redundancy`.
* Section 3 (, `main.tex:188-257`): Theorem 1 (`isBurstCorrecting_iff_swap`,
  `isBurstCorrecting_comm`) and Remark 1 (`remark_nonEquiv_three_one_two_two`,
  `remark_nonEquiv_three_one_two_two_append`).
* Section 4 (, `main.tex:265-270`): `exactBurstBall` (`B'_{k, \ell}(x)`).

## Formalization Notes

None for this module. Theorem 1 Case 2 (`main.tex:227-243`) writes `j - t + 1` assuming `t ≤ j`;
our proof handles all `0 ≤ s, t ≤ n`, including `j < t`.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Code redundancy -/

/-- Base-2 redundancy `n - log_2 |C|` of a finite code `C ⊆ Fin n → α`. -/
noncomputable def redundancy {n : ℕ} {α : Type*} (C : Finset (Fin n → α)) : ℝ :=
  (n : ℝ) - Real.logb 2 (C.card : ℝ)

theorem redundancy_def {n : ℕ} {α : Type*} (C : Finset (Fin n → α)) :
    redundancy C = (n : ℝ) - Real.logb 2 (C.card : ℝ) := by
  unfold redundancy; rfl

/-- Upper-bounding redundancy of a nonempty code is equivalent to lower-bounding its size. -/
theorem redundancy_le_iff_le_card {n : ℕ} {α : Type*} {C : Finset (Fin n → α)}
    (hC : 0 < C.card) (r : ℝ) :
    redundancy C ≤ r ↔ (2 : ℝ) ^ ((n : ℝ) - r) ≤ (C.card : ℝ) := by
  rw [redundancy_def, sub_le_comm, Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hC)]

/-- Lower-bounding redundancy of a nonempty code is equivalent to upper-bounding its size. -/
theorem le_redundancy_iff_card_le {n : ℕ} {α : Type*} {C : Finset (Fin n → α)}
    (hC : 0 < C.card) (r : ℝ) :
    r ≤ redundancy C ↔ (C.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - r) := by
  rw [redundancy_def, le_sub_comm, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hC)]

/-- Strictly upper-bounding redundancy of a nonempty code is equivalent to strictly
lower-bounding its size. -/
theorem redundancy_lt_iff_lt_card {n : ℕ} {α : Type*} {C : Finset (Fin n → α)}
    (hC : 0 < C.card) (r : ℝ) :
    redundancy C < r ↔ (2 : ℝ) ^ ((n : ℝ) - r) < (C.card : ℝ) := by
  rw [redundancy_def, sub_lt_comm, Real.lt_logb_iff_rpow_lt (by norm_num) (Nat.cast_pos.mpr hC)]

/-! ### Exact `(k, l)`-burst ball `B'_{k, l}(x)` -/

/-- The exact `(k, l)`-burst ball of `x : Fin n → α`: words obtained by deleting `k` consecutive
symbols starting at `i` (`i + k ≤ n`) and inserting `y : Fin l → α` at `i`, such that when
`0 < k` and `0 < l`, the first and last inserted symbols differ from the first and last deleted
symbols (`x[i] ≠ y[0]` and `x[i + k - 1] ≠ y[l - 1]`). -/
def exactBurstBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (k l : ℕ) : Finset (Fin (n - k + l) → α) :=
  ((Finset.range (n + 1)).filter fun i ↦ i + k ≤ n).biUnion fun i ↦
    if hi : i + k ≤ n then
      (Finset.univ.filter fun y : Fin l → α ↦ ∀ (hk : 0 < k) (hl : 0 < l),
        x ⟨i, by omega⟩ ≠ y ⟨0, hl⟩ ∧ x ⟨i + k - 1, by omega⟩ ≠ y ⟨l - 1, by omega⟩).image
        (burstEdit x i)
    else ∅

theorem exactBurstBall_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (k l : ℕ) :
    exactBurstBall x k l =
      ((Finset.range (n + 1)).filter fun i ↦ i + k ≤ n).biUnion fun i ↦
        if hi : i + k ≤ n then
          (Finset.univ.filter fun y : Fin l → α ↦ ∀ (hk : 0 < k) (hl : 0 < l),
            x ⟨i, by omega⟩ ≠ y ⟨0, hl⟩ ∧ x ⟨i + k - 1, by omega⟩ ≠ y ⟨l - 1, by omega⟩).image
            (burstEdit x i)
        else ∅ := by
  unfold exactBurstBall; rfl

@[simp, grind =]
theorem mem_exactBurstBall_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (k l : ℕ) (z : Fin (n - k + l) → α) :
    z ∈ exactBurstBall x k l ↔
      ∃ (i : ℕ) (hi : i + k ≤ n) (y : Fin l → α),
        (∀ (hk : 0 < k) (hl : 0 < l),
          x ⟨i, by omega⟩ ≠ y ⟨0, hl⟩ ∧ x ⟨i + k - 1, by omega⟩ ≠ y ⟨l - 1, by omega⟩) ∧
        burstEdit x i y = z := by
  rw [exactBurstBall_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hz⟩; rw [Finset.mem_filter] at hi
    simp only [hi.2, ↓reduceDIte, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩; rw [Finset.mem_filter] at hy; exact ⟨i, hi.2, y, hy.2, rfl⟩
  · rintro ⟨i, hi, y, hy, rfl⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩, ?_⟩
    simp only [hi, ↓reduceDIte, Finset.mem_image]
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩

/-- Deleting `k` symbols and inserting `0` symbols via `burstEdit` equals `burstDeleteAt`. -/
theorem burstEdit_zero_right_eq_burstDeleteAt {n k i : ℕ} {α : Type*}
    (x : Fin n → α) (hi : i + k ≤ n) :
    burstEdit x i (Fin.elim0 : Fin 0 → α) = burstDeleteAt x k i := by
  ext j; rcases lt_or_ge j.1 i with hj | hj
  · rw [burstEdit_elim0_apply_lt x hi hj, burstDeleteAt_apply_of_lt x hi hj]
  · rw [burstEdit_elim0_apply_ge x hi hj, burstDeleteAt_apply_of_ge x hi hj]

/-- Applying a `(0, 0)`-burst edit at any valid index `i ≤ n` leaves `x` unchanged. -/
theorem burstEdit_zero_zero {n i : ℕ} {α : Type*} (x : Fin n → α) (hi : i ≤ n) :
    burstEdit (t := 0) x i (Fin.elim0 : Fin 0 → α) = x := by
  ext j; rcases lt_or_ge j.1 i with hj | hj
  · rw [burstEdit_elim0_apply_lt x (by omega) hj]; rfl
  · rw [burstEdit_elim0_apply_ge x (by omega) hj]; rfl

@[simp]
theorem exactBurstBall_zero_zero {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) : exactBurstBall x 0 0 = {x} := by
  ext z; rw [mem_exactBurstBall_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, y, _, rfl⟩
    rw [Subsingleton.elim y Fin.elim0]; exact burstEdit_zero_zero x (by omega)
  · intro hz; rw [hz]
    exact ⟨0, by omega, Fin.elim0, fun hk ↦ by omega, burstEdit_zero_zero x (Nat.zero_le n)⟩

/-- Every exact `(k, l)`-burst ball is contained in the `(k, l)`-burst ball. -/
theorem exactBurstBall_subset_burstBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (k l : ℕ) : exactBurstBall x k l ⊆ burstBall x k l := by
  intro z hz; rw [mem_exactBurstBall_iff] at hz; rw [mem_burstBall_iff]
  rcases hz with ⟨i, hi, y, _, rfl⟩; exact ⟨i, hi, y, rfl⟩

/-- When `l = 0`, the exact `(k, 0)`-burst ball coincides with the `k`-burst-deletion ball. -/
theorem exactBurstBall_zero_right_eq_burstDeletionBall {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin n → α) (k : ℕ) :
    exactBurstBall x k 0 = burstDeletionBall x k := by
  ext z; rw [mem_exactBurstBall_iff, mem_burstDeletionBall]
  constructor
  · rintro ⟨i, hi, y, _, rfl⟩
    rw [Subsingleton.elim y Fin.elim0, burstEdit_zero_right_eq_burstDeleteAt x hi]
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, Fin.elim0, fun _ hl ↦ by omega, burstEdit_zero_right_eq_burstDeleteAt x hi⟩

/-- When `k = 0`, the exact `(0, l)`-burst ball coincides with the `(0, l)`-burst ball. -/
theorem exactBurstBall_zero_left_eq_burstBall {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin n → α) (l : ℕ) :
    exactBurstBall x 0 l = burstBall x 0 l := by
  ext z; rw [mem_exactBurstBall_iff, mem_burstBall_iff]
  constructor
  · rintro ⟨i, hi, y, _, rfl⟩; exact ⟨i, hi, y, rfl⟩
  · rintro ⟨i, hi, y, rfl⟩; exact ⟨i, hi, y, fun hk ↦ by omega, rfl⟩

/-! ### Explicit `(4, 1)`-burst ball witness -/

private lemma fin1_zmod2_cases (y : Fin 1 → ZMod 2) : y = ![0] ∨ y = ![1] := by
  have h : y 0 = 0 ∨ y 0 = 1 := by
    generalize y 0 = b
    fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases h with h | h <;> [left; right] <;> (ext j; fin_cases j; exact h)

/-- Concrete computation of the `(4, 1)`-burst ball of `101000111`. -/
theorem example_one_burstBall_witness :
    let x : Fin 9 → ZMod 2 := ![1, 0, 1, 0, 0, 0, 1, 1, 1]
    burstBall x 4 1 =
      {![0, 0, 0, 1, 1, 1], ![1, 0, 0, 1, 1, 1], ![1, 1, 0, 1, 1, 1],
       ![1, 0, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 1], ![1, 0, 1, 0, 0, 1],
       ![1, 0, 1, 0, 0, 0]} := by
  intro x; ext z
  rw [mem_burstBall_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, y, rfl⟩
    have hi5 : i ≤ 5 := by omega
    rcases fin1_zmod2_cases y with rfl | rfl <;> interval_cases i <;>
      simp only [burstEdit_def] <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, ![0], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨0, by omega, ![1], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨1, by omega, ![1], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨2, by omega, ![1], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨3, by omega, ![0], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨4, by omega, ![0], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩
    · exact ⟨5, by omega, ![0], by ext j; fin_cases j <;> rw [burstEdit_def] <;> decide⟩

/-! ### Equivalence of `(t, s)`-burst and `(s, t)`-burst correcting codes -/

private lemma exists_mem_burstBall_swap_of_le {n a b : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ha : a ≤ n) (hb : b ≤ n) {c₁ c₂ : Fin n → α} (hne : c₁ ≠ c₂)
    {i j : ℕ} (hi : i + b ≤ n) (hj : j + b ≤ n) (hij : i ≤ j)
    {y₁ y₂ : Fin a → α} (hz : burstEdit (t := b) c₁ i y₁ = burstEdit (t := b) c₂ j y₂) :
    ∃ w : Fin (n - a + b) → α, w ∈ burstBall c₁ a b ∧ w ∈ burstBall c₂ a b := by
  have hn0 : 0 < n := by
    by_contra hn; have h0 : n = 0 := by omega
    subst h0; exact hne (Subsingleton.elim _ _)
  have hzk : ∀ (q : ℕ) (hq : q < n - b + a),
      burstEdit (t := b) c₁ i y₁ ⟨q, hq⟩ = burstEdit (t := b) c₂ j y₂ ⟨q, hq⟩ :=
    fun q hq ↦ congrFun hz ⟨q, hq⟩
  have heq_lt : ∀ (m : ℕ) (hm : m < i), c₁ ⟨m, by omega⟩ = c₂ ⟨m, by omega⟩ := by
    intro m hm; have hq := hzk m (by omega)
    rwa [burstEdit_apply_lt c₁ i y₁ hi hm,
      burstEdit_apply_lt c₂ j y₂ hj (Nat.lt_of_lt_of_le hm hij)] at hq
  have heq_ge : ∀ (m : ℕ) (hm1 : j + b ≤ m) (hm2 : m < n), c₁ ⟨m, hm2⟩ = c₂ ⟨m, hm2⟩ := by
    intro m hm1 hm2; have hq := hzk (m - b + a) (by omega)
    rw [burstEdit_apply_ge c₁ i y₁ hi (show i + a ≤ m - b + a by omega),
      burstEdit_apply_ge c₂ j y₂ hj (show j + a ≤ m - b + a by omega)] at hq
    rwa [show (⟨m - b + a + b - a, by omega⟩ : Fin n) = ⟨m, hm2⟩ from
      Fin.ext (by change m - b + a + b - a = m; omega)] at hq
  by_cases hsum : a + b ≤ n
  · by_cases hdisj : i + a ≤ j
    · let p : ℕ := j + b - a
      let u : Fin b → α := fun r ↦ c₂ ⟨j + r.1, by omega⟩
      let v : Fin b → α := fun r ↦ c₁ ⟨i + r.1, by omega⟩
      refine ⟨burstEdit c₁ p u, burstEdit_mem_burstBall c₁ (by omega) u, ?_⟩
      rw [mem_burstBall_iff]; refine ⟨i, by omega, v, ?_⟩; ext k
      rcases lt_or_ge k.1 i with hk1 | hk1
      · rw [burstEdit_apply_lt c₂ i v (by omega) hk1,
          burstEdit_apply_lt c₁ p u (by omega) (by omega)]
        exact (heq_lt k.1 hk1).symm
      · rcases lt_or_ge k.1 (i + b) with hk2 | hk2
        · rw [burstEdit_apply_mid c₂ i v (by omega) hk1 hk2,
            burstEdit_apply_lt c₁ p u (by omega) (by omega)]
          exact congrArg c₁ (Fin.ext (by change i + (k.1 - i) = k.1; omega))
        · rcases lt_or_ge k.1 p with hk3 | hk3
          · rw [burstEdit_apply_ge c₂ i v (by omega) hk2,
              burstEdit_apply_lt c₁ p u (by omega) hk3]
            have hq := hzk (k.1 + a - b) (by omega)
            rw [burstEdit_apply_ge c₁ i y₁ hi (by change i + a ≤ k.1 + a - b; omega),
              burstEdit_apply_lt c₂ j y₂ hj (by change k.1 + a - b < j; omega),
              show (⟨k.1 + a - b + b - a, by omega⟩ : Fin n) = ⟨k.1, by omega⟩ from
                Fin.ext (by change k.1 + a - b + b - a = k.1; omega)] at hq
            exact hq.symm
          · rcases lt_or_ge k.1 (p + b) with hk4 | hk4
            · rw [burstEdit_apply_ge c₂ i v (by omega) hk2,
                burstEdit_apply_mid c₁ p u (by omega) hk3 hk4]
              exact congrArg c₂ (Fin.ext (by change k.1 + a - b = j + (k.1 - p); omega))
            · rw [burstEdit_apply_ge c₂ i v (by omega) hk2,
                burstEdit_apply_ge c₁ p u (by omega) hk4]
              exact (heq_ge (k.1 + a - b) (by omega) (by omega)).symm
    · let p : ℕ := min i (n - b - a)
      let u : Fin b → α := fun r ↦ c₂ ⟨p + r.1, by omega⟩
      let v : Fin b → α := fun r ↦ c₁ ⟨p + a + r.1, by omega⟩
      have hp_le_i : p ≤ i := min_le_left _ _
      have hp_bound : p + a + b ≤ n := by omega
      have hj_le : j ≤ p + a := by
        rcases le_or_gt i (n - b - a) with hle | hlt
        · have hp_eq : p = i := min_eq_left hle; omega
        · have hp_eq : p = n - b - a := min_eq_right (by omega); omega
      refine ⟨burstEdit c₁ p u, burstEdit_mem_burstBall c₁ (by omega) u, ?_⟩
      rw [mem_burstBall_iff]; refine ⟨p + b, by omega, v, ?_⟩; ext k
      rcases lt_or_ge k.1 p with hk1 | hk1
      · rw [burstEdit_apply_lt c₂ (p + b) v (by omega) (by omega),
          burstEdit_apply_lt c₁ p u (by omega) hk1]
        exact (heq_lt k.1 (by omega)).symm
      · rcases lt_or_ge k.1 (p + b) with hk2 | hk2
        · rw [burstEdit_apply_lt c₂ (p + b) v (by omega) hk2,
            burstEdit_apply_mid c₁ p u (by omega) hk1 hk2]
          exact congrArg c₂ (Fin.ext (by change k.1 = p + (k.1 - p); omega))
        · rcases lt_or_ge k.1 (p + b + b) with hk3 | hk3
          · rw [burstEdit_apply_mid c₂ (p + b) v (by omega) hk2 hk3,
              burstEdit_apply_ge c₁ p u (by omega) hk2]
            exact congrArg c₁ (Fin.ext (by change p + a + (k.1 - (p + b)) = k.1 + a - b; omega))
          · rw [burstEdit_apply_ge c₂ (p + b) v (by omega) hk3,
              burstEdit_apply_ge c₁ p u (by omega) hk2]
            exact (heq_ge (k.1 + a - b) (by omega) (by omega)).symm
  · let w : Fin (n - a + b) → α := fun k ↦
      if hk1 : k.1 < n - a then c₁ ⟨k.1, by omega⟩
      else if hk2 : k.1 < b then c₁ ⟨0, hn0⟩
      else c₂ ⟨k.1 - b + a, by omega⟩
    let u : Fin b → α := fun r ↦ w ⟨n - a + r.1, by omega⟩
    let v : Fin b → α := fun r ↦ w ⟨r.1, by omega⟩
    refine ⟨w, ?_, ?_⟩
    · rw [mem_burstBall_iff]; refine ⟨n - a, by omega, u, ?_⟩; ext k
      rcases lt_or_ge k.1 (n - a) with hk | hk
      · rw [burstEdit_apply_lt c₁ (n - a) u (by omega) hk]; simp only [w, hk, ↓reduceDIte]
      · rw [burstEdit_apply_mid c₁ (n - a) u (by omega) hk (by omega)]
        exact congrArg w (Fin.ext (by change n - a + (k.1 - (n - a)) = k.1; omega))
    · rw [mem_burstBall_iff]; refine ⟨0, by omega, v, ?_⟩; ext k
      rcases lt_or_ge k.1 b with hk | hk
      · rw [burstEdit_apply_mid c₂ 0 v (by omega) (Nat.zero_le _) (by omega)]
        exact congrArg w (Fin.ext (by change k.1 - 0 = k.1; omega))
      · rw [burstEdit_apply_ge c₂ 0 v (by omega) (by omega)]
        simp only [w, show ¬ k.1 < n - a by omega, show ¬ k.1 < b by omega, ↓reduceDIte]
        exact congrArg c₂ (Fin.ext (by change k.1 + a - b = k.1 - b + a; omega))

private lemma isBurstCorrecting_swap_aux {n a b : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ha : a ≤ n) (hb : b ≤ n) {C : Set (Fin n → α)} (hC : IsBurstCorrecting C a b) :
    IsBurstCorrecting C b a := by
  rw [isBurstCorrecting_iff_unique]
  intro c₁ hc₁ c₂ hc₂ z hz₁ hz₂; by_contra hne
  rw [mem_burstBall_iff] at hz₁ hz₂
  rcases hz₁ with ⟨i, hi, y₁, rfl⟩; rcases hz₂ with ⟨j, hj, y₂, hzy⟩
  rcases le_total i j with hij | hji
  · obtain ⟨w, hw₁, hw₂⟩ := exists_mem_burstBall_swap_of_le ha hb hne hi hj hij hzy.symm
    exact hne (hC.eq_of_mem_burstBall hc₁ hc₂ hw₁ hw₂)
  · obtain ⟨w, hw₂, hw₁⟩ := exists_mem_burstBall_swap_of_le ha hb (Ne.symm hne) hj hi hji hzy
    exact hne (hC.eq_of_mem_burstBall hc₁ hc₂ hw₁ hw₂)

/-- Symmetry of `(t, s)`-burst and `(s, t)`-burst error correction whenever `max t s ≤ n`. -/
theorem isBurstCorrecting_comm {n t s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hmax : max t s ≤ n) (C : Set (Fin n → α)) :
    IsBurstCorrecting C t s ↔ IsBurstCorrecting C s t :=
  ⟨isBurstCorrecting_swap_aux (le_trans (le_max_left _ _) hmax)
     (le_trans (le_max_right _ _) hmax),
   isBurstCorrecting_swap_aux (le_trans (le_max_right _ _) hmax)
     (le_trans (le_max_left _ _) hmax)⟩

/-- A code of length `n` is `(t, s)`-burst correcting if and only if it is `(s, t)`-burst
correcting whenever `s ≤ t ≤ n`. -/
theorem isBurstCorrecting_iff_swap {n t s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hst : s ≤ t) (htn : t ≤ n) (C : Set (Fin n → α)) :
    IsBurstCorrecting C t s ↔ IsBurstCorrecting C s t :=
  isBurstCorrecting_comm (max_le htn (hst.trans htn)) C

/-! ### Non-equivalence of `(3, 1)`-burst and `(2, 2)`-burst correcting codes -/

private lemma append_prefix_apply_nat {a m b : ℕ} {α : Type*}
    (u : Fin a → α) (w : Fin m → α) (v : Fin b → α) {k : ℕ} (hk : k < a) :
    Fin.append u (Fin.append w v) ⟨k, by omega⟩ = u ⟨k, hk⟩ :=
  Fin.append_left u (Fin.append w v) ⟨k, hk⟩

private lemma append_mid_eq {a m b : ℕ} {α : Type*}
    (u : Fin a → α) (w : Fin m → α) (v : Fin b → α)
    (idx : Fin (a + (m + b))) (r : Fin m) (hidx : idx.1 = a + r.1) :
    Fin.append u (Fin.append w v) idx = w r := by
  have h1 : idx = Fin.natAdd a ⟨r.1, by omega⟩ :=
    Fin.ext (by rw [Fin.val_natAdd]; exact hidx)
  have h2 : (⟨r.1, by omega⟩ : Fin (m + b)) = Fin.castAdd b r := Fin.ext rfl
  rw [h1, Fin.append_right, h2, Fin.append_left]

private lemma append_suffix_apply_nat {a m b : ℕ} {α : Type*}
    (u : Fin a → α) (w : Fin m → α) (v : Fin b → α) {r : ℕ} (hr : r < b) :
    Fin.append u (Fin.append w v) ⟨a + m + r, by omega⟩ = v ⟨r, hr⟩ := by
  have h1 : (⟨a + m + r, by omega⟩ : Fin (a + (m + b))) = Fin.natAdd a ⟨m + r, by omega⟩ :=
    Fin.ext (by rw [Fin.val_natAdd]; change a + m + r = a + (m + r); omega)
  have h2 : (⟨m + r, by omega⟩ : Fin (m + b)) = Fin.natAdd m ⟨r, hr⟩ := rfl
  rw [h1, Fin.append_right, h2, Fin.append_right]

private lemma burstEdit_append_mid {a m b t s : ℕ} {α : Type*}
    (u : Fin a → α) (w₁ : Fin m → α) (v : Fin b → α) (w₂ : Fin (m - t + s) → α)
    (i : ℕ) (hi : i + t ≤ m) (y : Fin s → α) (hw : burstEdit (t := t) w₁ i y = w₂)
    (hlen : a + (m + b) - t + s = a + (m - t + s + b)) :
    burstEdit (t := t) (Fin.append u (Fin.append w₁ v)) (a + i) y =
      Fin.append u (Fin.append w₂ v) ∘ finCongr hlen := by
  ext k; simp only [Function.comp_apply, finCongr_apply]
  rcases lt_or_ge k.1 a with hk1 | hk1
  · rw [burstEdit_apply_lt _ (a + i) y (by omega) (by omega),
      append_prefix_apply_nat u w₁ v hk1,
      show Fin.cast hlen k = ⟨k.1, by omega⟩ from Fin.ext rfl,
      append_prefix_apply_nat u w₂ v hk1]
  · rcases lt_or_ge k.1 (a + (m - t + s)) with hk2 | hk2
    · rw [append_mid_eq u w₂ v (Fin.cast hlen k) ⟨k.1 - a, by omega⟩
        (by change k.1 = a + (k.1 - a); omega), ← hw]
      rcases lt_or_ge k.1 (a + i) with hk3 | hk3
      · rw [burstEdit_apply_lt _ (a + i) y (by omega) hk3,
          burstEdit_apply_lt w₁ i y hi (by change k.1 - a < i; omega)]
        exact append_mid_eq u w₁ v _ ⟨k.1 - a, by omega⟩ (by change k.1 = a + (k.1 - a); omega)
      · rcases lt_or_ge k.1 (a + i + s) with hk4 | hk4
        · rw [burstEdit_apply_mid _ (a + i) y (by omega) hk3 hk4,
            burstEdit_apply_mid w₁ i y hi
              (by change i ≤ k.1 - a; omega) (by change k.1 - a < i + s; omega)]
          exact congrArg y (Fin.ext (by change k.1 - (a + i) = k.1 - a - i; omega))
        · rw [burstEdit_apply_ge _ (a + i) y (by omega) hk4,
            burstEdit_apply_ge w₁ i y hi (by change i + s ≤ k.1 - a; omega)]
          exact append_mid_eq u w₁ v _ ⟨k.1 - a + t - s, by omega⟩
            (by change k.1 + t - s = a + (k.1 - a + t - s); omega)
    · rw [burstEdit_apply_ge _ (a + i) y (by omega) (by omega),
        show Fin.cast hlen k = ⟨a + (m - t + s) + (k.1 - (a + (m - t + s))), by omega⟩ from
          Fin.ext (by change k.1 = a + (m - t + s) + (k.1 - (a + (m - t + s))); omega),
        append_suffix_apply_nat u w₂ v (by omega),
        show (⟨k.1 + t - s, by omega⟩ : Fin (a + (m + b))) =
            ⟨a + m + (k.1 - (a + (m - t + s))), by omega⟩ from
          Fin.ext (by change k.1 + t - s = a + m + (k.1 - (a + (m - t + s))); omega),
        append_suffix_apply_nat u w₁ v (by omega)]

private lemma isBurstCorrecting_pair_of_disjoint {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {x y : Fin n → α}
    (hdisj : Disjoint (burstBall x t s) (burstBall y t s)) :
    IsBurstCorrecting ({x, y} : Set (Fin n → α)) t s := by
  rw [isBurstCorrecting_def]; intro c₁ hc₁ c₂ hc₂ hne
  rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  · exact absurd rfl hne
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hne

private lemma not_isBurstCorrecting_pair_of_mem {n t s : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {x y : Fin n → α} (hne : x ≠ y)
    {w : Fin (n - t + s) → α} (hw : w ∈ burstBall x t s ∩ burstBall y t s) :
    ¬ IsBurstCorrecting ({x, y} : Set (Fin n → α)) t s := by
  intro hC; rw [Finset.mem_inter] at hw
  exact hne (hC.eq_of_mem_burstBall (by simp) (by simp) hw.1 hw.2)

private lemma zmod2_ones_eq (r : Fin 5) : (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2) r = 1 := by
  fin_cases r <;> rfl

/-- Parameterized witnesses showing `(3, 1)`-burst and `(2, 2)`-burst correcting codes are not
equivalent for arbitrary prefix `u` and suffix `v`. -/
theorem remark_nonEquiv_three_one_two_two_append {a b : ℕ}
    (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    let x := Fin.append u (Fin.append (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) v)
    let y := Fin.append u (Fin.append (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2) v)
    let z := Fin.append u (Fin.append (![0, 1, 0, 1, 0] : Fin 5 → ZMod 2) v)
    let w₂₂ := Fin.append u (Fin.append (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2) v) ∘
      finCongr (by omega : a + (5 + b) - 2 + 2 = a + (5 + b))
    let w₃₁ := Fin.append u (Fin.append (![0, 1, 1] : Fin 3 → ZMod 2) v) ∘
      finCongr (by omega : a + (5 + b) - 3 + 1 = a + (3 + b))
    Disjoint (burstBall x 3 1) (burstBall y 3 1) ∧
      w₂₂ ∈ burstBall x 2 2 ∩ burstBall y 2 2 ∧
      IsBurstCorrecting ({x, y} : Set (Fin (a + (5 + b)) → ZMod 2)) 3 1 ∧
      ¬ IsBurstCorrecting ({x, y} : Set (Fin (a + (5 + b)) → ZMod 2)) 2 2 ∧
      Disjoint (burstBall y 2 2) (burstBall z 2 2) ∧
      w₃₁ ∈ burstBall y 3 1 ∩ burstBall z 3 1 ∧
      IsBurstCorrecting ({y, z} : Set (Fin (a + (5 + b)) → ZMod 2)) 2 2 ∧
      ¬ IsBurstCorrecting ({y, z} : Set (Fin (a + (5 + b)) → ZMod 2)) 3 1 := by
  intro x y z w₂₂ w₃₁
  have hxy_ne : x ≠ y := fun h ↦ by
    have ha := congrFun h ⟨a, by omega⟩; dsimp only [x, y] at ha
    rw [append_mid_eq u _ v _ 0 (by change a = a + 0; omega),
      append_mid_eq u _ v _ 0 (by change a = a + 0; omega)] at ha; exact absurd ha (by decide)
  have hyz_ne : y ≠ z := fun h ↦ by
    have ha := congrFun h ⟨a, by omega⟩; dsimp only [y, z] at ha
    rw [append_mid_eq u _ v _ 0 (by change a = a + 0; omega),
      append_mid_eq u _ v _ 0 (by change a = a + 0; omega)] at ha; exact absurd ha (by decide)
  have hdisj_xy : Disjoint (burstBall x 3 1) (burstBall y 3 1) := by
    rw [Finset.disjoint_left]; rintro w hwx hwy
    rw [mem_burstBall_iff] at hwx hwy
    rcases hwx with ⟨i, hi, c, rfl⟩; rcases hwy with ⟨j, hj, d, heq⟩
    have hx_pair :
        (burstEdit (t := 3) x i c ⟨a, by omega⟩ = 0 ∧
          burstEdit (t := 3) x i c ⟨a + 1, by omega⟩ = 0) ∨
        (burstEdit (t := 3) x i c ⟨a, by omega⟩ = 0 ∧
          burstEdit (t := 3) x i c ⟨a + 2, by omega⟩ = 0) ∨
        (burstEdit (t := 3) x i c ⟨a + 1, by omega⟩ = 0 ∧
          burstEdit (t := 3) x i c ⟨a + 2, by omega⟩ = 0) := by
      rcases le_or_gt i a with hia | hia
      · right; right
        rw [burstEdit_apply_ge x i c hi (by change i + 1 ≤ a + 1; omega),
          burstEdit_apply_ge x i c hi (by change i + 1 ≤ a + 2; omega)]; dsimp only [x]
        rw [append_mid_eq u _ v _ 3 (by change a + 1 + 3 - 1 = a + 3; omega),
          append_mid_eq u _ v _ 4 (by change a + 2 + 3 - 1 = a + 4; omega)]; decide
      · rcases lt_or_ge i (a + 2) with hia2 | hia2
        · have hi_eq : i = a + 1 := by omega
          subst hi_eq; right; left
          rw [burstEdit_apply_lt x (a + 1) c hi (by change a < a + 1; omega),
            burstEdit_apply_ge x (a + 1) c hi (by change a + 1 + 1 ≤ a + 2; omega)]
          dsimp only [x]
          rw [append_mid_eq u _ v _ 0 (by change a = a + 0; omega),
            append_mid_eq u _ v _ 4 (by change a + 2 + 3 - 1 = a + 4; omega)]; decide
        · left
          rw [burstEdit_apply_lt x i c hi (by change a < i; omega),
            burstEdit_apply_lt x i c hi (by change a + 1 < i; omega)]; dsimp only [x]
          rw [append_mid_eq u _ v _ 0 (by change a = a + 0; omega),
            append_mid_eq u _ v _ 1 (by change a + 1 = a + 1; omega)]; decide
    have hy_eq : ∀ (r : ℕ) (hr : r < 3),
        burstEdit (t := 3) y j d ⟨a + r, by omega⟩ = 0 → j = a + r := by
      intro r hr hz; by_contra hne
      rcases lt_or_ge (a + r) j with hlt | hgt
      · rw [burstEdit_apply_lt y j d hj hlt] at hz; dsimp only [y] at hz
        rw [append_mid_eq u _ v _ ⟨r, by omega⟩ rfl, zmod2_ones_eq] at hz
        exact absurd hz (by decide)
      · rw [burstEdit_apply_ge y j d hj (by change j + 1 ≤ a + r; omega)] at hz
        dsimp only [y] at hz
        rw [append_mid_eq u _ v _ ⟨r + 2, by omega⟩
          (by change a + r + 3 - 1 = a + (r + 2); omega), zmod2_ones_eq] at hz
        exact absurd hz (by decide)
    rcases hx_pair with ⟨ha0, ha1⟩ | ⟨ha0, ha2⟩ | ⟨ha1, ha2⟩
    · have h0 := hy_eq 0 (by omega) ((congrFun heq ⟨a, by omega⟩).trans ha0)
      have h1 := hy_eq 1 (by omega) ((congrFun heq ⟨a + 1, by omega⟩).trans ha1)
      omega
    · have h0 := hy_eq 0 (by omega) ((congrFun heq ⟨a, by omega⟩).trans ha0)
      have h2 := hy_eq 2 (by omega) ((congrFun heq ⟨a + 2, by omega⟩).trans ha2)
      omega
    · have h1 := hy_eq 1 (by omega) ((congrFun heq ⟨a + 1, by omega⟩).trans ha1)
      have h2 := hy_eq 2 (by omega) ((congrFun heq ⟨a + 2, by omega⟩).trans ha2)
      omega
  have hw22_mem : w₂₂ ∈ burstBall x 2 2 ∩ burstBall y 2 2 := by
    rw [Finset.mem_inter, mem_burstBall_iff, mem_burstBall_iff]
    refine ⟨⟨a, by omega, ![1, 1], ?_⟩, ⟨a + 3, by omega, ![0, 0], ?_⟩⟩
    · exact burstEdit_append_mid (t := 2) u _ v _ 0 (by omega) ![1, 1]
        (by ext k; fin_cases k <;> rw [burstEdit_def] <;> decide) (by omega)
    · exact burstEdit_append_mid (t := 2) u _ v _ 3 (by omega) ![0, 0]
        (by ext k; fin_cases k <;> rw [burstEdit_def] <;> decide) (by omega)
  have hdisj_yz : Disjoint (burstBall y 2 2) (burstBall z 2 2) := by
    rw [Finset.disjoint_left]; rintro w hwy hwz
    rw [mem_burstBall_iff] at hwy hwz
    rcases hwy with ⟨i, hi, c, rfl⟩; rcases hwz with ⟨j, hj, d, heq⟩
    have hyz : ∀ (r : Fin 5), (r = 0 ∨ r = 2 ∨ r = 4) →
        a + r.1 < j ∨ j + 2 ≤ a + r.1 → i ≤ a + r.1 ∧ a + r.1 < i + 2 := by
      intro r hr hmiss
      have hzero : burstEdit (t := 2) y i c ⟨a + r.1, by omega⟩ = 0 := by
        refine (congrFun heq ⟨a + r.1, by omega⟩).symm.trans ?_
        rcases hmiss with hlt | hge
        · rw [burstEdit_apply_lt z j d hj hlt]; dsimp only [z]
          rw [append_mid_eq u _ v _ r rfl]; rcases hr with rfl | rfl | rfl <;> decide
        · rw [burstEdit_apply_ge z j d hj hge]; dsimp only [z]
          rw [append_mid_eq u _ v _ r (by change a + r.1 + 2 - 2 = a + r.1; omega)]
          rcases hr with rfl | rfl | rfl <;> decide
      by_contra hnot
      rcases lt_or_ge (a + r.1) i with hlt | hge
      · rw [burstEdit_apply_lt y i c hi hlt] at hzero; dsimp only [y] at hzero
        rw [append_mid_eq u _ v _ r rfl, zmod2_ones_eq] at hzero; exact absurd hzero (by decide)
      · rw [burstEdit_apply_ge y i c hi (by change i + 2 ≤ a + r.1; omega)] at hzero
        dsimp only [y] at hzero
        rw [append_mid_eq u _ v _ r (by change a + r.1 + 2 - 2 = a + r.1; omega),
          zmod2_ones_eq] at hzero; exact absurd hzero (by decide)
    have hy0 := hyz 0 (.inl rfl)
    have hy2 := hyz 2 (.inr (.inl rfl))
    have hy4 := hyz 4 (.inr (.inr rfl))
    change _ → i ≤ a + 0 ∧ a + 0 < i + 2 at hy0
    change _ → i ≤ a + 2 ∧ a + 2 < i + 2 at hy2
    change _ → i ≤ a + 4 ∧ a + 4 < i + 2 at hy4
    rcases lt_or_ge j (a + 1) with hj1 | hj1
    · have := hy2 (.inr (by omega)); have := hy4 (.inr (by omega)); omega
    · rcases lt_or_ge j (a + 3) with hj2 | hj2
      · have := hy0 (.inl (by omega)); have := hy4 (.inr (by omega)); omega
      · have := hy0 (.inl (by omega)); have := hy2 (.inl (by omega)); omega
  have hw31_mem : w₃₁ ∈ burstBall y 3 1 ∩ burstBall z 3 1 := by
    rw [Finset.mem_inter, mem_burstBall_iff, mem_burstBall_iff]
    refine ⟨⟨a, by omega, ![0], ?_⟩, ⟨a + 2, by omega, ![1], ?_⟩⟩
    · exact burstEdit_append_mid (t := 3) u _ v _ 0 (by omega) ![0]
        (by ext k; fin_cases k <;> rw [burstEdit_def] <;> decide) (by omega)
    · exact burstEdit_append_mid (t := 3) u _ v _ 2 (by omega) ![1]
        (by ext k; fin_cases k <;> rw [burstEdit_def] <;> decide) (by omega)
  exact ⟨hdisj_xy, hw22_mem, isBurstCorrecting_pair_of_disjoint hdisj_xy,
    not_isBurstCorrecting_pair_of_mem hxy_ne hw22_mem,
    hdisj_yz, hw31_mem, isBurstCorrecting_pair_of_disjoint hdisj_yz,
    not_isBurstCorrecting_pair_of_mem hyz_ne hw31_mem⟩

private lemma append_empty_eq {m : ℕ} (w : Fin m → ZMod 2) :
    Fin.append (Fin.elim0 : Fin 0 → ZMod 2) (Fin.append w (Fin.elim0 : Fin 0 → ZMod 2)) ∘
      finCongr (by omega : m = 0 + (m + 0)) = w := by
  ext k; simp only [Function.comp_apply, finCongr_apply]
  exact append_mid_eq Fin.elim0 w Fin.elim0 _ k (by change k.1 = 0 + k.1; omega)

/-- Explicit length-5 witnesses separating `(3, 1)`-burst and `(2, 2)`-burst correcting codes. -/
theorem remark_nonEquiv_three_one_two_two :
    let x : Fin 5 → ZMod 2 := ![0, 0, 1, 0, 0]
    let y : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 1]
    let z : Fin 5 → ZMod 2 := ![0, 1, 0, 1, 0]
    Disjoint (burstBall x 3 1) (burstBall y 3 1) ∧
      (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ burstBall x 2 2 ∩ burstBall y 2 2 ∧
      IsBurstCorrecting ({x, y} : Set (Fin 5 → ZMod 2)) 3 1 ∧
      ¬ IsBurstCorrecting ({x, y} : Set (Fin 5 → ZMod 2)) 2 2 ∧
      Disjoint (burstBall y 2 2) (burstBall z 2 2) ∧
      (![0, 1, 1] : Fin 3 → ZMod 2) ∈ burstBall y 3 1 ∩ burstBall z 3 1 ∧
      IsBurstCorrecting ({y, z} : Set (Fin 5 → ZMod 2)) 2 2 ∧
      ¬ IsBurstCorrecting ({y, z} : Set (Fin 5 → ZMod 2)) 3 1 := by
  intro x y z
  have h := remark_nonEquiv_three_one_two_two_append
    (Fin.elim0 : Fin 0 → ZMod 2) (Fin.elim0 : Fin 0 → ZMod 2)
  dsimp only at h
  rw [show Fin.append (Fin.elim0 : Fin 0 → ZMod 2) (Fin.append x Fin.elim0) = x by simp,
    show Fin.append (Fin.elim0 : Fin 0 → ZMod 2) (Fin.append y Fin.elim0) = y by simp,
    show Fin.append (Fin.elim0 : Fin 0 → ZMod 2) (Fin.append z Fin.elim0) = z by simp,
    append_empty_eq (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2),
    append_empty_eq (![0, 1, 1] : Fin 3 → ZMod 2)] at h
  exact h

end Papers.arxiv_2201_10259
