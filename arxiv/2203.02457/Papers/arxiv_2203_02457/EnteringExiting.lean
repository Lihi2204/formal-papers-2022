module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02457.Defs

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise

/-!
# Entering/Exiting Partitions, Single-Step Shifts, and Floor/Ceiling Height Invariance

This module formalizes the first half of the entering/exiting partition theory for normal-play
$\mathrm{CUT}$ with cut-set $\mathcal{C} = \{1, 2c\}$ ($c \ge 2$) under standard Lean axioms:
periodicity and first-period classification of innumbers and outnumbers, single-step XOR-shift
lemmas for non-entering and non-exiting partitions, and partition floor/ceiling height invariance
and interpolation.

## Main declarations

- **Innumber and outnumber period/step characterization**:
  `isInnumber_iff_mem_firstPeriod`, `isOutnumber_iff_mem_firstPeriod`,
  `isInnumber_mul_twelve_add`, `isOutnumber_mul_twelve_add`,
  `not_isOutnumber_sub_one_of_not_isInnumber`, `not_isInnumber_add_one_of_not_isOutnumber`.
- **Recursive single-step partition shifts**:
  `exists_partition_nimVal_xor_one_of_not_entering_le`,
  `exists_partition_nimVal_xor_one_of_not_exiting_le`.
- **Floor/ceiling partitions and height invariance**:
  `isEnteringPartition_partFloor`, `isPartitionOf_partFloor`,
  `isExitingPartition_partCeil`, `isPartitionOf_partCeil`,
  `optionNimVal_eq_or_xor_one_of_partEquiv_le`,
  `optionNimVal_eq_or_xor_one_of_partEquiv_two_le`,
  `exists_partition_optionNimVal_eq_of_between_floor_ceil_le`,
  `exists_partition_optionNimVal_eq_of_between_floor_ceil_two_le`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`), Section 4 (Entering and exiting
  partitions):
  - Definition 6 & step properties: `isInnumber_iff_mem_firstPeriod`,
    `isOutnumber_iff_mem_firstPeriod`, `not_isOutnumber_sub_one_of_not_isInnumber`,
    `not_isInnumber_add_one_of_not_isOutnumber`.
  - Lemma 7: `exists_partition_nimVal_xor_one_of_not_entering_le`,
    `exists_partition_nimVal_xor_one_of_not_exiting_le`.
  - Definition 8 & Corollary 9:
    `isEnteringPartition_partFloor`, `isPartitionOf_partFloor`,
    `isExitingPartition_partCeil`, `isPartitionOf_partCeil`,
    `optionNimVal_eq_or_xor_one_of_partEquiv_le`,
    `optionNimVal_eq_or_xor_one_of_partEquiv_two_le`,
    `exists_partition_optionNimVal_eq_of_between_floor_ceil_le`,
    `exists_partition_optionNimVal_eq_of_between_floor_ceil_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Target Option Evaluation and Period/Step Characterization -/

private def targetOptVal (c : ℕ) (O : List ℕ) : ℕ :=
  (O.map (targetNimSeq c)).foldr (· ^^^ ·) 0

@[simp]
private lemma targetOptVal_nil (c : ℕ) : targetOptVal c [] = 0 := rfl

@[simp]
private lemma targetOptVal_cons (c h : ℕ) (O : List ℕ) :
    targetOptVal c (h :: O) = targetNimSeq c h ^^^ targetOptVal c O := rfl

@[simp]
private lemma targetOptVal_append (c : ℕ) (O₁ O₂ : List ℕ) :
    targetOptVal c (O₁ ++ O₂) = targetOptVal c O₁ ^^^ targetOptVal c O₂ := by
  induction O₁ with
  | nil => simp
  | cons a O₁ ih => simp only [List.cons_append, targetOptVal_cons, ih, Nat.xor_assoc]

private lemma targetOptVal_perm {c : ℕ} {O₁ O₂ : List ℕ} (hp : O₁.Perm O₂) :
    targetOptVal c O₁ = targetOptVal c O₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [targetOptVal_cons, ← Nat.xor_assoc, Nat.xor_comm (targetNimSeq c y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma optionNimVal_eq_targetOptVal_of_le {c N : ℕ} {O : List ℕ}
    (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (h1 : ∀ h ∈ O, 1 ≤ h) (hN : ∀ h ∈ O, h ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_congr_on fun x hx ↦ hG x (h1 x hx) (hN x hx)

private lemma optionNimVal_eq_targetOptVal_of_isPartitionOf {c n N p : ℕ} {O : List ℕ}
    (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_eq_targetOptVal_of_le hG (fun _ hh ↦ hO.one_le hh)
    fun _ hh ↦ le_trans (List.le_sum_of_mem hh) (hO.sum_eq ▸ hnN)

private lemma optionNimVal_eq_targetOptVal_of_isPartitionOf_two {c n N p : ℕ} {O : List ℕ}
    (hp : 2 ≤ p) (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n - 1 ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_eq_targetOptVal_of_le hG (fun _ hh ↦ hO.one_le hh)
    fun _ hh ↦ le_trans (Nat.le_sub_one_of_lt (hO.lt_of_mem hp hh)) hnN

private lemma optionNimVal_eq_targetOptVal_of_isPartitionOf_four {c n N p : ℕ} {O : List ℕ}
    (hp : 4 ≤ p) (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n - 3 ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_eq_targetOptVal_of_le hG (fun _ hh ↦ hO.one_le hh)
    fun _ hh ↦ by have hle := hO.le_of_mem hh; omega

/-- Periodicity of `IsInnumber c` with period `12 * c` on positive remainders. -/
theorem isInnumber_mul_twelve_add {c k r : ℕ} (hr : 1 ≤ r) :
    IsInnumber c (k * (12 * c) + r) ↔ IsInnumber c r := by
  simp only [isInnumber_iff, show 0 < k * (12 * c) + r by omega, show 0 < r by omega, true_and]
  rw [show k * (12 * c) + r = r + (k * 6) * (2 * c) by ring, Nat.add_mul_mod_self_right,
    show r + k * 6 * (2 * c) = r + k * (12 * c) by ring, Nat.add_mul_mod_self_right]

/-- Periodicity of `IsOutnumber c` with period `12 * c` on positive remainders. -/
theorem isOutnumber_mul_twelve_add {c k r : ℕ} (hr : 1 ≤ r) :
    IsOutnumber c (k * (12 * c) + r) ↔ IsOutnumber c r := by
  simp only [isOutnumber_iff, show 0 < k * (12 * c) + r by omega, show 0 < r by omega, true_and]
  rw [show k * (12 * c) + r = r + (k * 6) * (2 * c) by ring, Nat.add_mul_mod_self_right,
    show r + k * 6 * (2 * c) = r + k * (12 * c) by ring, Nat.add_mul_mod_self_right]

/-- Characterization of innumbers in the first period `[1, 12 * c]`. -/
theorem isInnumber_iff_mem_firstPeriod {c r : ℕ} (hc : 2 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c) :
    IsInnumber c r ↔
      r = 1 ∨ r = 2 * c + 1 ∨ r = 4 * c + 1 ∨ r = 4 * c + 2 ∨
        r = 6 * c + 1 ∨ r = 8 * c + 1 ∨ r = 10 * c + 1 := by
  simp only [isInnumber_iff, show 0 < r by omega, true_and]
  constructor
  · rintro (hmod | hmod)
    · obtain ⟨q, hq_eq⟩ : ∃ q, r / (2 * c) = q := ⟨_, rfl⟩
      have hq : q < 6 := by
        rw [← hq_eq]
        rcases eq_or_lt_of_le hr2 with rfl | hlt
        · rw [show 12 * c = 6 * (2 * c) by ring, Nat.mul_mod_left] at hmod; omega
        · rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      have hdiv := Nat.div_add_mod r (2 * c)
      rw [hq_eq, hmod] at hdiv
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hq_cases with hq0 | hq0 | hq0 | hq0 | hq0 | hq0 <;> rw [hq0] at hdiv <;> omega
    · rcases eq_or_lt_of_le hr2 with rfl | hlt
      · rw [Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact .inl (Nat.mod_eq_of_lt (by omega))
    · exact .inl (by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
    · exact .inl (by
        rw [show 4 * c + 1 = 2 * (2 * c) + 1 by ring, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega)])
    · exact .inr (Nat.mod_eq_of_lt (by omega))
    · exact .inl (by
        rw [show 6 * c + 1 = 3 * (2 * c) + 1 by ring, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega)])
    · exact .inl (by
        rw [show 8 * c + 1 = 4 * (2 * c) + 1 by ring, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega)])
    · exact .inl (by
        rw [show 10 * c + 1 = 5 * (2 * c) + 1 by ring, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega)])

/-- Characterization of outnumbers in the first period `[1, 12 * c]`. -/
theorem isOutnumber_iff_mem_firstPeriod {c r : ℕ} (hc : 2 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c) :
    IsOutnumber c r ↔
      r = 2 * c ∨ r = 4 * c ∨ r = 4 * c + 1 ∨ r = 6 * c ∨
        r = 8 * c ∨ r = 10 * c ∨ r = 12 * c := by
  simp only [isOutnumber_iff, show 0 < r by omega, true_and]
  constructor
  · rintro (hmod | hmod)
    · have hdvd : 2 * c ∣ r := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
        · simp at hq; omega
        · exact hpos
      have hq6 : q ≤ 6 := by nlinarith
      have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases eq_or_lt_of_le hr2 with rfl | hlt
      · rw [Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact .inl (Nat.mod_self _)
    · exact .inl (by rw [show 4 * c = 2 * (2 * c) by ring, Nat.mul_mod_left])
    · exact .inr (Nat.mod_eq_of_lt (by omega))
    · exact .inl (by rw [show 6 * c = 3 * (2 * c) by ring, Nat.mul_mod_left])
    · exact .inl (by rw [show 8 * c = 4 * (2 * c) by ring, Nat.mul_mod_left])
    · exact .inl (by rw [show 10 * c = 5 * (2 * c) by ring, Nat.mul_mod_left])
    · exact .inl (by rw [show 12 * c = 6 * (2 * c) by ring, Nat.mul_mod_left])

private lemma isInnumber_add_one_of_isOutnumber {c y : ℕ} (hc : 2 ≤ c) (hy : IsOutnumber c y) :
    IsInnumber c (y + 1) := by
  refine ⟨by omega, ?_⟩
  rcases hy.2 with hmod | hmod
  · left; rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · right; rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma not_isOutnumber_one {c : ℕ} (hc : 2 ≤ c) : ¬ IsOutnumber c 1 := by
  rintro ⟨_, h | h⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma not_isInnumber_twelve_mul {c : ℕ} (hc : 2 ≤ c) : ¬ IsInnumber c (12 * c) := by
  rintro ⟨_, h | h⟩
  · rw [show 12 * c = 6 * (2 * c) by ring, Nat.mul_mod_left] at h; omega
  · rw [Nat.mod_self] at h; omega

/-- If `h ≥ 1` is not an innumber (`2 ≤ c`), then `h ≥ 2`, `h - 1` is not an outnumber, and
`targetNimSeq c h = targetNimSeq c (h - 1) ^^^ 1`. -/
theorem not_isOutnumber_sub_one_of_not_isInnumber {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h)
    (hnot : ¬ IsInnumber c h) :
    2 ≤ h ∧ ¬ IsOutnumber c (h - 1) ∧ targetNimSeq c h = targetNimSeq c (h - 1) ^^^ 1 := by
  have hh2 : 2 ≤ h := by
    rcases eq_or_lt_of_le hh with rfl | hgt
    · exact (hnot (isInnumber_one hc)).elim
    · exact hgt
  have hnot_out : ¬ IsOutnumber c (h - 1) := by
    intro hout
    exact hnot (by simpa [Nat.sub_add_cancel hh] using isInnumber_add_one_of_isOutnumber hc hout)
  have hmod2 : (h - 1) % (2 * c) ≠ 0 :=
    fun hm ↦ hnot_out ⟨by omega, .inl hm⟩
  have hmod12 : (h - 1) % (12 * c) ≠ 4 * c + 1 :=
    fun hm ↦ hnot_out ⟨by omega, .inr hm⟩
  have hseq := targetNimSeq_succ_eq_xor_one hc hmod2 hmod12
  rw [Nat.sub_add_cancel hh] at hseq
  exact ⟨hh2, hnot_out, hseq⟩

/-- If `h ≥ 1` is not an outnumber (`2 ≤ c`), then `h + 1` is not an innumber and
`targetNimSeq c (h + 1) = targetNimSeq c h ^^^ 1`. -/
theorem not_isInnumber_add_one_of_not_isOutnumber {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h)
    (hnot : ¬ IsOutnumber c h) :
    ¬ IsInnumber c (h + 1) ∧ targetNimSeq c (h + 1) = targetNimSeq c h ^^^ 1 := by
  have hmod2 : h % (2 * c) ≠ 0 := fun hm ↦ hnot ⟨by omega, .inl hm⟩
  have hmod12 : h % (12 * c) ≠ 4 * c + 1 := fun hm ↦ hnot ⟨by omega, .inr hm⟩
  have hseq := targetNimSeq_succ_eq_xor_one hc hmod2 hmod12
  refine ⟨?_, hseq⟩
  intro hin
  let k := (h - 1) / (12 * c)
  let r := (h - 1) % (12 * c) + 1
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 12 * c := by have := Nat.mod_lt (h - 1) (show 0 < 12 * c by omega); omega
  have hh_eq : h = k * (12 * c) + r := by
    have hdiv := Nat.div_add_mod (h - 1) (12 * c)
    change (12 * c) * k + (r - 1) = h - 1 at hdiv
    rw [Nat.mul_comm] at hdiv; omega
  have hr_not_out : ¬ IsOutnumber c r := by
    rw [hh_eq] at hnot
    exact fun hout ↦ hnot ((isOutnumber_mul_twelve_add hr1).mpr hout)
  have hr_lt : r < 12 * c := by
    rcases eq_or_lt_of_le hr2 with heq | hlt
    · exact (hr_not_out (by
        rw [heq]; exact isOutnumber_two_mul (c := c) (a := 6) (by omega) (by decide))).elim
    · exact hlt
  have hr_in : IsInnumber c (r + 1) := by
    rw [hh_eq, Nat.add_assoc] at hin
    exact (isInnumber_mul_twelve_add (by omega)).mp hin
  rcases (isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mp hr_in with
    h0 | h0 | h0 | h0 | h0 | h0 | h0
  · omega
  · exact hr_not_out (by
      rw [show r = 2 * 1 * c by omega]
      exact isOutnumber_two_mul (c := c) (a := 1) (by omega) (by decide))
  · exact hr_not_out (by
      rw [show r = 2 * 2 * c by omega]
      exact isOutnumber_two_mul (c := c) (a := 2) (by omega) (by decide))
  · exact hr_not_out ⟨by omega, .inr (by
      rw [show r = 4 * c + 1 by omega, Nat.mod_eq_of_lt (by omega)])⟩
  · exact hr_not_out (by
      rw [show r = 2 * 3 * c by omega]
      exact isOutnumber_two_mul (c := c) (a := 3) (by omega) (by decide))
  · exact hr_not_out (by
      rw [show r = 2 * 4 * c by omega]
      exact isOutnumber_two_mul (c := c) (a := 4) (by omega) (by decide))
  · exact hr_not_out (by
      rw [show r = 2 * 5 * c by omega]
      exact isOutnumber_two_mul (c := c) (a := 5) (by omega) (by decide))

/-! ### 2. Lemma 7: Single-Step Shifts for Non-Entering and Non-Exiting Partitions -/

private lemma exists_partition_targetOptVal_xor_one_of_not_entering {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O (n + 1) p) (hnot : ¬ IsEnteringPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ targetOptVal c O = targetOptVal c O' ^^^ 1 := by
  simp only [isEnteringPartition_iff, not_forall] at hnot
  obtain ⟨h, hhO, hh_not⟩ := hnot
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hhO
  have hh1 : 1 ≤ h := hO.one_le (by simp)
  obtain ⟨hh2, _, hseq⟩ := not_isOutnumber_sub_one_of_not_isInnumber hc hh1 hh_not
  refine ⟨L₁ ++ (h - 1) :: L₂, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hlen := hO.length_eq
    simp only [List.length_append, List.length_cons] at hlen ⊢
    exact hlen
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · exact hO.one_le (by simp [hx1])
    · omega
    · exact hO.one_le (by simp [hx2])
  · have hsum := hO.sum_eq; simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
  · simp only [targetOptVal_append, targetOptVal_cons, hseq]; ac_rfl

private lemma exists_partition_targetOptVal_xor_one_of_not_exiting {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hnot : ¬ IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' (n + 1) p ∧ targetOptVal c O' = targetOptVal c O ^^^ 1 := by
  simp only [isExitingPartition_iff, not_forall] at hnot
  obtain ⟨h, hhO, hh_not⟩ := hnot
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hhO
  have hh1 : 1 ≤ h := hO.one_le (by simp)
  obtain ⟨_, hseq⟩ := not_isInnumber_add_one_of_not_isOutnumber hc hh1 hh_not
  refine ⟨L₁ ++ (h + 1) :: L₂, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hlen := hO.length_eq
    simp only [List.length_append, List.length_cons] at hlen ⊢
    exact hlen
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · exact hO.one_le (by simp [hx1])
    · omega
    · exact hO.one_le (by simp [hx2])
  · have hsum := hO.sum_eq; simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
  · simp only [targetOptVal_append, targetOptVal_cons, hseq]; ac_rfl

/-- For `2 ≤ c` and `2 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on
`[1, n]`, any non-entering `p`-part partition `O` of `n + 1` admits a `p`-part partition `O'` of
`n` with `optionNimVal {1, 2 * c} O = optionNimVal {1, 2 * c} O' ^^^ 1`. -/
theorem exists_partition_nimVal_xor_one_of_not_entering_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O (n + 1) p) (hnot : ¬ IsEnteringPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧
      optionNimVal {1, 2 * c} O = optionNimVal {1, 2 * c} O' ^^^ 1 := by
  obtain ⟨O', hO', heq⟩ := exists_partition_targetOptVal_xor_one_of_not_entering hc hO hnot
  refine ⟨O', hO', ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO' (by omega), heq]

/-- For `2 ≤ c` and `2 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on
`[1, n]`, any non-exiting `p`-part partition `O` of `n` admits a `p`-part partition `O'` of
`n + 1` with `optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O ^^^ 1`. -/
theorem exists_partition_nimVal_xor_one_of_not_exiting_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnot : ¬ IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' (n + 1) p ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O ^^^ 1 := by
  obtain ⟨O', hO', heq⟩ := exists_partition_targetOptVal_xor_one_of_not_exiting hc hO hnot
  refine ⟨O', hO', ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO' (by omega), heq]

/-! ### 3. Floor/Ceiling Partitions and Corollary 9 (`height calculation`) -/

private lemma innumber_mod_two_mul_eq_two_spec {c a : ℕ} (ha : IsInnumber c a)
    (hmod : a % (2 * c) = 2) :
    a % (12 * c) = 4 * c + 2 ∧ a = (a / (12 * c)) * (12 * c) + (4 * c + 2) := by
  rcases ha.2 with h1 | h1
  · omega
  · have hdiv := Nat.div_add_mod a (12 * c)
    rw [h1] at hdiv
    exact ⟨h1, by linarith⟩

private lemma isInnumber_sub_one_of_mod_two_mul_eq_two {c a : ℕ} (hc : 2 ≤ c) (ha : IsInnumber c a)
    (hmod : a % (2 * c) = 2) : IsInnumber c (a - 1) ∧ 1 ≤ a - 1 := by
  obtain ⟨_, haeq⟩ := innumber_mod_two_mul_eq_two_spec ha hmod
  let q := a / (12 * c)
  have hsub : a - 1 = q * (12 * c) + (4 * c + 1) := by dsimp only [q]; omega
  refine ⟨?_, by omega⟩
  rw [hsub]
  refine (isInnumber_mul_twelve_add (by omega)).mpr ?_
  exact (isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (.inr (.inr (.inl rfl)))

/-- The floor partition `partFloor c O` is an entering partition whenever `2 ≤ c` and
`IsPartitionOf O n p`. -/
theorem isEnteringPartition_partFloor {c n p : ℕ} {O : List ℕ} (hc : 2 ≤ c)
    (hO : IsPartitionOf O n p) : IsEnteringPartition c (partFloor c O) := by
  intro x hx
  have hin_map : ∀ y ∈ O.map (inFloor c), IsInnumber c y := by
    intro y hy
    obtain ⟨h, hhO, rfl⟩ := List.mem_map.mp hy
    exact (inFloor_spec hc (hO.one_le hhO)).1
  rw [partFloor_def] at hx
  cases hm : O.map (inFloor c) with
  | nil => rw [hm] at hx; simp at hx
  | cons a t =>
    cases t with
    | nil => rw [hm] at hx; exact hin_map x (by rw [hm]; exact hx)
    | cons b t2 =>
      cases t2 with
      | nil => rw [hm] at hx; exact hin_map x (by rw [hm]; exact hx)
      | cons d t3 =>
        cases t3 with
        | nil =>
          rw [hm] at hx
          dsimp only at hx
          split_ifs at hx with hmod
          · have ha : IsInnumber c a := hin_map a (by rw [hm]; simp)
            have hb : IsInnumber c b := hin_map b (by rw [hm]; simp)
            have hd : IsInnumber c d := hin_map d (by rw [hm]; simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact (isInnumber_sub_one_of_mod_two_mul_eq_two hc ha hmod.1).1
            · exact (isInnumber_sub_one_of_mod_two_mul_eq_two hc hb hmod.2.1).1
            · exact hd
          · exact hin_map x (by rw [hm]; exact hx)
        | cons e t4 => rw [hm] at hx; exact hin_map x (by rw [hm]; exact hx)

private lemma sum_map_inFloor_le {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) → (O.map (inFloor c)).sum ≤ O.sum
  | [], _ => by simp
  | a :: t, h1 => by
    simp only [List.map_cons, List.sum_cons]
    have ha := (inFloor_spec hc (h1 a List.mem_cons_self)).2.1
    have ht := sum_map_inFloor_le hc (fun x hx ↦ h1 x (List.mem_cons_of_mem a hx))
    omega

/-- `partFloor c O` is a `p`-part positive partition with sum at most `n`. -/
theorem isPartitionOf_partFloor {c n p : ℕ} {O : List ℕ} (hc : 2 ≤ c)
    (hO : IsPartitionOf O n p) :
    IsPartitionOf (partFloor c O) (partFloor c O).sum p ∧ (partFloor c O).sum ≤ n := by
  have hmap_len : (O.map (inFloor c)).length = p := by simp [hO.length_eq]
  have hmap_sum : (O.map (inFloor c)).sum ≤ n := by
    rw [← hO.sum_eq]; exact sum_map_inFloor_le hc hO.2.1
  have h1 : ∀ x ∈ partFloor c O, 1 ≤ x :=
    fun x hx ↦ (isEnteringPartition_partFloor hc hO x hx).1
  suffices hlen_sum : (partFloor c O).length = p ∧ (partFloor c O).sum ≤ n by
    exact ⟨⟨hlen_sum.1, h1, rfl⟩, hlen_sum.2⟩
  rw [partFloor_def]
  cases hm : O.map (inFloor c) with
  | nil => rw [hm] at hmap_len hmap_sum; exact ⟨hmap_len, hmap_sum⟩
  | cons a t =>
    cases t with
    | nil => rw [hm] at hmap_len hmap_sum; exact ⟨hmap_len, hmap_sum⟩
    | cons b t2 =>
      cases t2 with
      | nil => rw [hm] at hmap_len hmap_sum; exact ⟨hmap_len, hmap_sum⟩
      | cons d t3 =>
        cases t3 with
        | nil =>
          rw [hm] at hmap_len hmap_sum
          dsimp only
          split_ifs with hmod
          · simp only [List.length_cons, List.length_nil] at hmap_len ⊢
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hmap_sum ⊢
            exact ⟨hmap_len, by omega⟩
          · exact ⟨hmap_len, hmap_sum⟩
        | cons e t4 => rw [hm] at hmap_len hmap_sum; exact ⟨hmap_len, hmap_sum⟩

/-- The ceiling partition `partCeil c O` is an exiting partition whenever `2 ≤ c` and
`IsPartitionOf O n p`. -/
theorem isExitingPartition_partCeil {c n p : ℕ} {O : List ℕ} (hc : 2 ≤ c)
    (hO : IsPartitionOf O n p) : IsExitingPartition c (partCeil c O) := by
  intro x hx
  obtain ⟨h, hhO, rfl⟩ := List.mem_map.mp hx
  exact (outCeil_spec hc (hO.one_le hhO)).1

private lemma le_sum_map_outCeil {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) → O.sum ≤ (O.map (outCeil c)).sum
  | [], _ => by simp
  | a :: t, h1 => by
    simp only [List.map_cons, List.sum_cons]
    have ha := (outCeil_spec hc (h1 a List.mem_cons_self)).2.1
    have ht := le_sum_map_outCeil hc (fun x hx ↦ h1 x (List.mem_cons_of_mem a hx))
    omega

/-- `partCeil c O` is a `p`-part positive partition with sum at least `n`. -/
theorem isPartitionOf_partCeil {c n p : ℕ} {O : List ℕ} (hc : 2 ≤ c)
    (hO : IsPartitionOf O n p) :
    IsPartitionOf (partCeil c O) (partCeil c O).sum p ∧ n ≤ (partCeil c O).sum := by
  have h1 : ∀ x ∈ partCeil c O, 1 ≤ x :=
    fun x hx ↦ (isExitingPartition_partCeil hc hO x hx).1
  have hsum : n ≤ (partCeil c O).sum := by
    rw [← hO.sum_eq]; exact le_sum_map_outCeil hc hO.2.1
  exact ⟨⟨by simp [partCeil_def, hO.length_eq], h1, rfl⟩, hsum⟩

private lemma not_isOutnumber_between_inFloor_outCeil {c h y : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h)
    (hlo : inFloor c h ≤ y) (hhi : y < outCeil c h) : ¬ IsOutnumber c y := by
  intro hout
  by_cases hyh : y < h
  · have hin1 : IsInnumber c (y + 1) := isInnumber_add_one_of_isOutnumber hc hout
    have hle := (inFloor_spec hc hh).2.2 (y + 1) hin1 (by omega)
    omega
  · have hge := (outCeil_spec hc hh).2.2 y hout (by omega)
    omega

private lemma targetNimSeq_between_inFloor_outCeil {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    ∀ {d : ℕ}, inFloor c h + d ≤ outCeil c h →
      targetNimSeq c (inFloor c h + d) =
        if d % 2 = 0 then targetNimSeq c (inFloor c h) else targetNimSeq c (inFloor c h) ^^^ 1
  | 0, _ => by simp
  | d + 1, hle => by
    have ih := targetNimSeq_between_inFloor_outCeil hc hh (d := d) (by omega)
    have ha1 : 1 ≤ inFloor c h := (inFloor_spec hc hh).1.1
    have hnot : ¬ IsOutnumber c (inFloor c h + d) :=
      not_isOutnumber_between_inFloor_outCeil hc hh (by omega) (by omega)
    have hstep := (not_isInnumber_add_one_of_not_isOutnumber hc (by omega) hnot).2
    rw [show inFloor c h + (d + 1) = (inFloor c h + d) + 1 by omega, hstep, ih]
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · rw [show (d + 1) % 2 = 1 by omega, hd]; simp
    · rw [show (d + 1) % 2 = 0 by omega, hd]; simp

private lemma xor_parity_combine (a b d₁ d₂ : ℕ) :
    (if d₁ % 2 = 0 then a else a ^^^ 1) ^^^ (if d₂ % 2 = 0 then b else b ^^^ 1) =
      if (d₁ + d₂) % 2 = 0 then a ^^^ b else (a ^^^ b) ^^^ 1 := by
  rcases Nat.mod_two_eq_zero_or_one d₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one d₂ with h2 | h2 <;>
    simp only [h1, h2, show (d₁ + d₂) % 2 = (d₁ % 2 + d₂ % 2) % 2 from Nat.add_mod d₁ d₂ 2]
  · simp
  · simp; ac_rfl
  · simp; ac_rfl
  · simp only [Nat.one_ne_zero, ↓reduceIte]
    calc (a ^^^ 1) ^^^ (b ^^^ 1) = (a ^^^ b) ^^^ (1 ^^^ 1) := by ac_rfl
      _ = a ^^^ b := by simp

private lemma eight_mul_add_xor {k₁ k₂ a b : ℕ} (ha : a < 8) (hb : b < 8) :
    (8 * k₁ + a) ^^^ (8 * k₂ + b) = 8 * (k₁ ^^^ k₂) + (a ^^^ b) := by
  simpa [show (2 ^ 3 : ℕ) = 8 by decide, Nat.mul_comm 8] using
    mul_two_pow_add_xor (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) (t := 3) ha hb

private lemma eight_mul_add_xor_one {k a : ℕ} (ha : a < 8) :
    (8 * k + a) ^^^ 1 = 8 * k + (a ^^^ 1) := by
  simpa using eight_mul_add_xor (k₁ := k) (k₂ := 0) ha (by decide)

private lemma sum_le_of_forall₂_le :
    ∀ {A B : List ℕ}, List.Forall₂ (· ≤ ·) A B → A.sum ≤ B.sum
  | [], [], .nil => le_rfl
  | _ :: _, _ :: _, .cons hab htl => by
    simp only [List.sum_cons]; have := sum_le_of_forall₂_le htl; omega

private lemma forall₂_le_refl : ∀ L : List ℕ, List.Forall₂ (· ≤ ·) L L
  | [] => .nil
  | _ :: t => .cons le_rfl (forall₂_le_refl t)

private lemma forall₂_inFloor_le_outCeil {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
      List.Forall₂ (· ≤ ·) (O.map (inFloor c)) (O.map (outCeil c))
  | [], _ => .nil
  | a :: _, h1 =>
    .cons (le_trans (inFloor_spec hc (h1 a List.mem_cons_self)).2.1
        (outCeil_spec hc (h1 a List.mem_cons_self)).2.1)
      (forall₂_inFloor_le_outCeil hc (fun x hx ↦ h1 x (List.mem_cons_of_mem a hx)))

private lemma targetOptVal_between_inFloor_outCeil {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O M : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
      List.Forall₂ (· ≤ ·) (O.map (inFloor c)) M →
      List.Forall₂ (· ≤ ·) M (O.map (outCeil c)) →
      targetOptVal c M =
        if (M.sum - (O.map (inFloor c)).sum) % 2 = 0 then
          targetOptVal c (O.map (inFloor c))
        else targetOptVal c (O.map (inFloor c)) ^^^ 1
  | [], [], _, _, _ => by simp
  | h :: O, x :: M, h1, hlo, hhi => by
    have hh : 1 ≤ h := h1 h List.mem_cons_self
    have hO1 : ∀ y ∈ O, 1 ≤ y := fun y hy ↦ h1 y (List.mem_cons_of_mem h hy)
    have hlo' := List.forall₂_cons.mp hlo
    have hhi' := List.forall₂_cons.mp hhi
    have ih := targetOptVal_between_inFloor_outCeil hc hO1 hlo'.2 hhi'.2
    have hsum_le : (O.map (inFloor c)).sum ≤ M.sum := sum_le_of_forall₂_le hlo'.2
    have hx := targetNimSeq_between_inFloor_outCeil hc hh (d := x - inFloor c h) (by omega)
    rw [Nat.add_sub_cancel' hlo'.1] at hx
    simp only [List.map_cons, targetOptVal_cons, List.sum_cons, hx, ih]
    rw [show x + M.sum - (inFloor c h + (O.map (inFloor c)).sum) =
      (x - inFloor c h) + (M.sum - (O.map (inFloor c)).sum) by omega]
    exact xor_parity_combine _ _ _ _

private lemma targetOptVal_eq_map_inFloor {c : ℕ} (hc : 2 ≤ c) {O : List ℕ}
    (hO1 : ∀ h ∈ O, 1 ≤ h) :
    targetOptVal c O =
      if (O.sum - (O.map (inFloor c)).sum) % 2 = 0 then
        targetOptVal c (O.map (inFloor c))
      else targetOptVal c (O.map (inFloor c)) ^^^ 1 :=
  targetOptVal_between_inFloor_outCeil hc hO1
    (by induction O with
      | nil => simp
      | cons a t ih =>
        exact List.forall₂_cons.mpr ⟨(inFloor_spec hc (hO1 a List.mem_cons_self)).2.1,
          ih (fun x hx ↦ hO1 x (List.mem_cons_of_mem a hx))⟩)
    (by induction O with
      | nil => simp
      | cons a t ih =>
        exact List.forall₂_cons.mpr ⟨(outCeil_spec hc (hO1 a List.mem_cons_self)).2.1,
          ih (fun x hx ↦ hO1 x (List.mem_cons_of_mem a hx))⟩)

private lemma targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two {c a : ℕ} (hc : 2 ≤ c)
    (ha : IsInnumber c a) (hmod : a % (2 * c) = 2) :
    targetNimSeq c a = targetNimSeq c (a - 1) ^^^ 5 := by
  have hc1 : 1 ≤ c := by omega
  obtain ⟨_, haeq⟩ := innumber_mod_two_mul_eq_two_spec ha hmod
  let q := a / (12 * c)
  have h1 : a = q * (12 * c) + (4 * c + 2) := haeq
  have h2 : a - 1 = q * (12 * c) + (4 * c + 1) := by omega
  rw [h2, h1, targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_row2_pos hc1 le_rfl (by omega),
    targetNimSeq_four_mul_add_one hc1]
  have h52 : 5 - 1 % 2 = 4 := by decide
  have h45 : (4 : ℕ) = 1 ^^^ 5 := by decide
  rw [h52, h45]
  simpa using (eight_mul_add_xor (k₁ := q) (k₂ := 0) (a := 1) (b := 5) (by decide)
    (by decide)).symm

private lemma targetOptVal_triple_sub_one {c a b d : ℕ} (hc : 2 ≤ c)
    (ha : IsInnumber c a) (hb : IsInnumber c b)
    (hma : a % (2 * c) = 2) (hmb : b % (2 * c) = 2) :
    targetOptVal c [a - 1, b - 1, d] = targetOptVal c [a, b, d] := by
  simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
  rw [targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc ha hma,
    targetNimSeq_eq_sub_one_of_mod_two_mul_eq_two hc hb hmb]
  calc
    targetNimSeq c (a - 1) ^^^ (targetNimSeq c (b - 1) ^^^ targetNimSeq c d)
        = (targetNimSeq c (a - 1) ^^^ (targetNimSeq c (b - 1) ^^^ targetNimSeq c d)) ^^^
          (5 ^^^ 5) := by simp
    _ = (targetNimSeq c (a - 1) ^^^ 5) ^^^ ((targetNimSeq c (b - 1) ^^^ 5) ^^^ targetNimSeq c d) :=
        by ac_rfl

private lemma targetOptVal_partFloor_eq {c : ℕ} (hc : 2 ≤ c) {O : List ℕ}
    (hO1 : ∀ h ∈ O, 1 ≤ h) :
    targetOptVal c (partFloor c O) = targetOptVal c (O.map (inFloor c)) ∧
      (partFloor c O).sum ≤ (O.map (inFloor c)).sum ∧
      (partFloor c O).sum % 2 = (O.map (inFloor c)).sum % 2 := by
  have hin_map : ∀ y ∈ O.map (inFloor c), IsInnumber c y := by
    intro y hy; obtain ⟨h, hhO, rfl⟩ := List.mem_map.mp hy
    exact (inFloor_spec hc (hO1 h hhO)).1
  rw [partFloor_def]
  cases hm : O.map (inFloor c) with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t2 =>
      cases t2 with
      | nil => simp
      | cons d t3 =>
        cases t3 with
        | nil =>
          dsimp only
          split_ifs with hmod
          · have ha : IsInnumber c a := hin_map a (by rw [hm]; simp)
            have hb : IsInnumber c b := hin_map b (by rw [hm]; simp)
            have hsub_a := (isInnumber_sub_one_of_mod_two_mul_eq_two hc ha hmod.1).2
            have hsub_b := (isInnumber_sub_one_of_mod_two_mul_eq_two hc hb hmod.2.1).2
            refine ⟨targetOptVal_triple_sub_one hc ha hb hmod.1 hmod.2.1, ?_, ?_⟩
            · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega
            · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
              have hplus : a + (b + d) = (a - 1 + (b - 1 + d)) + 2 := by omega
              rw [hplus, Nat.add_mod_right]
          · exact ⟨rfl, le_rfl, rfl⟩
        | cons e t4 => exact ⟨rfl, le_rfl, rfl⟩

private lemma targetOptVal_eq_partFloor {c : ℕ} (hc : 2 ≤ c) {O : List ℕ}
    (hO1 : ∀ h ∈ O, 1 ≤ h) :
    targetOptVal c O =
      if (O.sum - (partFloor c O).sum) % 2 = 0 then targetOptVal c (partFloor c O)
      else targetOptVal c (partFloor c O) ^^^ 1 := by
  have heq := targetOptVal_eq_map_inFloor hc hO1
  obtain ⟨hval, hsum_le, hpar⟩ := targetOptVal_partFloor_eq hc hO1
  have hsum_O : (O.map (inFloor c)).sum ≤ O.sum := sum_map_inFloor_le hc hO1
  rw [heq, hval]
  have hpar_sub : (O.sum - (O.map (inFloor c)).sum) % 2 = (O.sum - (partFloor c O).sum) % 2 := by
    omega
  rw [hpar_sub]

/-- For `2 ≤ c`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on `[1, max n n']`,
any `p`-part partition `O` of `n` and `p'`-part partition `O'` of `n'` satisfying
`PartEquiv c O O'` satisfy `p = p'` and `optionNimVal {1, 2 * c} O = optionNimVal {1, 2 * c} O'`
when `n % 2 = n' % 2`, or `optionNimVal {1, 2 * c} O' ^^^ 1` otherwise. -/
theorem optionNimVal_eq_or_xor_one_of_partEquiv_le {c n n' p p' : ℕ} {O O' : List ℕ}
    (hc : 2 ≤ c)
    (hG : ∀ m, 1 ≤ m → m ≤ max n n' → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hO' : IsPartitionOf O' n' p') (heqv : PartEquiv c O O') :
    p = p' ∧ optionNimVal {1, 2 * c} O =
      if n % 2 = n' % 2 then optionNimVal {1, 2 * c} O' else optionNimVal {1, 2 * c} O' ^^^ 1 := by
  have hp_eq : p = p' := by
    have h1 := (isPartitionOf_partFloor hc hO).1.length_eq
    have h2 := (isPartitionOf_partFloor hc hO').1.length_eq
    rw [heqv] at h1; exact h1.symm.trans h2
  refine ⟨hp_eq, ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf hG hO (le_max_left n n'),
    optionNimVal_eq_targetOptVal_of_isPartitionOf hG hO' (le_max_right n n'),
    targetOptVal_eq_partFloor hc hO.2.1, targetOptVal_eq_partFloor hc hO'.2.1]
  have hfl_sum := (isPartitionOf_partFloor hc hO).2
  have hfl'_sum := (isPartitionOf_partFloor hc hO').2
  rw [hO.sum_eq, hO'.sum_eq]
  rw [heqv] at hfl_sum ⊢
  let S := (partFloor c O').sum
  let V := targetOptVal c (partFloor c O')
  have hSn : S ≤ n := hfl_sum
  have hSn' : S ≤ n' := hfl'_sum
  change (if (n - S) % 2 = 0 then V else V ^^^ 1) =
    if n % 2 = n' % 2 then (if (n' - S) % 2 = 0 then V else V ^^^ 1)
    else (if (n' - S) % 2 = 0 then V else V ^^^ 1) ^^^ 1
  by_cases hpar : n % 2 = n' % 2
  · simp only [hpar, ↓reduceIte]
    rw [show (n - S) % 2 = (n' - S) % 2 by omega]
  · simp only [hpar, ↓reduceIte]
    by_cases h0 : (n' - S) % 2 = 0
    · have h1 : (n - S) % 2 ≠ 0 := by omega
      simp [h0, h1]
    · have h1 : (n - S) % 2 = 0 := by omega
      simp [h0, h1]

/-- For `2 ≤ c` and `2 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on
`[1, max n n' - 1]`, any `p`-part partition `O` of `n` and `p'`-part partition `O'` of `n'`
satisfying `PartEquiv c O O'` satisfy `p = p'` and
`optionNimVal {1, 2 * c} O = optionNimVal {1, 2 * c} O'` when `n % 2 = n' % 2`, or
`optionNimVal {1, 2 * c} O' ^^^ 1` otherwise. -/
theorem optionNimVal_eq_or_xor_one_of_partEquiv_two_le {c n n' p p' : ℕ} {O O' : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ max n n' - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hO' : IsPartitionOf O' n' p') (heqv : PartEquiv c O O') :
    p = p' ∧ optionNimVal {1, 2 * c} O =
      if n % 2 = n' % 2 then optionNimVal {1, 2 * c} O' else optionNimVal {1, 2 * c} O' ^^^ 1 := by
  have hp_eq : p = p' := by
    have h1 := (isPartitionOf_partFloor hc hO).1.length_eq
    have h2 := (isPartitionOf_partFloor hc hO').1.length_eq
    rw [heqv] at h1; exact h1.symm.trans h2
  refine ⟨hp_eq, ?_⟩
  have hp' : 2 ≤ p' := hp_eq ▸ hp
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp' hG hO' (by omega),
    targetOptVal_eq_partFloor hc hO.2.1, targetOptVal_eq_partFloor hc hO'.2.1]
  have hfl_sum := (isPartitionOf_partFloor hc hO).2
  have hfl'_sum := (isPartitionOf_partFloor hc hO').2
  rw [hO.sum_eq, hO'.sum_eq]
  rw [heqv] at hfl_sum ⊢
  let S := (partFloor c O').sum
  let V := targetOptVal c (partFloor c O')
  have hSn : S ≤ n := hfl_sum
  have hSn' : S ≤ n' := hfl'_sum
  change (if (n - S) % 2 = 0 then V else V ^^^ 1) =
    if n % 2 = n' % 2 then (if (n' - S) % 2 = 0 then V else V ^^^ 1)
    else (if (n' - S) % 2 = 0 then V else V ^^^ 1) ^^^ 1
  by_cases hpar : n % 2 = n' % 2
  · simp only [hpar, ↓reduceIte]
    rw [show (n - S) % 2 = (n' - S) % 2 by omega]
  · simp only [hpar, ↓reduceIte]
    by_cases h0 : (n' - S) % 2 = 0
    · have h1 : (n - S) % 2 ≠ 0 := by omega
      simp [h0, h1]
    · have h1 : (n - S) % 2 = 0 := by omega
      simp [h0, h1]

private lemma exists_list_between_sum_eq :
    ∀ {L₁ L₂ : List ℕ} {m : ℕ}, List.Forall₂ (· ≤ ·) L₁ L₂ → L₁.sum ≤ m → m ≤ L₂.sum →
      ∃ M : List ℕ, List.Forall₂ (· ≤ ·) L₁ M ∧ List.Forall₂ (· ≤ ·) M L₂ ∧ M.sum = m
  | [], [], 0, .nil, _, _ => ⟨[], .nil, .nil, rfl⟩
  | [], [], m + 1, .nil, _, hhi => by simp at hhi
  | a :: t₁, b :: t₂, m, .cons hab htl, hlo, hhi => by
    simp only [List.sum_cons] at hlo hhi
    by_cases hm : m ≤ b + t₁.sum
    · exact ⟨(m - t₁.sum) :: t₁, .cons (by omega) (forall₂_le_refl t₁),
        .cons (by omega) htl, by simp; omega⟩
    · obtain ⟨M', hM'1, hM'2, hM'sum⟩ :=
        exists_list_between_sum_eq (m := m - b) htl (by omega) (by omega)
      exact ⟨b :: M', .cons hab hM'1, .cons le_rfl hM'2, by simp [hM'sum]; omega⟩

private lemma forall₂_ge_one_of_le :
    ∀ {A M : List ℕ}, (∀ y ∈ A, 1 ≤ y) → List.Forall₂ (· ≤ ·) A M → ∀ x ∈ M, 1 ≤ x
  | [], [], _, .nil, _, hx => by simp at hx
  | a :: A, x :: M, h1, .cons hax htl, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · have := h1 a List.mem_cons_self; omega
    · exact forall₂_ge_one_of_le (fun y hy ↦ h1 y (List.mem_cons_of_mem a hy)) htl z hz'

private lemma exists_partition_targetOptVal_eq_of_between_floor_ceil {c n n' p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hlo : (partFloor c O).sum ≤ n')
    (hhi : n' ≤ (partCeil c O).sum) (hpar : n' % 2 = n % 2) :
    ∃ O', IsPartitionOf O' n' p ∧ targetOptVal c O' = targetOptVal c O := by
  by_cases hmap : (O.map (inFloor c)).sum ≤ n'
  · have hfl_le_cl := forall₂_inFloor_le_outCeil hc hO.2.1
    obtain ⟨M, hM1, hM2, hMsum⟩ := exists_list_between_sum_eq hfl_le_cl hmap hhi
    have hMlen : M.length = p := by rw [← hM1.length_eq, List.length_map, hO.length_eq]
    have hM_one : ∀ x ∈ M, 1 ≤ x := by
      refine forall₂_ge_one_of_le (fun y hy ↦ ?_) hM1
      obtain ⟨h, hhO, rfl⟩ := List.mem_map.mp hy
      exact (inFloor_spec hc (hO.one_le hhO)).1.1
    refine ⟨M, ⟨hMlen, hM_one, hMsum⟩, ?_⟩
    rw [targetOptVal_between_inFloor_outCeil hc hO.2.1 hM1 hM2,
      targetOptVal_eq_map_inFloor hc hO.2.1, hMsum, hO.sum_eq]
    have hsum_le : (O.map (inFloor c)).sum ≤ n := by
      rw [← hO.sum_eq]; exact sum_map_inFloor_le hc hO.2.1
    rw [show (n' - (O.map (inFloor c)).sum) % 2 = (n - (O.map (inFloor c)).sum) % 2 by omega]
  · have hlt : n' < (O.map (inFloor c)).sum := Nat.lt_of_not_ge hmap
    have hin_map : ∀ y ∈ O.map (inFloor c), IsInnumber c y := by
      intro y hy; obtain ⟨h, hhO, rfl⟩ := List.mem_map.mp hy
      exact (inFloor_spec hc (hO.one_le hhO)).1
    have hmap_len : (O.map (inFloor c)).length = p := by simp [hO.length_eq]
    have hmap_sum_le : (O.map (inFloor c)).sum ≤ n := by
      rw [← hO.sum_eq]; exact sum_map_inFloor_le hc hO.2.1
    have hO_eq_fl := targetOptVal_eq_map_inFloor hc hO.2.1
    rw [hO.sum_eq] at hO_eq_fl
    rw [partFloor_def] at hlo
    cases hm : O.map (inFloor c) with
    | nil => rw [hm] at hlo hlt; simp at hlo hlt
    | cons a t =>
      cases t with
      | nil => rw [hm] at hlo hlt; simp at hlo hlt; omega
      | cons b t2 =>
        cases t2 with
        | nil => rw [hm] at hlo hlt; simp at hlo hlt; omega
        | cons d t3 =>
          cases t3 with
          | cons e t4 => rw [hm] at hlo hlt; simp at hlo hlt; omega
          | nil =>
            rw [hm] at hlo hlt hmap_len hmap_sum_le hO_eq_fl
            dsimp only at hlo
            split_ifs at hlo with hmod
            · have ha : IsInnumber c a := hin_map a (by rw [hm]; simp)
              have hb : IsInnumber c b := hin_map b (by rw [hm]; simp)
              have hd : IsInnumber c d := hin_map d (by rw [hm]; simp)
              have ha_spec := innumber_mod_two_mul_eq_two_spec ha hmod.1
              have hb_spec := innumber_mod_two_mul_eq_two_spec hb hmod.2.1
              have hd_spec := innumber_mod_two_mul_eq_two_spec hd hmod.2.2
              simp only [List.length_cons, List.length_nil] at hmap_len
              simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hlo hlt hmap_sum_le hO_eq_fl
              have hp3 : p = 3 := hmap_len.symm
              rcases (by omega : n' = a - 1 + (b - 1 + d) ∨ n' = a + b + d - 1) with hn' | hn'
              · refine ⟨[a - 1, b - 1, d], ⟨by simp [hp3], ?_, by simp; omega⟩, ?_⟩
                · intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl <;> omega
                · have hpar0 : (n - (a + (b + d))) % 2 = 0 := by omega
                  rw [hO_eq_fl]; simp only [hpar0, ↓reduceIte]
                  exact targetOptVal_triple_sub_one hc ha hb hmod.1 hmod.2.1
              · refine ⟨[a + 1, b - 1, d - 1], ⟨by simp [hp3], ?_, by simp; omega⟩, ?_⟩
                · intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl <;> omega
                · have hpar1 : (n - (a + (b + d))) % 2 ≠ 0 := by omega
                  rw [hO_eq_fl]; simp only [hpar1, ↓reduceIte]
                  have hc1 : 1 ≤ c := by omega
                  let q₁ := a / (12 * c)
                  let q₂ := b / (12 * c)
                  let q₃ := d / (12 * c)
                  have ha1 : a + 1 = q₁ * (12 * c) + (4 * c + 3) := by dsimp only [q₁]; omega
                  have hb1 : b - 1 = q₂ * (12 * c) + (4 * c + 1) := by dsimp only [q₂]; omega
                  have hd1 : d - 1 = q₃ * (12 * c) + (4 * c + 1) := by dsimp only [q₃]; omega
                  have ha0 : a = q₁ * (12 * c) + (4 * c + 2) := ha_spec.2
                  have hb0 : b = q₂ * (12 * c) + (4 * c + 2) := hb_spec.2
                  have hd0 : d = q₃ * (12 * c) + (4 * c + 2) := hd_spec.2
                  simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
                  rw [ha1, hb1, hd1, ha0, hb0, hd0]
                  rw [targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
                    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
                    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
                    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
                    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
                    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega)]
                  rw [targetNimSeq_row2_pos hc1 (j := 2) (by decide) (by omega),
                    targetNimSeq_four_mul_add_one hc1,
                    targetNimSeq_row2_pos hc1 (j := 1) le_rfl (by omega)]
                  have h52 : 5 - 2 % 2 = 5 := by decide
                  have h51 : 5 - 1 % 2 = 4 := by decide
                  rw [h52, h51]
                  rw [eight_mul_add_xor (k₁ := q₂) (k₂ := q₃) (by decide) (by decide),
                    eight_mul_add_xor (k₁ := q₁) (k₂ := q₂ ^^^ q₃) (by decide) (by decide),
                    eight_mul_add_xor (k₁ := q₂) (k₂ := q₃) (by decide) (by decide),
                    eight_mul_add_xor (k₁ := q₁) (k₂ := q₂ ^^^ q₃) (by decide) (by decide),
                    eight_mul_add_xor_one (k := q₁ ^^^ (q₂ ^^^ q₃)) (by decide)]
                  rfl
            · omega

/-- For `2 ≤ c`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on `[1, max n n']`,
any `p`-part partition `O` of `n` and any `n'` satisfying `(partFloor c O).sum ≤ n'`,
`n' ≤ (partCeil c O).sum`, and `n' % 2 = n % 2` admit a `p`-part partition `O'` of `n'` with
`optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O`. -/
theorem exists_partition_optionNimVal_eq_of_between_floor_ceil_le {c n n' p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c)
    (hG : ∀ m, 1 ≤ m → m ≤ max n n' → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hlo : (partFloor c O).sum ≤ n')
    (hhi : n' ≤ (partCeil c O).sum) (hpar : n' % 2 = n % 2) :
    ∃ O', IsPartitionOf O' n' p ∧ optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O := by
  obtain ⟨O', hO', heq⟩ :=
    exists_partition_targetOptVal_eq_of_between_floor_ceil hc hO hlo hhi hpar
  refine ⟨O', hO', ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf hG hO (le_max_left n n'),
    optionNimVal_eq_targetOptVal_of_isPartitionOf hG hO' (le_max_right n n'), heq]

/-- For `2 ≤ c` and `2 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` on
`[1, max n n' - 1]`, any `p`-part partition `O` of `n` and any `n'` satisfying
`(partFloor c O).sum ≤ n'`, `n' ≤ (partCeil c O).sum`, and `n' % 2 = n % 2` admit a `p`-part
partition `O'` of `n'` with `optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O`. -/
theorem exists_partition_optionNimVal_eq_of_between_floor_ceil_two_le {c n n' p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ max n n' - 1 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hlo : (partFloor c O).sum ≤ n')
    (hhi : n' ≤ (partCeil c O).sum) (hpar : n' % 2 = n % 2) :
    ∃ O', IsPartitionOf O' n' p ∧ optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O := by
  obtain ⟨O', hO', heq⟩ :=
    exists_partition_targetOptVal_eq_of_between_floor_ceil hc hO hlo hhi hpar
  refine ⟨O', hO', ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_two hp hG hO' (by omega), heq]

end Papers.arxiv_2203_02457
