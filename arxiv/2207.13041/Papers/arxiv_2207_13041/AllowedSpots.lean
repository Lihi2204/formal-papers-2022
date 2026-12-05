module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Papers.arxiv_2207_13041.Outcome

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Allowed Preference Sets, the Fiber Upper Bound, and Pattern Containment Obstructions

This module formalizes the classical vs. MVP comparison on $(1, 1, 1, 1)$ from Section 1 and the
first half of Section 3 of `arXiv:2207.13041`: candidate car sets $\mathcal{C}_j(\pi)$, allowed
spot sets $\Omega_j(\pi)$, the upper bound $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| \le
\prod_{j=1}^n |\Omega_j(\pi)|$, preference independence, pattern-avoidance bridges, strictness of
the upper bound when $\pi$ contains $321$ or $3412$, and trivial-preference persistence.

## Main declarations

- `Papers.arxiv_2207_13041.allZeros4`, `Papers.arxiv_2207_13041.allZeros4Perm`,
  `Papers.arxiv_2207_13041.classicalStreet_allZeros4_final`,
  `Papers.arxiv_2207_13041.mvpOutcome_allZeros4`: classical vs. MVP outcomes on $(1, 1, 1, 1)$.
- `Papers.arxiv_2207_13041.candidateCars`, `Papers.arxiv_2207_13041.allowedSpots`,
  `Papers.arxiv_2207_13041.allowedPrefs`,
  `Papers.arxiv_2207_13041.card_mvpFiber_le_prod_card_allowedSpots`,
  `Papers.arxiv_2207_13041.AchievesPreferenceIndependence`: sets $\mathcal{C}_j(\pi)$,
  $\Omega_j(\pi)$, product preference set, fiber upper bound, and preference independence.
- `Papers.arxiv_2207_13041.isOrderIsomorphic_iff_lt_imp_le_iff`,
  `Papers.arxiv_2207_13041.containsPattern_ofTuple_iff`,
  `Papers.arxiv_2207_13041.card_mvpFiber_lt_of_contains_perm321_or_perm3412`,
  `Papers.arxiv_2207_13041.card_mvpFiber_example361Perm`,
  `Papers.arxiv_2207_13041.mvpStreet_final_eq_of_mem_allowedPrefs_of_pref_eq`: pattern bridges,
  strictness under $321$ or $3412$ containment, exact size $13$ for $(1,4,6,5,2,3)$, and
  trivial-preference persistence.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Section 1 (lines 117, 135, 155): `classicalStreet_allZeros4_final`, `mvpOutcome_allZeros4`,
    `not_isMVPOutcome_allZeros4_revPerm`.
  - `\label{def:cars}`, and example (lines 312–346): `candidateCars`,
    `allowedSpots`, `example31Perm`.
  - `\label{thm:upper bound}` and preference independence (lines 349–364): `allowedPrefs`,
    `card_mvpFiber_le_prod_card_allowedSpots`, `AchievesPreferenceIndependence`, `example361Perm`,
    `card_mvpFiber_example361Perm`.
  - Pattern definitions, and `\label{trivial pref}` (lines 372–439):
    `isOrderIsomorphic_iff_lt_imp_le_iff`, `example33Perm`,
    `card_mvpFiber_lt_of_contains_perm321_or_perm3412`,
    `mvpStreet_final_eq_of_mem_allowedPrefs_of_pref_eq`.

## Formalization Notes

- Line 155 writes $\mathcal{O}_{\mathrm{MVP}_4}((1,1,1,1)) = (4,3,2,1)$, whereas line 135 computes
  $(4,1,2,3)$ (`mvpOutcome_allZeros4`, `not_isMVPOutcome_allZeros4_revPerm`).
- Lines 337–346 write $\mathcal{C}_2(\pi) = \{3,4,5,2\}$ and $\Omega_2(\pi) = \{1,2,4,5\}$ for
  $\pi = 341526$ while tracking car $2$ at spot $j = 5$ ($\pi_5 = 2$); at $j = 2$ ($\pi_2 = 4$) one
  has $\mathcal{C}_2(\pi) = \{4\}$ and $\Omega_2(\pi) = \{2\}$, whereas at $j = 5$ one obtains
  $\mathcal{C}_5(\pi) = \{2,3,4,5\}$ and $\Omega_5(\pi) = \{1,2,4,5\}$.
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Classical vs. MVP outcome comparison on `(1, 1, 1, 1)` -/

/-- The length-4 preference vector `(0, 0, 0, 0)` (representing 1-indexed `(1, 1, 1, 1)`), in
which all four cars prefer the first spot. -/
def allZeros4 : Fin 4 → Fin 4 := fun _ ↦ 0

/-- Unfolding formula for `allZeros4`. -/
theorem allZeros4_def : allZeros4 = fun _ : Fin 4 ↦ (0 : Fin 4) := by rfl

@[simp] theorem allZeros4_apply (i : Fin 4) : allZeros4 i = 0 := by rfl

private theorem classicalStep_eq_update {n : ℕ} {street : Fin n → Option (Fin n)}
    {c p k : Fin n} (h : firstEmptyGe street p = some k) :
    classicalStep street c p = Function.update street k (some c) := by
  rw [classicalStep_def, h]

private theorem classicalStreet_allZeros4_step :
    ∀ t ≤ 4, ∀ j : Fin 4,
      classicalStreet allZeros4 t j = if j.1 < t then some j else none
  | 0, _, j => by simp
  | t + 1, ht, j => by
    have hlt : t < 4 := Nat.lt_of_succ_le ht
    have ih := classicalStreet_allZeros4_step t hlt.le
    have hge : firstEmptyGe (classicalStreet allZeros4 t) 0 = some ⟨t, hlt⟩ := by
      rw [firstEmptyGe_eq_some_iff]
      refine ⟨Fin.zero_le _, by simp [ih ⟨t, hlt⟩], fun k _ hkt ↦ ?_⟩
      have hkt_val : k.1 < t := Fin.lt_def.mp hkt
      simp [ih k, hkt_val]
    rw [classicalStreet_succ_of_lt allZeros4 hlt, allZeros4_apply, classicalStep_eq_update hge]
    by_cases hjt : j = ⟨t, hlt⟩
    · subst hjt; simp
    · rw [Function.update_of_ne hjt, ih j]
      have hne_val : j.1 ≠ t := Fin.val_ne_of_ne hjt
      have hiff : (j.1 < t) ↔ (j.1 < t + 1) := by omega
      simp [hiff]

/-- Under the classical parking rule on `allZeros4`, car `j` parks in spot `j` for every
`j : Fin 4` (giving classical outcome `(1, 2, 3, 4)`). -/
theorem classicalStreet_allZeros4_final (j : Fin 4) :
    classicalStreet allZeros4 4 j = some j := by
  simp [classicalStreet_allZeros4_step 4 le_rfl j, j.isLt]

/-- `allZeros4` allows all four cars to park under the classical parking rule. -/
theorem isClassicalParking_allZeros4 : IsClassicalParking allZeros4 :=
  (isClassicalParking_iff_forall_isSome allZeros4).mpr fun j ↦ by
    simp [classicalStreet_allZeros4_final j]

/-- The permutation `(3, 0, 1, 2)` on `Fin 4` (representing 1-indexed `(4, 1, 2, 3)`). -/
def allZeros4Perm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `allZeros4Perm` on elements. -/
theorem allZeros4Perm_def : (allZeros4Perm : Fin 4 → Fin 4) = ![3, 0, 1, 2] := by rfl

@[simp] theorem allZeros4Perm_apply (i : Fin 4) :
    allZeros4Perm i = (![3, 0, 1, 2] : Fin 4 → Fin 4) i := by rfl

/-- Under the MVP parking rule on `allZeros4`, the final street configuration is `allZeros4Perm`
(1-indexed `(4, 1, 2, 3)`). -/
theorem isMVPOutcome_allZeros4 : IsMVPOutcome allZeros4 allZeros4Perm := by
  have hs1 : ∀ j : Fin 4, mvpStreet allZeros4 1 j = (![some 0, none, none, none] : _ → _) j := by
    intro j
    rw [mvpStreet_succ_of_lt allZeros4 (by decide : 0 < 4), allZeros4_apply,
      mvpStep_of_eq_none (mvpStreet_zero allZeros4 0)]
    fin_cases j <;> simp
  have hs2 : ∀ j : Fin 4,
      mvpStreet allZeros4 2 j = (![some 1, some 0, none, none] : _ → _) j := by
    have hgt1 : firstEmptyGt (mvpStreet allZeros4 1) 0 = some 1 :=
      firstEmptyGt_eq_some_iff.mpr ⟨by decide, hs1 1, fun k h0k hk1 ↦ by
        fin_cases k <;> simp at h0k hk1⟩
    intro j
    rw [mvpStreet_succ_of_lt allZeros4 (by decide : 1 < 4), allZeros4_apply,
      mvpStep_of_eq_some_of_eq_some (hs1 0) hgt1]
    fin_cases j <;> simp [hs1]
  have hs3 : ∀ j : Fin 4,
      mvpStreet allZeros4 3 j = (![some 2, some 0, some 1, none] : _ → _) j := by
    have hgt2 : firstEmptyGt (mvpStreet allZeros4 2) 0 = some 2 :=
      firstEmptyGt_eq_some_iff.mpr ⟨by decide, hs2 2, fun k h0k hk2 ↦ by
        fin_cases k <;> simp [hs2] at h0k hk2 ⊢⟩
    intro j
    rw [mvpStreet_succ_of_lt allZeros4 (by decide : 2 < 4), allZeros4_apply,
      mvpStep_of_eq_some_of_eq_some (hs2 0) hgt2]
    fin_cases j <;> simp [hs2]
  have hs4 : ∀ j : Fin 4,
      mvpStreet allZeros4 4 j = (![some 3, some 0, some 1, some 2] : _ → _) j := by
    have hgt3 : firstEmptyGt (mvpStreet allZeros4 3) 0 = some 3 :=
      firstEmptyGt_eq_some_iff.mpr ⟨by decide, hs3 3, fun k h0k hk3 ↦ by
        fin_cases k <;> simp [hs3] at h0k hk3 ⊢⟩
    intro j
    rw [mvpStreet_succ_of_lt allZeros4 (by decide : 3 < 4), allZeros4_apply,
      mvpStep_of_eq_some_of_eq_some (hs3 0) hgt3]
    fin_cases j <;> simp [hs3]
  rw [isMVPOutcome_iff]
  intro j
  rw [hs4 j, allZeros4Perm_apply]
  fin_cases j <;> rfl

/-- Functional evaluation of `mvpOutcome` on `allZeros4`, yielding `allZeros4Perm`. -/
theorem mvpOutcome_allZeros4 :
    mvpOutcome ⟨allZeros4, isMVPParkingFunction_of_isMVPOutcome isMVPOutcome_allZeros4⟩ =
      allZeros4Perm :=
  (mvpOutcome_eq_iff _ _).mpr isMVPOutcome_allZeros4

/-- Refutation of the reversal permutation `(4, 3, 2, 1)` as the MVP outcome of `allZeros4`. -/
theorem not_isMVPOutcome_allZeros4_revPerm :
    ¬ IsMVPOutcome allZeros4 (Fin.revPerm : Equiv.Perm (Fin 4)) := by
  intro hrev
  have h1 := isMVPOutcome_iff.mp hrev 1
  rw [isMVPOutcome_iff.mp isMVPOutcome_allZeros4 1, allZeros4Perm_apply] at h1
  revert h1; decide

/-- `mvpOutcome` on `allZeros4` is not equal to `Fin.revPerm`. -/
theorem mvpOutcome_allZeros4_ne_revPerm :
    mvpOutcome ⟨allZeros4, isMVPParkingFunction_of_isMVPOutcome isMVPOutcome_allZeros4⟩ ≠
      Fin.revPerm := fun h ↦
  not_isMVPOutcome_allZeros4_revPerm ((mvpOutcome_eq_iff _ _).mp h)

/-! ### Candidate cars, allowed spots, and the fiber upper bound -/

/-- For a permutation `π : Perm (Fin n)` and spot `j : Fin n`, the candidate car set
$\mathcal{C}_j(\pi)$ consists of cars arriving after `π j` that park strictly to the left of `j`,
together with `π j` itself. -/
def candidateCars {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  ((Finset.Iio j).image π ∩ Finset.Ioi (π j)) ∪ {π j}

/-- Unfolding formula for `candidateCars`. -/
theorem candidateCars_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    candidateCars π j = ((Finset.Iio j).image π ∩ Finset.Ioi (π j)) ∪ {π j} := by rfl

@[simp] theorem mem_candidateCars_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {j c : Fin n} :
    c ∈ candidateCars π j ↔ (∃ k < j, π k = c ∧ π j < c) ∨ c = π j := by
  rw [candidateCars_def]
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_Iio, Finset.mem_Ioi,
    Finset.mem_singleton]
  constructor
  · rintro (⟨⟨k, hkj, rfl⟩, hlt⟩ | rfl)
    · exact Or.inl ⟨k, hkj, rfl, hlt⟩
    · exact Or.inr rfl
  · rintro (⟨k, hkj, rfl, hlt⟩ | rfl)
    · exact Or.inl ⟨⟨k, hkj, rfl⟩, hlt⟩
    · exact Or.inr rfl

/-- Car `π j` always belongs to `candidateCars π j`. -/
theorem self_mem_candidateCars {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    π j ∈ candidateCars π j := by simp

/-- For a permutation `π : Perm (Fin n)` and spot `j : Fin n`, the allowed spot set
$\Omega_j(\pi)$ consists of spots `k ≤ j` whose final occupant `π k` belongs to
`candidateCars π j`. -/
def allowedSpots {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Finset.Iic j).filter fun k ↦ π k ∈ candidateCars π j

/-- Unfolding formula for `allowedSpots`. -/
theorem allowedSpots_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    allowedSpots π j = (Finset.Iic j).filter fun k ↦ π k ∈ candidateCars π j := by rfl

@[simp] theorem mem_allowedSpots_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {j k : Fin n} :
    k ∈ allowedSpots π j ↔ k = j ∨ (k < j ∧ π j < π k) := by
  rw [allowedSpots_def, Finset.mem_filter, Finset.mem_Iic, mem_candidateCars_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨k', hk'j, hk'eq, hlt⟩ | heq⟩
    · obtain rfl : k' = k := π.injective hk'eq
      exact Or.inr ⟨hk'j, hlt⟩
    · exact Or.inl (π.injective heq)
  · rintro (rfl | ⟨hkj, hlt⟩)
    · exact ⟨le_rfl, Or.inr rfl⟩
    · exact ⟨hkj.le, Or.inl ⟨k, hkj, rfl, hlt⟩⟩

/-- Spot `j` always belongs to `allowedSpots π j`. -/
theorem self_mem_allowedSpots {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ allowedSpots π j := by simp

/-- Every allowed spot in `allowedSpots π j` lies on or to the left of `j`. -/
theorem le_of_mem_allowedSpots {n : ℕ} {π : Equiv.Perm (Fin n)} {j k : Fin n}
    (h : k ∈ allowedSpots π j) : k ≤ j :=
  (mem_allowedSpots_iff.mp h).elim le_of_eq fun h' ↦ h'.1.le

/-- Every allowed spot `k ≠ j` in `allowedSpots π j` lies strictly to the left of `j`. -/
theorem lt_of_mem_allowedSpots_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {j k : Fin n}
    (h : k ∈ allowedSpots π j) (hne : k ≠ j) : k < j :=
  lt_of_le_of_ne (le_of_mem_allowedSpots h) hne

/-- Every allowed spot `k ≠ j` in `allowedSpots π j` has a strictly later final occupant
`π k > π j`. -/
theorem lt_apply_of_mem_allowedSpots_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {j k : Fin n}
    (h : k ∈ allowedSpots π j) (hne : k ≠ j) : π j < π k :=
  (mem_allowedSpots_iff.mp h).elim (fun heq ↦ absurd heq hne) And.right

/-- Applying `π` bijects `allowedSpots π j` onto `candidateCars π j`. -/
theorem image_allowedSpots_eq_candidateCars {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (allowedSpots π j).image π = candidateCars π j := by
  ext c
  simp only [Finset.mem_image, mem_allowedSpots_iff, mem_candidateCars_iff]
  constructor
  · rintro ⟨k, rfl | ⟨hkj, hlt⟩, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨k, hkj, rfl, hlt⟩
  · rintro (⟨k, hkj, rfl, hlt⟩ | rfl)
    · exact ⟨k, Or.inr ⟨hkj, hlt⟩, rfl⟩
    · exact ⟨j, Or.inl rfl, rfl⟩

/-- `allowedSpots π j` and `candidateCars π j` have the same cardinality. -/
theorem card_allowedSpots_eq_card_candidateCars {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (allowedSpots π j).card = (candidateCars π j).card := by
  rw [← image_allowedSpots_eq_candidateCars π j, Finset.card_image_of_injective _ π.injective]

/-! ### Concrete evaluation on `341526` -/

/-- The permutation `341526` in `S_6`, encoded 0-indexed on `Fin 6` as `![2, 3, 0, 4, 1, 5]`. -/
def example31Perm : Equiv.Perm (Fin 6) where
  toFun := ![2, 3, 0, 4, 1, 5]
  invFun := ![2, 4, 0, 1, 3, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example31Perm` on elements. -/
theorem example31Perm_def : (example31Perm : Fin 6 → Fin 6) = ![2, 3, 0, 4, 1, 5] := by rfl

@[simp] theorem example31Perm_apply (i : Fin 6) :
    example31Perm i = (![2, 3, 0, 4, 1, 5] : Fin 6 → Fin 6) i := by rfl

/-- At 0-indexed spot `1` (1-indexed spot `2`), `allowedSpots` is `{1}`. -/
theorem allowedSpots_example31Perm_one : allowedSpots example31Perm 1 = {1} := by
  ext k; fin_cases k <;> simp

/-- At 0-indexed spot `1` (1-indexed spot `2`, holding car `4`), `candidateCars` is `{3}`. -/
theorem candidateCars_example31Perm_one : candidateCars example31Perm 1 = {3} := by
  rw [← image_allowedSpots_eq_candidateCars, allowedSpots_example31Perm_one]; simp

/-- Refutation of the literal subscript `2` candidate-car display `{3, 4, 5, 2}` (0-indexed
`{2, 3, 4, 1}`) at 0-indexed spot `1`. -/
theorem candidateCars_example31Perm_one_ne :
    candidateCars example31Perm 1 ≠ ({2, 3, 4, 1} : Finset (Fin 6)) := by
  rw [candidateCars_example31Perm_one]; decide

/-- Refutation of the literal subscript `2` allowed-spot display `{1, 2, 4, 5}` (0-indexed
`{0, 1, 3, 4}`) at 0-indexed spot `1`. -/
theorem allowedSpots_example31Perm_one_ne :
    allowedSpots example31Perm 1 ≠ ({0, 1, 3, 4} : Finset (Fin 6)) := by
  rw [allowedSpots_example31Perm_one]; decide

/-- At 0-indexed spot `4` (1-indexed spot `5`, where car `2` sits), `allowedSpots` equals
`{0, 1, 3, 4}` (1-indexed `{1, 2, 4, 5}`). -/
theorem allowedSpots_example31Perm_four : allowedSpots example31Perm 4 = {0, 1, 3, 4} := by
  ext k; fin_cases k <;> simp

/-- At 0-indexed spot `4` (1-indexed spot `5`, where car `2` sits), `candidateCars` equals
`{1, 2, 3, 4}` (1-indexed `{2, 3, 4, 5}`). -/
theorem candidateCars_example31Perm_four : candidateCars example31Perm 4 = {1, 2, 3, 4} := by
  rw [← image_allowedSpots_eq_candidateCars, allowedSpots_example31Perm_four]
  ext c; fin_cases c <;> simp

/-! ### Product preference set, fiber upper bound, and preference independence -/

/-- The Cartesian product set of preference vectors `α : Fin n → Fin n` in which each car `c`
chooses a spot in `allowedSpots π (π.symm c)` (equivalently `α (π j) ∈ allowedSpots π j` for all
`j`). -/
def allowedPrefs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  Fintype.piFinset fun c : Fin n ↦ allowedSpots π (π.symm c)

/-- Unfolding formula for `allowedPrefs`. -/
theorem allowedPrefs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    allowedPrefs π = Fintype.piFinset fun c : Fin n ↦ allowedSpots π (π.symm c) := by rfl

@[simp] theorem mem_allowedPrefs_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ allowedPrefs π ↔ ∀ j : Fin n, α (π j) ∈ allowedSpots π j := by
  rw [allowedPrefs_def, Fintype.mem_piFinset]
  exact ⟨fun h j ↦ by simpa using h (π j), fun h c ↦ by simpa using h (π.symm c)⟩

/-- Cardinality of `allowedPrefs π` as the product $\prod_{j=1}^n |\Omega_j(\pi)|$. -/
theorem card_allowedPrefs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (allowedPrefs π).card = ∏ j : Fin n, (allowedSpots π j).card := by
  rw [allowedPrefs_def, Fintype.card_piFinset]
  exact Equiv.prod_comp π.symm fun j ↦ (allowedSpots π j).card

/-- Every preference vector in `allowedPrefs π` is an MVP parking function. -/
theorem isMVPParkingFunction_of_mem_allowedPrefs {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ allowedPrefs π) : IsMVPParkingFunction α :=
  (isMVPParkingFunction_iff_exists_perm_le α).mpr
    ⟨π, fun j ↦ le_of_mem_allowedSpots (mem_allowedPrefs_iff.mp hα j)⟩

/-- If `α` produces MVP outcome `π`, then for every spot `j`, car `π j`'s preferred spot belongs
to `allowedSpots π j`. -/
theorem mem_allowedSpots_of_isMVPOutcome {n : ℕ} {α : Fin n → Fin n} {π : Equiv.Perm (Fin n)}
    (h : IsMVPOutcome α π) (j : Fin n) : α (π j) ∈ allowedSpots π j := by
  have hj : mvpStreet α n j = some (π j) := isMVPOutcome_iff.mp h j
  rw [mem_allowedSpots_iff]
  rcases eq_or_lt_of_le (mvpStreet_pref_le α hj) with heq | hlt
  · exact Or.inl heq
  · refine Or.inr ⟨hlt, ?_⟩
    obtain ⟨c', hle_c', hfinal⟩ :=
      mvpStreet_mono_step α (π j).isLt (mvpStreet_apply_pref_succ α (π j))
    rw [isMVPOutcome_iff.mp h (α (π j)), Option.some.injEq] at hfinal
    subst hfinal
    exact lt_of_le_of_ne hle_c' fun heq ↦ ne_of_lt hlt (π.injective heq).symm

/-- Every outcome fiber `mvpFiber π` is contained in `allowedPrefs π`. -/
theorem mvpFiber_subset_allowedPrefs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpFiber π ⊆ allowedPrefs π := fun _ hα ↦
  mem_allowedPrefs_iff.mpr (mem_allowedSpots_of_isMVPOutcome (mem_mvpFiber.mp hα))

/-- Characterization of `mvpFiber π` as the subset of `allowedPrefs π` achieving outcome `π`. -/
theorem mvpFiber_eq_filter_allowedPrefs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpFiber π = (allowedPrefs π).filter fun α ↦ IsMVPOutcome α π := by
  ext α
  rw [Finset.mem_filter, mem_mvpFiber]
  exact ⟨fun h ↦ ⟨mvpFiber_subset_allowedPrefs π (mem_mvpFiber.mpr h), h⟩, fun h ↦ h.2⟩

/-- Upper bound on the MVP outcome fiber cardinality:
$|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| \le \prod_{j=1}^n |\Omega_j(\pi)|$. -/
theorem card_mvpFiber_le_prod_card_allowedSpots {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (mvpFiber π).card ≤ ∏ j : Fin n, (allowedSpots π j).card := by
  rw [← card_allowedPrefs]
  exact Finset.card_le_card (mvpFiber_subset_allowedPrefs π)

/-- A permutation `π : Perm (Fin n)` achieves *preference independence* if the fiber cardinality
equals the product bound $\prod_{j=1}^n |\Omega_j(\pi)|$. -/
def AchievesPreferenceIndependence {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  (mvpFiber π).card = ∏ j : Fin n, (allowedSpots π j).card

/-- Unfolding formula for `AchievesPreferenceIndependence`. -/
theorem achievesPreferenceIndependence_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AchievesPreferenceIndependence π =
      ((mvpFiber π).card = ∏ j : Fin n, (allowedSpots π j).card) := by rfl

@[simp] theorem achievesPreferenceIndependence_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    AchievesPreferenceIndependence π ↔
      (mvpFiber π).card = ∏ j : Fin n, (allowedSpots π j).card := by rfl

/-- Decidability of `AchievesPreferenceIndependence`. -/
instance instDecidableAchievesPreferenceIndependence {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (AchievesPreferenceIndependence π) :=
  decidable_of_iff _ achievesPreferenceIndependence_iff.symm

/-- `π` achieves preference independence if and only if every vector in `allowedPrefs π` has MVP
outcome `π` (`mvpFiber π = allowedPrefs π`). -/
theorem achievesPreferenceIndependence_iff_mvpFiber_eq_allowedPrefs {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    AchievesPreferenceIndependence π ↔ mvpFiber π = allowedPrefs π := by
  rw [achievesPreferenceIndependence_iff, ← card_allowedPrefs]
  exact ⟨fun h ↦ Finset.eq_of_subset_of_card_le (mvpFiber_subset_allowedPrefs π) h.ge,
    fun h ↦ congrArg Finset.card h⟩

/-! ### Bridges to order-isomorphism and permutation pattern containment -/

/-- For injective tuples on linear orders, `IsOrderIsomorphic s t` is equivalent to preservation
of weak inequalities `s i ≤ s j ↔ t i ≤ t j` across all `i < j`. -/
theorem isOrderIsomorphic_iff_lt_imp_le_iff {ι α β : Type*} [LinearOrder ι]
    [LinearOrder α] [LinearOrder β] {s : ι → α} {t : ι → β}
    (hs : Function.Injective s) (ht : Function.Injective t) :
    IsOrderIsomorphic s t ↔ ∀ i j : ι, i < j → (s i ≤ s j ↔ t i ≤ t j) := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · have hne : i ≠ j := ne_of_lt hij
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left (hs.ne hne), or_iff_left (ht.ne hne)]
    exact h i j
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hle := h i j hij
      rwa [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left (hs.ne hne),
        or_iff_left (ht.ne hne)] at hle
    · simp
    · rw [← not_le, ← not_le]
      exact not_congr (h j i hji)

/-- Order-isomorphism `(2, 3, 1, 4) ~ (4, 6, 3, 9)`. -/
theorem isOrderIsomorphic_example_tuple :
    IsOrderIsomorphic (![2, 3, 1, 4] : Fin 4 → ℕ) (![4, 6, 3, 9] : Fin 4 → ℕ) := by
  rw [isOrderIsomorphic_def]
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Containment of the pattern standardized from an injective tuple `ρ : Fin m → α` is equivalent
to the existence of a strictly increasing index embedding `e : Fin m ↪o Fin n` whose subsequence
`i ↦ π (e i)` is order-isomorphic to `ρ`. -/
theorem containsPattern_ofTuple_iff {n m : ℕ} (hm : 0 < m) {α : Type*} [LinearOrder α]
    (π : Equiv.Perm (Fin n)) {ρ : Fin m → α} (hρ : Function.Injective ρ) :
    π.ContainsPattern (PatternPerm.ofTuple hm ρ hρ) ↔
      ∃ e : Fin m ↪o Fin n, IsOrderIsomorphic (fun i ↦ π (e i)) ρ := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  have hiso := PatternPerm.isOrderIsomorphic_ofTuple hm ρ hρ
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, he.trans hiso⟩, fun ⟨e, he⟩ ↦ ⟨e, he.trans hiso.symm⟩⟩

/-- The permutation `(7, 3, 6, 2, 5, 4, 1)` in `S_7`, encoded 0-indexed on `Fin 7` as
`![6, 2, 5, 1, 4, 3, 0]`. -/
def example33Perm : Equiv.Perm (Fin 7) where
  toFun := ![6, 2, 5, 1, 4, 3, 0]
  invFun := ![6, 3, 1, 5, 4, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example33Perm` on elements. -/
theorem example33Perm_def : (example33Perm : Fin 7 → Fin 7) = ![6, 2, 5, 1, 4, 3, 0] := by rfl

@[simp] theorem example33Perm_apply (i : Fin 7) :
    example33Perm i = (![6, 2, 5, 1, 4, 3, 0] : Fin 7 → Fin 7) i := by rfl

/-- `(7, 3, 6, 2, 5, 4, 1)` contains the pattern `(2, 3, 1)` via `(3, 5, 1)` at indices
`(1, 4, 6)`. -/
theorem example33Perm_contains_perm231 :
    example33Perm.ContainsPattern PatternPerm.perm231 :=
  (Equiv.Perm.containsPattern_perm231_iff example33Perm).mpr ⟨1, 4, 6, by decide⟩

/-- `(7, 3, 6, 2, 5, 4, 1)` contains the pattern `(1, 3, 2)` via `(3, 5, 4)` at indices
`(1, 4, 5)`. -/
theorem example33Perm_contains_perm132 :
    example33Perm.ContainsPattern PatternPerm.perm132 :=
  (Equiv.Perm.containsPattern_perm132_iff example33Perm).mpr ⟨1, 4, 5, by decide⟩

/-- `(7, 3, 6, 2, 5, 4, 1)` avoids the pattern `(1, 2, 3)`. -/
theorem example33Perm_avoids_perm123 :
    example33Perm.AvoidsPattern PatternPerm.perm123 := by
  rw [Equiv.Perm.avoidsPattern_perm123_iff]
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-! ### Pattern containment obstructions to preference independence -/

/-- If `α` is an MVP parking function, then at every step `t ≤ n`, every car `c` with `c.1 < t`
occupies some spot on the street. -/
theorem mvpStreet_exists_eq_some_of_lt {n : ℕ} {α : Fin n → Fin n}
    (hα : IsMVPParkingFunction α) {t : ℕ} (ht : t ≤ n) {c : Fin n} (hc : c.1 < t) :
    ∃ j : Fin n, mvpStreet α t j = some c := by
  let k : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt c.isLt) Nat.one_pos⟩
  have hpf := (isMVPParkingFunction_iff_isParkingFunction α).mp hα
  have hcap : ∀ j₀ : Fin n, j₀ ≤ k →
      (Finset.univ.filter fun d : Fin n ↦ d.1 < t ∧ j₀ ≤ α d ∧ α d ≤ k).card ≤
        k.1 + 1 - j₀.1 := by
    intro j₀ _
    have hex := (Combinatorics.isParkingFunction_iff_excess_le_zero α).mp hpf j₀
    rw [Combinatorics.excess_def] at hex
    have hsub : (Finset.univ.filter fun d : Fin n ↦ d.1 < t ∧ j₀ ≤ α d ∧ α d ≤ k).card ≤
        (Finset.univ.filter fun d : Fin n ↦ j₀ ≤ α d).card :=
      Finset.card_le_card fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd.2.1
    change _ ≤ n - 1 + 1 - j₀.1; omega
  obtain ⟨j, _, hj⟩ := (mvpStreet_prefix_closure α ht k hcap).2.1 c hc
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt (α c).isLt))
  exact ⟨j, hj⟩

private theorem exists_not_isMVPOutcome_of_contains_perm321 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π.ContainsPattern PatternPerm.perm321) :
    ∃ α ∈ allowedPrefs π, ¬ IsMVPOutcome α π := by
  obtain ⟨x, y, z, hxy, hyz, hzy_val, hyx_val⟩ :=
    (Equiv.Perm.containsPattern_perm321_iff π).mp h
  let α : Fin n → Fin n := fun c ↦
    if π.symm c = y then x else if π.symm c = z then y else π.symm c
  have hα_apply : ∀ i : Fin n,
      α (π i) = if i = y then x else if i = z then y else i := fun i ↦ by simp [α]
  have hmem : α ∈ allowedPrefs π := by
    rw [mem_allowedPrefs_iff]; intro i; rw [hα_apply i]
    split_ifs with hiy hiz
    · subst hiy; exact mem_allowedSpots_iff.mpr (Or.inr ⟨hxy, hyx_val⟩)
    · subst hiz; exact mem_allowedSpots_iff.mpr (Or.inr ⟨hyz, hzy_val⟩)
    · exact self_mem_allowedSpots π i
  refine ⟨α, hmem, fun hout ↦ ?_⟩
  have hαz : α (π z) = y := by simp [hα_apply z, ne_of_gt hyz]
  have hocc : mvpStreet α ((π z).1 + 1) y = some (π z) := by
    simpa [hαz] using mvpStreet_apply_pref_succ α (π z)
  have hfinal : mvpStreet α n y = some (π z) := by
    refine mvpStreet_final_eq_of_no_later_pref α hocc (π z).isLt (fun d hd hdy ↦ ?_)
    have hdz : d ≠ π z := fun heq ↦ by subst heq; omega
    have h1 := hα_apply (π.symm d)
    rw [π.apply_symm_apply] at h1; rw [h1] at hdy
    split_ifs at hdy with hiy hiz
    · exact ne_of_lt hxy hdy
    · exact hdz (by rw [← hiz, π.apply_symm_apply])
    · exact hiy hdy
  have hout_y := isMVPOutcome_iff.mp hout y
  rw [hfinal, Option.some.injEq] at hout_y
  exact ne_of_lt hzy_val hout_y

private theorem exists_not_isMVPOutcome_of_contains_perm3412 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π.ContainsPattern PatternPerm.perm3412) :
    ∃ α ∈ allowedPrefs π, ¬ IsMVPOutcome α π := by
  obtain ⟨w, x₀, y, z, hwx₀, hx₀y, hyz, hyz_val, hzw_val, hwx₀_val⟩ :=
    (Equiv.Perm.containsPattern_perm3412_iff π).mp h
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image (Finset.Ioo w y) π ⟨x₀, Finset.mem_Ioo.mpr ⟨hwx₀, hx₀y⟩⟩
  obtain ⟨hwx, hxy⟩ := Finset.mem_Ioo.mp hx_mem
  have hwy : w < y := hwx.trans hxy
  have hwx_val : π w < π x :=
    lt_of_lt_of_le hwx₀_val (hx_max x₀ (Finset.mem_Ioo.mpr ⟨hwx₀, hx₀y⟩))
  have hyx_val : π y < π x := hyz_val.trans (hzw_val.trans hwx_val)
  let α : Fin n → Fin n := fun c ↦
    if π.symm c = y then x else if π.symm c = z then w else π.symm c
  have hα_apply : ∀ i : Fin n,
      α (π i) = if i = y then x else if i = z then w else i := fun i ↦ by simp [α]
  have hmem : α ∈ allowedPrefs π := by
    rw [mem_allowedPrefs_iff]; intro i; rw [hα_apply i]
    split_ifs with hiy hiz
    · subst hiy; exact mem_allowedSpots_iff.mpr (Or.inr ⟨hxy, hyx_val⟩)
    · subst hiz; exact mem_allowedSpots_iff.mpr (Or.inr ⟨hwy.trans hyz, hzw_val⟩)
    · exact self_mem_allowedSpots π i
  have hpf : IsMVPParkingFunction α := isMVPParkingFunction_of_mem_allowedPrefs hmem
  have hnopref_y : ∀ c : Fin n, α c ≠ y := by
    intro c hc
    have h1 := hα_apply (π.symm c)
    rw [π.apply_symm_apply] at h1; rw [h1] at hc
    split_ifs at hc with hiy
    · exact ne_of_lt hxy hc
    · exact ne_of_lt hwy hc
    · exact hiy hc
  have hx_at_px : mvpStreet α (π x).1 x = some (π y) := by
    have hocc : mvpStreet α ((π y).1 + 1) x = some (π y) := by
      simpa [hα_apply y] using mvpStreet_apply_pref_succ α (π y)
    refine mvpStreet_eq_of_no_pref α (Fin.lt_def.mp hyx_val) hocc (fun d hd1 hd2 hdx ↦ ?_)
    have hdy : π.symm d ≠ y := fun heq ↦ by
      have : d = π y := by rw [← heq, π.apply_symm_apply]
      subst this; omega
    have hdx_symm : π.symm d ≠ x := fun heq ↦ by
      have : d = π x := by rw [← heq, π.apply_symm_apply]
      subst this; omega
    have h1 := hα_apply (π.symm d)
    rw [π.apply_symm_apply] at h1; rw [h1] at hdx
    split_ifs at hdx with hiy
    · exact hdy hiy
    · exact ne_of_lt hwx hdx
    · exact hdx_symm hdx
  let Idx : Finset (Fin n) := insert z ((Finset.Icc w y).erase x)
  have hIdx_props : ∀ i ∈ Idx, π i < π x ∧ w ≤ α (π i) ∧ α (π i) < y := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp only [hα_apply i, ne_of_gt hyz, ↓reduceIte]
      exact ⟨hzw_val.trans hwx_val, le_rfl, hwy⟩
    · obtain ⟨hix, hi_icc⟩ := Finset.mem_erase.mp hi
      obtain ⟨hwi, hiy⟩ := Finset.mem_Icc.mp hi_icc
      have hiz : i ≠ z := ne_of_lt (lt_of_le_of_lt hiy hyz)
      rcases eq_or_lt_of_le hiy with rfl | hiy_lt
      · simp only [hα_apply i, ↓reduceIte]
        exact ⟨hyx_val, hwx.le, hxy⟩
      · simp only [hα_apply i, ne_of_lt hiy_lt, hiz, ↓reduceIte]
        rcases eq_or_lt_of_le hwi with rfl | hwi_lt
        · exact ⟨hwx_val, le_rfl, hwy⟩
        · exact ⟨lt_of_le_of_ne (hx_max i (Finset.mem_Ioo.mpr ⟨hwi_lt, hiy_lt⟩))
            (π.injective.ne hix), hwi, hiy_lt⟩
  choose spot hspot using fun i : Idx ↦
    mvpStreet_exists_eq_some_of_lt hpf (π x).isLt.le (Fin.lt_def.mp (hIdx_props i.1 i.2).1)
  have hinj : Function.Injective spot := fun i₁ i₂ heq ↦ by
    have hs := heq ▸ hspot i₂
    rw [hspot i₁, Option.some.injEq] at hs
    exact Subtype.ext (π.injective hs)
  have hcard_gt : (Finset.Ico w y).card < (Finset.univ.image spot).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    have hz_not : z ∉ (Finset.Icc w y).erase x := by simp [not_le.mpr hyz]
    rw [Finset.card_insert_of_notMem hz_not,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hwx.le, hxy.le⟩), Fin.card_Icc, Fin.card_Ico]
    have := Fin.lt_def.mp hwy; omega
  have hex_ge_y : ∃ i : Idx, y ≤ spot i := by
    by_contra hno; push Not at hno
    refine not_le_of_gt hcard_gt (Finset.card_le_card fun q hq ↦ ?_)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Ico.mpr
      ⟨(hIdx_props i.1 i.2).2.1.trans (mvpStreet_pref_le α (hspot i)), hno i⟩
  obtain ⟨i, hy_le_spot⟩ := hex_ge_y
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    ((mvpStreet_pref_le_and_Icc_isSome α (π x).1 (hspot i)).2 y
      (hIdx_props i.1 i.2).2.2.le hy_le_spot)
  have hd_ne : d ≠ π y := fun heq ↦ by
    subst heq; exact ne_of_lt hxy (mvpStreet_injective α (π x).1 hx_at_px hd)
  have hy_final : mvpStreet α n y = some d :=
    mvpStreet_final_eq_of_no_later_pref α hd (π x).isLt.le (fun e _ ↦ hnopref_y e)
  refine ⟨α, hmem, fun hout ↦ ?_⟩
  have hout_y := isMVPOutcome_iff.mp hout y
  rw [hy_final, Option.some.injEq] at hout_y
  exact hd_ne hout_y

/-- If `π` contains `(3, 2, 1)` or `(3, 4, 1, 2)`, then the upper bound on the MVP outcome fiber
is strict: $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)| < \prod_{j=1}^n |\Omega_j(\pi)|$. -/
theorem card_mvpFiber_lt_of_contains_perm321_or_perm3412 {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π.ContainsPattern PatternPerm.perm321 ∨ π.ContainsPattern PatternPerm.perm3412) :
    (mvpFiber π).card < ∏ j : Fin n, (allowedSpots π j).card := by
  obtain ⟨α, hα_mem, hα_not⟩ :=
    h.elim exists_not_isMVPOutcome_of_contains_perm321 exists_not_isMVPOutcome_of_contains_perm3412
  rw [← card_allowedPrefs]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mvpFiber_subset_allowedPrefs π, ?_⟩)
  exact fun heq ↦ hα_not (mem_mvpFiber.mp (heq ▸ hα_mem))

/-- Any permutation containing `(3, 2, 1)` or `(3, 4, 1, 2)` fails to achieve preference
independence. -/
theorem not_achievesPreferenceIndependence_of_contains_perm321_or_perm3412 {n : ℕ}
    {π : Equiv.Perm (Fin n)}
    (h : π.ContainsPattern PatternPerm.perm321 ∨ π.ContainsPattern PatternPerm.perm3412) :
    ¬ AchievesPreferenceIndependence π :=
  ne_of_lt (card_mvpFiber_lt_of_contains_perm321_or_perm3412 h)

/-! ### Concrete tightness failure on `(1, 4, 6, 5, 2, 3)` and trivial-preference persistence -/

/-- The permutation `(1, 4, 6, 5, 2, 3)` in `S_6`, encoded 0-indexed on `Fin 6` as
`![0, 3, 5, 4, 1, 2]`. -/
def example361Perm : Equiv.Perm (Fin 6) where
  toFun := ![0, 3, 5, 4, 1, 2]
  invFun := ![0, 4, 5, 1, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example361Perm` on elements. -/
theorem example361Perm_def : (example361Perm : Fin 6 → Fin 6) = ![0, 3, 5, 4, 1, 2] := by rfl

@[simp] theorem example361Perm_apply (i : Fin 6) :
    example361Perm i = (![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6) i := by rfl

/-- For `π = (1, 4, 6, 5, 2, 3)`, the product of allowed-spot cardinalities is `32`. -/
theorem prod_card_allowedSpots_example361Perm :
    (∏ j : Fin 6, (allowedSpots example361Perm j).card) = 32 := by
  have h0 : allowedSpots example361Perm 0 = {0} := by ext k; fin_cases k <;> simp
  have h1 : allowedSpots example361Perm 1 = {1} := by ext k; fin_cases k <;> simp
  have h2 : allowedSpots example361Perm 2 = {2} := by ext k; fin_cases k <;> simp
  have h3 : allowedSpots example361Perm 3 = {2, 3} := by ext k; fin_cases k <;> simp
  have h4 : allowedSpots example361Perm 4 = {1, 2, 3, 4} := by ext k; fin_cases k <;> simp
  have h5 : allowedSpots example361Perm 5 = {1, 2, 3, 5} := by ext k; fin_cases k <;> simp
  rw [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5]; decide

/-- `(1, 4, 6, 5, 2, 3)` contains `(3, 2, 1)` via `(6, 5, 2)` at indices `(2, 3, 4)`. -/
theorem example361Perm_contains_perm321 :
    example361Perm.ContainsPattern PatternPerm.perm321 :=
  (Equiv.Perm.containsPattern_perm321_iff example361Perm).mpr ⟨2, 3, 4, by decide⟩

/-- Strictness of the product bound on `(1, 4, 6, 5, 2, 3)`:
$|\mathcal{O}_{\mathrm{MVP}_6}^{-1}((1, 4, 6, 5, 2, 3))| < 32$. -/
theorem card_mvpFiber_example361Perm_lt :
    (mvpFiber example361Perm).card < 32 := by
  rw [← prod_card_allowedSpots_example361Perm]
  exact card_mvpFiber_lt_of_contains_perm321_or_perm3412 (Or.inl example361Perm_contains_perm321)

private def simFirstEmptyGt6 (s : Fin 6 → Option (Fin 6)) (q : Fin 6) : Option (Fin 6) :=
  (List.finRange 6).find? fun j ↦ decide (q < j) && (s j).isNone

private theorem simFirstEmptyGt6_eq_firstEmptyGt (s : Fin 6 → Option (Fin 6)) (q : Fin 6) :
    simFirstEmptyGt6 s q = firstEmptyGt s q := by
  cases h : simFirstEmptyGt6 s q with
  | none =>
    symm
    rw [firstEmptyGt_eq_none_iff]
    intro j hqj
    have hfalse := List.find?_eq_none.mp h j (List.mem_finRange j)
    have hqj_b : decide (q < j) = true := decide_eq_true hqj
    cases hsj : s j with
    | none => exact False.elim (hfalse (by simp [hqj_b, hsj]))
    | some _ => rfl
  | some k =>
    symm
    rw [firstEmptyGt_eq_some_iff]
    obtain ⟨hk_true, i, hi_len, hi_eq, hi_prev⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.getElem_finRange] at hi_eq
    have hik : i = k.1 := by
      have := congrArg Fin.val hi_eq
      simpa using this
    rw [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hk_true
    refine ⟨hk_true.1, hk_true.2, fun j hqj hjk ↦ ?_⟩
    have hj_lt : j.1 < i := hik ▸ Fin.lt_def.mp hjk
    have hprev := hi_prev j.1 hj_lt
    have hj_get : (List.finRange 6)[j.1]'(hj_lt.trans hi_len) = j := by simp
    rw [hj_get] at hprev
    have hqj_b : decide (q < j) = true := decide_eq_true hqj
    cases hsj : s j with
    | none => simp [hqj_b, hsj] at hprev
    | some _ => rfl

private def simMvpStep6 (s : Fin 6 → Option (Fin 6)) (c q : Fin 6) :
    Fin 6 → Option (Fin 6) :=
  match s q with
  | none => fun j ↦ if j = q then some c else s j
  | some old =>
    match simFirstEmptyGt6 s q with
    | some k => fun j ↦ if j = k then some old else if j = q then some c else s j
    | none => fun j ↦ if j = q then some c else s j

private theorem simMvpStep6_eq_mvpStep (s : Fin 6 → Option (Fin 6)) (c q : Fin 6) :
    simMvpStep6 s c q = mvpStep s c q := by
  have hgt_eq := simFirstEmptyGt6_eq_firstEmptyGt s q
  rw [simMvpStep6, mvpStep_def, ← hgt_eq]
  cases hsq : s q with
  | none => funext j; by_cases hjq : j = q <;> simp [hjq]
  | some old =>
    cases hgt : simFirstEmptyGt6 s q with
    | none => funext j; by_cases hjq : j = q <;> simp [hjq]
    | some k =>
      have hqk : q ≠ k := ne_of_lt (firstEmptyGt_eq_some_iff.mp (hgt_eq.symm.trans hgt)).1
      funext j
      by_cases hjk : j = k <;> by_cases hjq : j = q <;> simp [hjk, hjq, hqk]

private def simMvpStreet6 (α : Fin 6 → Fin 6) : Fin 6 → Option (Fin 6) :=
  let s1 := simMvpStep6 (fun _ ↦ none) 0 (α 0)
  let s2 := simMvpStep6 s1 1 (α 1)
  let s3 := simMvpStep6 s2 2 (α 2)
  let s4 := simMvpStep6 s3 3 (α 3)
  let s5 := simMvpStep6 s4 4 (α 4)
  simMvpStep6 s5 5 (α 5)

private theorem simMvpStreet6_eq (α : Fin 6 → Fin 6) : simMvpStreet6 α = mvpStreet α 6 := by
  have hstep : ∀ (t : ℕ) (ht : t < 6) (k : Fin 6), k.1 = t →
      simMvpStep6 (mvpStreet α t) k (α k) = mvpStreet α (t + 1) := by
    rintro t ht ⟨k, hk⟩ rfl
    rw [simMvpStep6_eq_mvpStep, ← mvpStreet_succ_of_lt α ht]
  have h0 : (fun _ : Fin 6 ↦ (none : Option (Fin 6))) = mvpStreet α 0 :=
    funext fun j ↦ (mvpStreet_zero α j).symm
  rw [simMvpStreet6, h0, hstep 0 (by decide) 0 rfl, hstep 1 (by decide) 1 rfl,
    hstep 2 (by decide) 2 rfl, hstep 3 (by decide) 3 rfl, hstep 4 (by decide) 4 rfl,
    hstep 5 (by decide) 5 rfl]

private def ex361Pref (p : Fin 2 × Fin 4 × Fin 4) : Fin 6 → Fin 6 :=
  ![0, ![1, 2, 3, 4] p.2.1, ![1, 2, 3, 5] p.2.2, 1, ![2, 3] p.1, 2]

private theorem ex361Pref_injective : Function.Injective ex361Pref := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have ha : (![2, 3] : Fin 2 → Fin 6) a₁ = ![2, 3] a₂ := congrFun h 4
  have hb : (![1, 2, 3, 4] : Fin 4 → Fin 6) b₁ = ![1, 2, 3, 4] b₂ := congrFun h 1
  have hc : (![1, 2, 3, 5] : Fin 4 → Fin 6) c₁ = ![1, 2, 3, 5] c₂ := congrFun h 2
  have ha' : a₁ = a₂ := by fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | (revert ha; decide)
  have hb' : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | (revert hb; decide)
  have hc' : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | (revert hc; decide)
  subst ha'; subst hb'; subst hc'; rfl

/-- Exact fiber cardinality of `(1, 4, 6, 5, 2, 3)`:
$|\mathcal{O}_{\mathrm{MVP}_6}^{-1}((1, 4, 6, 5, 2, 3))| = 13$. -/
theorem card_mvpFiber_example361Perm :
    (mvpFiber example361Perm).card = 13 := by
  have hall_mem : ∀ (p : Fin 2 × Fin 4 × Fin 4) (j : Fin 6),
      ex361Pref p ((![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6) j) = j ∨
        ex361Pref p ((![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6) j) < j ∧
          (![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6) j <
            (![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6)
              (ex361Pref p ((![0, 3, 5, 4, 1, 2] : Fin 6 → Fin 6) j)) := by
    decide
  have himg_sub : Finset.univ.image ex361Pref ⊆ allowedPrefs example361Perm := by
    intro α hα
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    rw [mem_allowedPrefs_iff]
    intro j
    simp only [mem_allowedSpots_iff, example361Perm_apply]
    exact hall_mem p j
  have hcard_img : (Finset.univ.image ex361Pref).card = 32 := by
    rw [Finset.card_image_of_injective _ ex361Pref_injective, Finset.card_univ]
    decide
  have hcard_all : (allowedPrefs example361Perm).card = 32 := by
    rw [card_allowedPrefs, prod_card_allowedSpots_example361Perm]
  have hall_eq : allowedPrefs example361Perm = Finset.univ.image ex361Pref :=
    (Finset.eq_of_subset_of_card_le himg_sub (by rw [hcard_img, hcard_all])).symm
  have hiff : ∀ p : Fin 2 × Fin 4 × Fin 4, IsMVPOutcome (ex361Pref p) example361Perm ↔
      ∀ j : Fin 6, simMvpStreet6 (ex361Pref p) j = some (![0, 3, 5, 4, 1, 2] j) := by
    intro p
    rw [isMVPOutcome_iff]
    refine forall_congr' fun j ↦ ?_
    rw [simMvpStreet6_eq, example361Perm_apply]
  have hcnt : (Finset.univ.filter fun p : Fin 2 × Fin 4 × Fin 4 ↦
      ∀ j : Fin 6, simMvpStreet6 (ex361Pref p) j = some (![0, 3, 5, 4, 1, 2] j)).card = 13 := by
    decide
  rw [mvpFiber_eq_filter_allowedPrefs, hall_eq, Finset.filter_image,
    Finset.card_image_of_injective _ ex361Pref_injective]
  simpa only [hiff] using hcnt

/-- **Trivial-preference persistence**: if every car `π j` prefers a spot in `allowedSpots π j`,
and car `π i` chooses its own target spot `i`, then car `π i` occupies spot `i` at step `n`. -/
theorem mvpStreet_final_eq_of_mem_allowedPrefs_of_pref_eq {n : ℕ}
    {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ allowedPrefs π) {i : Fin n} (hi : α (π i) = i) :
    mvpStreet α n i = some (π i) := by
  have hocc : mvpStreet α ((π i).1 + 1) i = some (π i) := by
    simpa [hi] using mvpStreet_apply_pref_succ α (π i)
  refine mvpStreet_final_eq_of_no_later_pref α hocc (π i).isLt (fun d hd hdi ↦ ?_)
  have hmem : α (π (π.symm d)) ∈ allowedSpots π (π.symm d) :=
    mem_allowedPrefs_iff.mp hα (π.symm d)
  rw [π.apply_symm_apply, hdi, mem_allowedSpots_iff] at hmem
  rcases hmem with rfl | ⟨_, hlt⟩
  · rw [π.apply_symm_apply] at hd; omega
  · rw [π.apply_symm_apply] at hlt
    have := Fin.lt_def.mp hlt; omega

end Papers.arxiv_2207_13041
