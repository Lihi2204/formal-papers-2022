module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic

import Mathlib.Data.Fin.Rev

/-!
# Operational One-Way Probabilistic Parking Protocol

This module formalizes the sequential probabilistic parking protocol on a one-way street `Fin n`
for `m` cars with zero-indexed spot preferences `α : Fin m → Fin n` and coin-flip directions
`ω : Fin m → Bool`, including lucky and unlucky car predicates and counts, reduction to classical
parking functions (`Combinatorics.IsParkingFunction`) under all-heads `ω = fun _ ↦ true`, and
street-reversal symmetry under `Fin.rev` and `Bool.not`.

## Main declarations

* `Papers.arxiv_2211_00536.oneWayStep`, `Papers.arxiv_2211_00536.oneWayStep_of_notMem`,
  `Papers.arxiv_2211_00536.notMem_of_oneWayStep_eq_some`,
  `Papers.arxiv_2211_00536.oneWayStep_no_jump`:
  single-car probabilistic step on `Fin n` and its barrier (no-jump) property.
* `Papers.arxiv_2211_00536.oneWayOccupiedBefore`,
  `Papers.arxiv_2211_00536.oneWayOccupiedFinal`,
  `Papers.arxiv_2211_00536.oneWayParkAt`, `Papers.arxiv_2211_00536.OneWayAllPark`,
  `Papers.arxiv_2211_00536.all_isSome_lt_iff_card_oneWayOccupiedBefore`,
  `Papers.arxiv_2211_00536.oneWayAllPark_iff_card_occupiedFinal`:
  sequential one-way execution, monotonicity, distinctness, and full-parking characterization.
* `Papers.arxiv_2211_00536.IsOneWayLucky`, `Papers.arxiv_2211_00536.IsOneWayUnlucky`,
  `Papers.arxiv_2211_00536.oneWayLuckyCount`, `Papers.arxiv_2211_00536.oneWayUnluckyCount`,
  `Papers.arxiv_2211_00536.oneWayLuckyCount_add_oneWayUnluckyCount`,
  `Papers.arxiv_2211_00536.isOneWayLucky_zero`:
  lucky and unlucky car predicates and counts on a one-way street.
* `Papers.arxiv_2211_00536.oneWayAllPark_const_true_iff_isParkingFunction`,
  `Papers.arxiv_2211_00536.oneWayParkAt_rev`, `Papers.arxiv_2211_00536.oneWayAllPark_rev`:
  classical parking function reduction at `ω = fun _ ↦ true` and street-reversal symmetry.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{sec:introduction}`, `\eqref{pigeon}`,
  `\label{subsections:lucky}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00536

open Combinatorics

/-! ### Operational one-way parking protocol -/

/-- Single-car step on a one-way street `Fin n`: parks at `pref` if `pref ∉ occ`; otherwise takes
the smallest unoccupied spot `> pref` on heads (`dir = true`) or the largest unoccupied spot
`< pref` on tails (`dir = false`), returning `none` if none exists. -/
@[expose] def oneWayStep {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) (dir : Bool) :
    Option (Fin n) :=
  if pref ∉ occ then some pref
  else if dir then
    let avail := Finset.univ.filter fun j : Fin n ↦ pref < j ∧ j ∉ occ
    if h : avail.Nonempty then some (avail.min' h) else none
  else
    let avail := Finset.univ.filter fun j : Fin n ↦ j < pref ∧ j ∉ occ
    if h : avail.Nonempty then some (avail.max' h) else none

theorem oneWayStep_def {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) (dir : Bool) :
    oneWayStep occ pref dir =
      if pref ∉ occ then some pref
      else if dir then
        let avail := Finset.univ.filter fun j : Fin n ↦ pref < j ∧ j ∉ occ
        if h : avail.Nonempty then some (avail.min' h) else none
      else
        let avail := Finset.univ.filter fun j : Fin n ↦ j < pref ∧ j ∉ occ
        if h : avail.Nonempty then some (avail.max' h) else none := by rfl

/-- An unoccupied preferred spot is taken directly regardless of the coin flip. -/
@[simp, grind =]
theorem oneWayStep_of_notMem {n : ℕ} {occ : Finset (Fin n)} {pref : Fin n} (dir : Bool)
    (h : pref ∉ occ) : oneWayStep occ pref dir = some pref := by simp [oneWayStep_def, h]

/-- Any spot returned by `oneWayStep` was previously unoccupied. -/
theorem notMem_of_oneWayStep_eq_some {n : ℕ} {occ : Finset (Fin n)} {pref : Fin n} {dir : Bool}
    {s : Fin n} (hs : oneWayStep occ pref dir = some s) : s ∉ occ := by
  rw [oneWayStep_def] at hs
  by_cases hp : pref ∈ occ
  · simp only [hp, not_true_eq_false, ↓reduceIte] at hs
    cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs <;> split_ifs at hs with h
    · injection hs with hs; exact (Finset.mem_filter.mp (hs ▸ Finset.max'_mem _ h)).2.2
    · injection hs with hs; exact (Finset.mem_filter.mp (hs ▸ Finset.min'_mem _ h)).2.2
  · simp only [hp, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hs; exact hs ▸ hp

/-- **Barrier (no-jump) property**: if `oneWayStep occ pref dir = some s` and `k ∉ occ` with
`s ≠ k`, then `pref` and `s` lie on the same side of `k`. -/
theorem oneWayStep_no_jump {n : ℕ} {occ : Finset (Fin n)} {pref : Fin n} {dir : Bool}
    {s k : Fin n} (hs : oneWayStep occ pref dir = some s) (hk : k ∉ occ) (hsk : s ≠ k) :
    (pref < k ↔ s < k) ∧ (k < pref ↔ k < s) := by
  rw [oneWayStep_def] at hs
  by_cases hp : pref ∈ occ
  · have hpk : pref ≠ k := fun h ↦ hk (h ▸ hp)
    simp only [hp, not_true_eq_false, ↓reduceIte] at hs
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs; split_ifs at hs with h
      injection hs with hs
      have hslt : s < pref := (Finset.mem_filter.mp (hs ▸ Finset.max'_mem _ h)).2.1
      have hsmax : ∀ j : Fin n, j < pref → j ∉ occ → j ≤ s := fun j hj₁ hj₂ ↦
        hs ▸ Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₁, hj₂⟩)
      refine ⟨⟨hslt.trans, fun hlt ↦ (lt_or_gt_of_ne hpk).resolve_right fun h1 ↦
        not_le_of_gt hlt (hsmax k h1 hk)⟩,
        ⟨fun hlt ↦ lt_of_le_of_ne (hsmax k hlt hk) hsk.symm, fun hlt ↦ hlt.trans hslt⟩⟩
    · simp only [↓reduceIte] at hs; split_ifs at hs with h
      injection hs with hs
      have hgt : pref < s := (Finset.mem_filter.mp (hs ▸ Finset.min'_mem _ h)).2.1
      have hsmin : ∀ j : Fin n, pref < j → j ∉ occ → s ≤ j := fun j hj₁ hj₂ ↦
        hs ▸ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₁, hj₂⟩)
      refine ⟨⟨fun hlt ↦ lt_of_le_of_ne (hsmin k hlt hk) hsk, hgt.trans⟩,
        ⟨fun hlt ↦ hlt.trans hgt, fun hlt ↦ (lt_or_gt_of_ne hpk.symm).resolve_right fun h1 ↦
          not_le_of_gt hlt (hsmin k h1 hk)⟩⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hs
    subst hs; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Sequential finset of occupied spots on a one-way street `Fin n` before step `r : ℕ`. -/
@[expose] def oneWayOccupiedBefore {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    ℕ → Finset (Fin n)
  | 0 => ∅
  | r + 1 =>
    if hr : r < m then
      match oneWayStep (oneWayOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) with
      | some s => insert s (oneWayOccupiedBefore α ω r)
      | none => oneWayOccupiedBefore α ω r
    else oneWayOccupiedBefore α ω r

@[simp, grind =]
theorem oneWayOccupiedBefore_zero {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    oneWayOccupiedBefore α ω 0 = ∅ := by rfl

theorem oneWayOccupiedBefore_succ {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : ℕ) :
    oneWayOccupiedBefore α ω (r + 1) =
      if hr : r < m then
        match oneWayStep (oneWayOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) with
        | some s => insert s (oneWayOccupiedBefore α ω r)
        | none => oneWayOccupiedBefore α ω r
      else oneWayOccupiedBefore α ω r := by rfl

/-- Final finset of occupied spots on `Fin n` after all `m` cars attempt to park. -/
@[expose] def oneWayOccupiedFinal {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    Finset (Fin n) :=
  oneWayOccupiedBefore α ω m

theorem oneWayOccupiedFinal_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    oneWayOccupiedFinal α ω = oneWayOccupiedBefore α ω m := by rfl

/-- Parking outcome of car `r : Fin m` on a one-way street `Fin n` under `α` and `ω`. -/
@[expose] def oneWayParkAt {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    Option (Fin n) :=
  oneWayStep (oneWayOccupiedBefore α ω r.1) (α r) (ω r)

theorem oneWayParkAt_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    oneWayParkAt α ω r = oneWayStep (oneWayOccupiedBefore α ω r.1) (α r) (ω r) := by rfl

@[simp]
theorem oneWayOccupiedBefore_succ_fin {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    (r : Fin m) :
    oneWayOccupiedBefore α ω (r.1 + 1) =
      match oneWayParkAt α ω r with
      | some s => insert s (oneWayOccupiedBefore α ω r.1)
      | none => oneWayOccupiedBefore α ω r.1 := by
  simp [oneWayOccupiedBefore_succ, r.2, oneWayParkAt_def]

/-- Predicate asserting that all `m` cars park on the one-way street `Fin n` under `α` and `ω`. -/
@[expose] def OneWayAllPark {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) : Prop :=
  ∀ r : Fin m, (oneWayParkAt α ω r).isSome

theorem oneWayAllPark_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    OneWayAllPark α ω = ∀ r : Fin m, (oneWayParkAt α ω r).isSome := by rfl

theorem oneWayAllPark_iff {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool} :
    OneWayAllPark α ω ↔ ∀ r : Fin m, (oneWayParkAt α ω r).isSome := by rfl

/-- Decidability instance for `OneWayAllPark`. -/
instance instDecidableOneWayAllPark {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    Decidable (OneWayAllPark α ω) :=
  decidable_of_iff (∀ r : Fin m, (oneWayParkAt α ω r).isSome) oneWayAllPark_iff.symm

/-- Monotonicity of the occupied-spot finset across steps of the one-way parking protocol. -/
theorem oneWayOccupiedBefore_mono {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    oneWayOccupiedBefore α ω r₁ ⊆ oneWayOccupiedBefore α ω r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    refine ih.trans ?_; rw [oneWayOccupiedBefore_succ]; split_ifs with hk
    · cases oneWayStep (oneWayOccupiedBefore α ω k) (α ⟨k, hk⟩) (ω ⟨k, hk⟩) with
      | none => exact Finset.Subset.refl _
      | some s => exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

/-- Once `m ≤ r`, `oneWayOccupiedBefore` stabilizes at `oneWayOccupiedFinal`. -/
theorem oneWayOccupiedBefore_eq_final_of_ge {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    {r : ℕ} (hr : m ≤ r) : oneWayOccupiedBefore α ω r = oneWayOccupiedFinal α ω := by
  induction hr with
  | refl => rfl
  | @step k hmk ih =>
    have hnot : ¬ k < m := not_lt_of_ge hmk
    rw [oneWayOccupiedBefore_succ]; simp [hnot, ih]

/-- At most `min r m` spots are occupied before step `r` on a one-way street. -/
theorem card_oneWayOccupiedBefore_le {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : ℕ) :
    (oneWayOccupiedBefore α ω r).card ≤ min r m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [oneWayOccupiedBefore_succ]; split_ifs with hr
    · rw [show min (r + 1) m = min r m + 1 by omega]
      cases oneWayStep (oneWayOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) with
      | none => exact ih.trans (Nat.le_succ _)
      | some s => exact (Finset.card_insert_le s _).trans (Nat.add_le_add_right ih 1)
    · rwa [show min (r + 1) m = min r m by omega]

/-- Distinct cars that successfully park on a one-way street occupy distinct spots. -/
theorem oneWayParkAt_ne_of_ne {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool}
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) {s₁ s₂ : Fin n}
    (h₁ : oneWayParkAt α ω r₁ = some s₁) (h₂ : oneWayParkAt α ω r₂ = some s₂) : s₁ ≠ s₂ := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂ s₁ s₂
  · exact (this (Ne.symm hne) h₂ h₁ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))).symm
  have hs₁ : s₁ ∈ oneWayOccupiedBefore α ω r₂.1 :=
    oneWayOccupiedBefore_mono α ω (Nat.succ_le_of_lt hlt) (by simp [h₁])
  exact fun heq ↦ notMem_of_oneWayStep_eq_some h₂ (heq ▸ hs₁)

/-- For `r ≤ m`, all cars `< r` park on `Fin n` iff `oneWayOccupiedBefore α ω r` has size `r`. -/
theorem all_isSome_lt_iff_card_oneWayOccupiedBefore {n m : ℕ}
    (α : Fin m → Fin n) (ω : Fin m → Bool) {r : ℕ} (hr : r ≤ m) :
    (∀ i : Fin m, i.1 < r → (oneWayParkAt α ω i).isSome) ↔
      (oneWayOccupiedBefore α ω r).card = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrm : r < m := Nat.lt_of_succ_le hr
    let i₀ : Fin m := ⟨r, hrm⟩
    have ih' := ih (le_of_lt hrm)
    have hle : (oneWayOccupiedBefore α ω r).card ≤ r := by
      have h := card_oneWayOccupiedBefore_le α ω r; rwa [min_eq_left (le_of_lt hrm)] at h
    rw [show r + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin]
    dsimp only [i₀]
    cases hp : oneWayParkAt α ω ⟨r, hrm⟩ with
    | none =>
      dsimp only
      exact ⟨fun hall ↦ absurd (hall ⟨r, hrm⟩ (Nat.lt_succ_self r)) (by simp [hp]),
        fun hcard ↦ by omega⟩
    | some s =>
      rw [Finset.card_insert_of_notMem (notMem_of_oneWayStep_eq_some hp)]
      refine ⟨fun hall ↦ congrArg (· + 1) (ih'.mp fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)),
        fun hcard i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih'.mpr (Nat.add_right_cancel hcard) i hlt
      · simp [show i = ⟨r, hrm⟩ from Fin.ext heq, hp]

/-- All `m` cars park on `Fin n` if and only if `oneWayOccupiedFinal α ω` has cardinality `m`. -/
theorem oneWayAllPark_iff_card_occupiedFinal {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    OneWayAllPark α ω ↔ (oneWayOccupiedFinal α ω).card = m := by
  rw [oneWayAllPark_iff, oneWayOccupiedFinal_def,
    ← all_isSome_lt_iff_card_oneWayOccupiedBefore α ω le_rfl]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i i.2⟩

/-- Car `r : Fin m` is *lucky* on a one-way street if `α r` is unoccupied upon arrival. -/
@[expose] def IsOneWayLucky {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) : Prop :=
  α r ∉ oneWayOccupiedBefore α ω r.1

theorem isOneWayLucky_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    IsOneWayLucky α ω r = (α r ∉ oneWayOccupiedBefore α ω r.1) := by rfl

theorem isOneWayLucky_iff {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool} {r : Fin m} :
    IsOneWayLucky α ω r ↔ α r ∉ oneWayOccupiedBefore α ω r.1 := by rfl

/-- Decidability instance for `IsOneWayLucky`. -/
instance instDecidableIsOneWayLucky {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    (r : Fin m) : Decidable (IsOneWayLucky α ω r) :=
  decidable_of_iff (α r ∉ oneWayOccupiedBefore α ω r.1) isOneWayLucky_iff.symm

/-- Car `r` is lucky on a one-way street if and only if it parks at its preferred spot `α r`. -/
theorem isOneWayLucky_iff_parkAt_eq_some {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    (r : Fin m) : IsOneWayLucky α ω r ↔ oneWayParkAt α ω r = some (α r) :=
  ⟨fun h ↦ oneWayStep_of_notMem (ω r) h, fun h ↦ notMem_of_oneWayStep_eq_some h⟩

/-- Car `r : Fin m` is *unlucky* on a one-way street if `α r` is occupied upon arrival. -/
@[expose] def IsOneWayUnlucky {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    Prop :=
  α r ∈ oneWayOccupiedBefore α ω r.1

theorem isOneWayUnlucky_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    IsOneWayUnlucky α ω r = (α r ∈ oneWayOccupiedBefore α ω r.1) := by rfl

theorem isOneWayUnlucky_iff {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool} {r : Fin m} :
    IsOneWayUnlucky α ω r ↔ α r ∈ oneWayOccupiedBefore α ω r.1 := by rfl

/-- Decidability instance for `IsOneWayUnlucky`. -/
instance instDecidableIsOneWayUnlucky {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool)
    (r : Fin m) : Decidable (IsOneWayUnlucky α ω r) :=
  decidable_of_iff (α r ∈ oneWayOccupiedBefore α ω r.1) isOneWayUnlucky_iff.symm

@[simp, grind =]
theorem not_isOneWayLucky_iff {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool} {r : Fin m} :
    ¬ IsOneWayLucky α ω r ↔ IsOneWayUnlucky α ω r := by
  simp [isOneWayLucky_iff, isOneWayUnlucky_iff]

@[simp, grind =]
theorem not_isOneWayUnlucky_iff {n m : ℕ} {α : Fin m → Fin n} {ω : Fin m → Bool} {r : Fin m} :
    ¬ IsOneWayUnlucky α ω r ↔ IsOneWayLucky α ω r := by
  simp [isOneWayLucky_iff, isOneWayUnlucky_iff]

/-- Number of lucky cars on a one-way street under `α` and `ω`. -/
@[expose] def oneWayLuckyCount {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (IsOneWayLucky α ω)).card

theorem oneWayLuckyCount_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    oneWayLuckyCount α ω = (Finset.univ.filter (IsOneWayLucky α ω)).card := by rfl

/-- Number of unlucky cars on a one-way street under `α` and `ω`. -/
@[expose] def oneWayUnluckyCount {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (IsOneWayUnlucky α ω)).card

theorem oneWayUnluckyCount_def {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    oneWayUnluckyCount α ω = (Finset.univ.filter (IsOneWayUnlucky α ω)).card := by rfl

/-- Lucky and unlucky car counts partition all `m` cars on a one-way street. -/
theorem oneWayLuckyCount_add_oneWayUnluckyCount {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    oneWayLuckyCount α ω + oneWayUnluckyCount α ω = m := by
  rw [oneWayLuckyCount_def, oneWayUnluckyCount_def,
    show Finset.univ.filter (IsOneWayUnlucky α ω) =
      Finset.univ.filter (fun r ↦ ¬ IsOneWayLucky α ω r) by ext r; simp,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The first car (`0`) enters an empty one-way street and is always lucky. -/
theorem isOneWayLucky_zero {n m : ℕ} (hm : 1 ≤ m) (α : Fin m → Fin n) (ω : Fin m → Bool) :
    IsOneWayLucky α ω ⟨0, hm⟩ := by simp [isOneWayLucky_iff]

/-! ### Classical parking function reduction and street-reversal symmetry -/

private theorem le_of_oneWayStep_true_eq_some {n : ℕ} {occ : Finset (Fin n)} {pref s : Fin n}
    (hs : oneWayStep occ pref true = some s) : pref ≤ s := by
  rw [oneWayStep_def] at hs
  by_cases hp : pref ∈ occ
  · simp only [hp, not_true_eq_false, ↓reduceIte] at hs; split_ifs at hs with h
    injection hs with hs; exact le_of_lt (Finset.mem_filter.mp (hs ▸ Finset.min'_mem _ h)).2.1
  · simp only [hp, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hs; exact hs.le

private theorem card_occupied_gt_le_prefs_gt {n : ℕ} (α : Fin n → Fin n) (ω : Fin n → Bool)
    (k : Fin n) : ∀ t : ℕ, t ≤ n → k ∉ oneWayOccupiedBefore α ω t →
      ((oneWayOccupiedBefore α ω t).filter (k < ·)).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i.1 < t ∧ k < α i).card
  | 0, _, _ => by simp
  | t + 1, ht, hk_succ => by
    have htn : t < n := Nat.lt_of_succ_le ht
    have hk_prev : k ∉ oneWayOccupiedBefore α ω t := fun hm ↦
      hk_succ (oneWayOccupiedBefore_mono α ω (Nat.le_succ t) hm)
    have ih := card_occupied_gt_le_prefs_gt α ω k t (le_of_lt htn) hk_prev
    let i₀ : Fin n := ⟨t, htn⟩
    rw [show t + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin] at hk_succ ⊢
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < t ∧ k < α i) ⊆
        Finset.univ.filter fun i : Fin n ↦ i.1 < t + 1 ∧ k < α i := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩
    cases hp : oneWayParkAt α ω i₀ with
    | none => exact ih.trans (Finset.card_le_card hsub)
    | some s =>
      rw [hp] at hk_succ
      have hsk : s ≠ k := fun h ↦ hk_succ (h ▸ Finset.mem_insert_self s _)
      rw [Finset.filter_insert]; split_ifs with hks
      · have hkα : k < α i₀ := (oneWayStep_no_jump hp hk_prev hsk).2.mpr hks
        have hi₀_not : i₀ ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < t ∧ k < α i := by simp [i₀]
        have hins_sub : insert i₀ (Finset.univ.filter fun i : Fin n ↦ i.1 < t ∧ k < α i) ⊆
            Finset.univ.filter fun i : Fin n ↦ i.1 < t + 1 ∧ k < α i := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self t, hkα⟩
          · exact hsub hi'
        exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right ih 1).trans
          ((Finset.card_insert_of_notMem hi₀_not).symm.le.trans (Finset.card_le_card hins_sub)))
      · exact ih.trans (Finset.card_le_card hsub)

/-- Under the deterministic all-heads coin sequence `fun _ ↦ true`, all `n` cars park on `Fin n`
if and only if `α` is a classical parking function (`Combinatorics.IsParkingFunction`). -/
theorem oneWayAllPark_const_true_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    OneWayAllPark α (fun _ ↦ true) ↔ IsParkingFunction α := by
  let ω₀ : Fin n → Bool := fun _ ↦ true
  constructor
  · intro hall
    let f : Fin n → Fin n := fun r ↦ (oneWayParkAt α ω₀ r).get (hall r)
    have hf : ∀ r, oneWayParkAt α ω₀ r = some (f r) := fun r ↦ (Option.some_get (hall r)).symm
    have hinj : Function.Injective f := fun r₁ r₂ hfr ↦ by
      by_contra hne; exact oneWayParkAt_ne_of_ne hne (hf r₁) (hf r₂) hfr
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    exact (isParkingFunction_iff_exists_perm_le α).mpr ⟨σ.symm, fun i ↦
      (le_of_oneWayStep_true_eq_some (hf (σ.symm i))).trans_eq (σ.apply_symm_apply i)⟩
  · intro hpf
    rw [oneWayAllPark_iff]
    by_contra hnot; push Not at hnot; obtain ⟨r, hr⟩ := hnot
    have hr' : oneWayParkAt α ω₀ r = none := Option.not_isSome_iff_eq_none.mp hr
    let occ := oneWayOccupiedBefore α ω₀ r.1
    have hge_mem : ∀ j : Fin n, α r ≤ j → j ∈ occ := fun j hj ↦ by
      by_contra hnotMem
      have hp : α r ∈ occ := by
        by_contra hn
        have hstep : oneWayParkAt α ω₀ r = some (α r) := oneWayStep_of_notMem true hn
        rw [hr'] at hstep; cases hstep
      have hlt : α r < j := lt_of_le_of_ne hj fun heq ↦ hnotMem (heq ▸ hp)
      have hne : (Finset.univ.filter fun x : Fin n ↦ α r < x ∧ x ∉ occ).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hnotMem⟩⟩
      have hstep : oneWayParkAt α ω₀ r = _ := oneWayStep_def occ (α r) true
      simp only [hp, not_true_eq_false, ↓reduceIte, hne] at hstep
      rw [hr'] at hstep; cases hstep
    have hcard_lt : occ.card < n :=
      (card_oneWayOccupiedBefore_le α ω₀ r.1).trans_lt (by have := r.2; omega)
    have hcompl_ne : (Finset.univ \ occ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
    let k : Fin n := (Finset.univ \ occ).max' hcompl_ne
    have hk_notMem : k ∉ occ := (Finset.mem_sdiff.mp (Finset.max'_mem _ hcompl_ne)).2
    have hk_lt_pref : k < α r := lt_of_not_ge fun hge ↦ hk_notMem (hge_mem k hge)
    have hgt_sub : Finset.univ.filter (fun j : Fin n ↦ k < j) = occ.filter (k < ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hkj ↦ ⟨?_, hkj⟩, fun h ↦ h.2⟩
      by_contra hnj; exact not_le_of_gt hkj
        (Finset.le_max' (Finset.univ \ occ) j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnj⟩))
    have hle_card : (Finset.univ.filter fun j : Fin n ↦ ¬ k < j).card = k.1 + 1 := by
      rw [← Finset.card_range (k.1 + 1)]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp hj).2)))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) k.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩)
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n ↦ k < j)
    rw [hle_card, Finset.card_univ, Fintype.card_fin] at htot
    have hbar := card_occupied_gt_le_prefs_gt α ω₀ k r.1 (le_of_lt r.2) hk_notMem
    rw [← hgt_sub] at hbar
    have hr_not : r ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < r.1 ∧ k < α i := by simp
    have hins : insert r (Finset.univ.filter fun i : Fin n ↦ i.1 < r.1 ∧ k < α i) ⊆
        Finset.univ.filter fun i : Fin n ↦ ¬ α i ≤ k := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with heq | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ not_le.mpr hk_lt_pref⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mpr (Finset.mem_filter.mp hi').2.2⟩
    have h1 := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hr_not] at h1
    have htot_prefs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ α i ≤ k)
    rw [Finset.card_univ, Fintype.card_fin] at htot_prefs
    have hk_pf := isParkingFunction_iff.mp hpf k
    have hk_lt_n : k.1 < (α r).1 := hk_lt_pref
    have hα_lt : (α r).1 < n := (α r).2
    omega

private theorem oneWayStep_rev_true {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    oneWayStep (occ.map ⟨Fin.rev, Fin.rev_injective⟩) pref.rev false =
      (oneWayStep occ pref true).map Fin.rev := by
  have hmem_iff : pref.rev ∈ occ.map ⟨Fin.rev, Fin.rev_injective⟩ ↔ pref ∈ occ := by simp
  rw [oneWayStep_def, oneWayStep_def]
  by_cases hp : pref ∈ occ
  · simp only [hp, hmem_iff.mpr hp, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
    let A := Finset.univ.filter fun j : Fin n ↦ pref < j ∧ j ∉ occ
    let A' := Finset.univ.filter fun j : Fin n ↦
      j < pref.rev ∧ j ∉ occ.map ⟨Fin.rev, Fin.rev_injective⟩
    have hmemA : ∀ j : Fin n, j ∈ A' ↔ j.rev ∈ A := fun j ↦ by
      simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_rev_iff,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact and_congr_right fun _ ↦ not_congr
        ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun hj ↦ ⟨j.rev, hj, Fin.rev_rev j⟩⟩
    by_cases hA : A.Nonempty
    · have hA' : A'.Nonempty := by
        obtain ⟨j, hj⟩ := hA; exact ⟨j.rev, (hmemA j.rev).mpr (by simpa using hj)⟩
      change (if h : A'.Nonempty then some (A'.max' h) else none) =
        (if h : A.Nonempty then some (A.min' h) else none).map Fin.rev
      simp only [hA, hA', ↓reduceDIte, Option.map_some, Option.some.injEq]
      exact le_antisymm
        (Finset.max'_le A' hA' _ fun j hj ↦
          Fin.le_rev_iff.mpr (Finset.min'_le A j.rev ((hmemA j).mp hj)))
        (Finset.le_max' A' (A.min' hA).rev
          (by rw [hmemA, Fin.rev_rev]; exact Finset.min'_mem A hA))
    · have hA' : ¬ A'.Nonempty := by rintro ⟨j, hj⟩; exact hA ⟨j.rev, (hmemA j).mp hj⟩
      change (if h : A'.Nonempty then some (A'.max' h) else none) =
        (if h : A.Nonempty then some (A.min' h) else none).map Fin.rev
      simp [hA, hA']
  · simp only [hp, mt hmem_iff.mp hp, not_false_eq_true, ↓reduceIte, Option.map_some]

/-- Single-step street-reversal symmetry for `oneWayStep`. -/
theorem oneWayStep_rev {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) (dir : Bool) :
    oneWayStep (occ.map ⟨Fin.rev, Fin.rev_injective⟩) pref.rev (!dir) =
      (oneWayStep occ pref dir).map Fin.rev := by
  cases dir
  · have h := congrArg (Option.map Fin.rev)
      (oneWayStep_rev_true (occ.map ⟨Fin.rev, Fin.rev_injective⟩) pref.rev)
    have hmap : (occ.map ⟨Fin.rev, Fin.rev_injective⟩).map ⟨Fin.rev, Fin.rev_injective⟩ = occ := by
      ext j; simp [Fin.rev_eq_iff]
    rw [hmap, Fin.rev_rev, Option.map_map,
      show Fin.rev ∘ Fin.rev = (id : Fin n → Fin n) from funext Fin.rev_rev, Option.map_id] at h
    exact h.symm
  · exact oneWayStep_rev_true occ pref

/-- Street-reversal equivariance of `oneWayOccupiedBefore`. -/
theorem oneWayOccupiedBefore_rev {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : ℕ) :
    oneWayOccupiedBefore (Fin.rev ∘ α) (Bool.not ∘ ω) r =
      (oneWayOccupiedBefore α ω r).map ⟨Fin.rev, Fin.rev_injective⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [oneWayOccupiedBefore_succ, oneWayOccupiedBefore_succ]; split_ifs with hr
    · dsimp only [Function.comp_apply]; rw [ih, oneWayStep_rev]
      cases oneWayStep (oneWayOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) <;>
        simp [Finset.map_insert]
    · exact ih

/-- Street-reversal equivariance of `oneWayParkAt`. -/
theorem oneWayParkAt_rev {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) (r : Fin m) :
    oneWayParkAt (Fin.rev ∘ α) (Bool.not ∘ ω) r = (oneWayParkAt α ω r).map Fin.rev := by
  rw [oneWayParkAt_def, oneWayParkAt_def, oneWayOccupiedBefore_rev]; exact oneWayStep_rev _ _ _

/-- Street-reversal equivalence for full one-way parking. -/
@[simp, grind =]
theorem oneWayAllPark_rev {n m : ℕ} (α : Fin m → Fin n) (ω : Fin m → Bool) :
    OneWayAllPark (Fin.rev ∘ α) (Bool.not ∘ ω) ↔ OneWayAllPark α ω := by
  simp [oneWayAllPark_iff, oneWayParkAt_rev]

end Papers.arxiv_2211_00536
