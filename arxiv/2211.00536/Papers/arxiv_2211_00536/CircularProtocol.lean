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

public import Papers.arxiv_2211_00536.Protocol

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Operational Circular Probabilistic Parking Protocol and Pollak Coupling

This module formalizes the sequential probabilistic parking protocol on a circular street `Fin N`
with clockwise (`dir = true`) and counterclockwise (`dir = false`) search, modular shift
equivariance under `circleShift`, lucky and unlucky car predicates and counts on the circle, and
Pollak's coupling between circular parking on `Fin (n + 1)` leaving `Fin.last n` vacant and
one-way parking on `Fin n`.

## Main declarations

* `Papers.arxiv_2211_00536.cwDist`, `Papers.arxiv_2211_00536.ccwDist`,
  `Papers.arxiv_2211_00536.circleStep`, `Papers.arxiv_2211_00536.circleOccupiedBefore`,
  `Papers.arxiv_2211_00536.circleOccupiedFinal`, `Papers.arxiv_2211_00536.circleParkAt`:
  clockwise/counterclockwise distances and sequential circular parking on `Fin N`.
* `Papers.arxiv_2211_00536.IsCircleLucky`, `Papers.arxiv_2211_00536.IsCircleUnlucky`,
  `Papers.arxiv_2211_00536.circleLuckyCount`, `Papers.arxiv_2211_00536.circleUnluckyCount`:
  lucky and unlucky car predicates and counts on a circular street.
* `Papers.arxiv_2211_00536.circleShift`, `Papers.arxiv_2211_00536.circleShiftEquiv`,
  `Papers.arxiv_2211_00536.circleParkAt_circleShift`,
  `Papers.arxiv_2211_00536.circleUnluckyCount_circleShift`:
  clockwise modular shift action on `Fin N` and shift equivariance of circular parking and unlucky
  car counts.
* `Papers.arxiv_2211_00536.last_notMem_circleOccupiedFinal_iff`,
  `Papers.arxiv_2211_00536.circleParkAt_castSucc_of_oneWayAllPark`,
  `Papers.arxiv_2211_00536.circleUnluckyCount_castSucc_of_oneWayAllPark`:
  Pollak circular-to-one-way coupling at `Fin.last n`.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{subsection:probabilityandparkingfunctions}`,
  `\label{subsections:lucky}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00536

/-! ### Operational circular parking protocol and modular shift equivariance -/

/-- Clockwise circular distance `(b - a) mod N` from spot `a` to spot `b` on `Fin N`. -/
@[expose] def cwDist {N : ℕ} (a b : Fin N) : ℕ := (b.1 + N - a.1) % N

theorem cwDist_def {N : ℕ} (a b : Fin N) : cwDist a b = (b.1 + N - a.1) % N := by rfl

/-- Counterclockwise circular distance `(a - b) mod N` from spot `a` to spot `b` on `Fin N`. -/
@[expose] def ccwDist {N : ℕ} (a b : Fin N) : ℕ := (a.1 + N - b.1) % N

theorem ccwDist_def {N : ℕ} (a b : Fin N) : ccwDist a b = (a.1 + N - b.1) % N := by rfl

/-- Counterclockwise distance from `a` to `b` equals clockwise distance from `b` to `a`. -/
theorem ccwDist_eq_cwDist {N : ℕ} (a b : Fin N) : ccwDist a b = cwDist b a := by rfl

/-- Explicit piecewise formula for clockwise distance on `Fin N`. -/
theorem cwDist_eq_ite {N : ℕ} (a b : Fin N) :
    cwDist a b = if a ≤ b then b.1 - a.1 else b.1 + N - a.1 := by
  rw [cwDist_def]; split_ifs with h
  · have hle : a.1 ≤ b.1 := h
    rw [show b.1 + N - a.1 = (b.1 - a.1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have hlt : b.1 < a.1 := not_le.mp h; exact Nat.mod_eq_of_lt (by omega)

@[simp, grind =]
theorem cwDist_self {N : ℕ} (a : Fin N) : cwDist a a = 0 := by simp [cwDist_eq_ite]

@[simp, grind =]
theorem ccwDist_self {N : ℕ} (a : Fin N) : ccwDist a a = 0 := by simp [ccwDist_eq_cwDist]

private theorem cwDist_eq_zmod_val {N : ℕ} (a b : Fin N) :
    cwDist a b = ((b.1 : ZMod N) - (a.1 : ZMod N)).val := by
  have hcast : (((b.1 + N - a.1 : ℕ) : ZMod N)) = (b.1 : ZMod N) - (a.1 : ZMod N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast, cwDist_def]

/-- Clockwise distance on `Fin N` vanishes if and only if the two spots coincide. -/
@[simp, grind =]
theorem cwDist_eq_zero_iff {N : ℕ} {a b : Fin N} : cwDist a b = 0 ↔ a = b := by
  rw [cwDist_eq_ite]; split_ifs with h
  · exact ⟨fun h0 ↦ Fin.ext (by have : a.1 ≤ b.1 := h; omega), fun heq ↦ by simp [heq]⟩
  · have hlt : b.1 < a.1 := not_le.mp h
    exact ⟨fun h0 ↦ by omega, fun heq ↦ absurd heq.le h⟩

/-- Counterclockwise distance on `Fin N` vanishes if and only if the two spots coincide. -/
@[simp, grind =]
theorem ccwDist_eq_zero_iff {N : ℕ} {a b : Fin N} : ccwDist a b = 0 ↔ a = b := by
  rw [ccwDist_eq_cwDist, cwDist_eq_zero_iff, eq_comm]

/-- For fixed `a : Fin N`, clockwise distance `cwDist a` is injective on `Fin N`. -/
theorem cwDist_injective {N : ℕ} (a : Fin N) : Function.Injective (cwDist a) := by
  have : NeZero N := ⟨a.pos.ne'⟩
  intro b₁ b₂ h; rw [cwDist_eq_zmod_val, cwDist_eq_zmod_val] at h
  have hv := congrArg ZMod.val (sub_left_injective (ZMod.val_injective N h))
  rw [ZMod.val_natCast_of_lt b₁.2, ZMod.val_natCast_of_lt b₂.2] at hv; exact Fin.ext hv

/-- For fixed `a : Fin N`, counterclockwise distance `ccwDist a` is injective on `Fin N`. -/
theorem ccwDist_injective {N : ℕ} (a : Fin N) : Function.Injective (ccwDist a) := by
  have : NeZero N := ⟨a.pos.ne'⟩
  intro b₁ b₂ h
  rw [ccwDist_eq_cwDist, ccwDist_eq_cwDist, cwDist_eq_zmod_val, cwDist_eq_zmod_val] at h
  have hv := congrArg ZMod.val (sub_right_injective (ZMod.val_injective N h))
  rw [ZMod.val_natCast_of_lt b₁.2, ZMod.val_natCast_of_lt b₂.2] at hv; exact Fin.ext hv

/-- Single-car step on a circular street `Fin N`: picks the unique `s ∈ Finset.univ \ occ`
minimizing `cwDist pref s` (`dir = true`) or `ccwDist pref s` (`dir = false`) whenever
`(Finset.univ \ occ).Nonempty`, and returns `none` if `occ = Finset.univ`. -/
@[expose] def circleStep {N : ℕ} (occ : Finset (Fin N)) (pref : Fin N) (dir : Bool) :
    Option (Fin N) :=
  let avail := Finset.univ \ occ
  if h : avail.Nonempty then
    let d : Fin N → ℕ := if dir then cwDist pref else ccwDist pref
    let m := (avail.image d).min' (h.image d)
    have hm : (avail.filter fun s ↦ d s = m).Nonempty := by
      obtain ⟨s, hs, hds⟩ := Finset.mem_image.mp (Finset.min'_mem (avail.image d) (h.image d))
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hds⟩⟩
    some ((avail.filter fun s ↦ d s = m).min' hm)
  else none

theorem circleStep_def {N : ℕ} (occ : Finset (Fin N)) (pref : Fin N) (dir : Bool) :
    circleStep occ pref dir =
      let avail := Finset.univ \ occ
      if h : avail.Nonempty then
        let d : Fin N → ℕ := if dir then cwDist pref else ccwDist pref
        let m := (avail.image d).min' (h.image d)
        have hm : (avail.filter fun s ↦ d s = m).Nonempty := by
          obtain ⟨s, hs, hds⟩ := Finset.mem_image.mp (Finset.min'_mem (avail.image d) (h.image d))
          exact ⟨s, Finset.mem_filter.mpr ⟨hs, hds⟩⟩
        some ((avail.filter fun s ↦ d s = m).min' hm)
      else none := by rfl

/-- Unique distance-minimizer characterization of `circleStep`. -/
theorem circleStep_eq_some_iff {N : ℕ} {occ : Finset (Fin N)} {pref : Fin N} {dir : Bool}
    {s : Fin N} :
    circleStep occ pref dir = some s ↔
      s ∉ occ ∧ ∀ t : Fin N, t ∉ occ →
        (if dir then cwDist pref s ≤ cwDist pref t else ccwDist pref s ≤ ccwDist pref t) := by
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hspec : ∀ {u : Fin N}, circleStep occ pref false = some u →
        u ∉ occ ∧ ∀ t : Fin N, t ∉ occ → ccwDist pref u ≤ ccwDist pref t := by
      intro u hu; rw [circleStep_def] at hu
      by_cases h : (Finset.univ \ occ).Nonempty
      · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
        have hmem := Finset.mem_filter.mp (hu ▸ Finset.min'_mem _ _)
        refine ⟨(Finset.mem_sdiff.mp hmem.1).2, fun t ht ↦ ?_⟩
        rw [hmem.2]; exact Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩))
      · simp [h] at hu
    refine ⟨hspec, fun ⟨hs, hmin⟩ ↦ ?_⟩
    have h : (Finset.univ \ occ).Nonempty := ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩
    obtain ⟨s', hs'⟩ : ∃ s', circleStep occ pref false = some s' := by rw [circleStep_def]; simp [h]
    exact ccwDist_injective pref (le_antisymm ((hspec hs').2 s hs) (hmin s' (hspec hs').1)) ▸ hs'
  · simp only [↓reduceIte]
    have hspec : ∀ {u : Fin N}, circleStep occ pref true = some u →
        u ∉ occ ∧ ∀ t : Fin N, t ∉ occ → cwDist pref u ≤ cwDist pref t := by
      intro u hu; rw [circleStep_def] at hu
      by_cases h : (Finset.univ \ occ).Nonempty
      · simp only [h, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hu
        have hmem := Finset.mem_filter.mp (hu ▸ Finset.min'_mem _ _)
        refine ⟨(Finset.mem_sdiff.mp hmem.1).2, fun t ht ↦ ?_⟩
        rw [hmem.2]; exact Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩))
      · simp [h] at hu
    refine ⟨hspec, fun ⟨hs, hmin⟩ ↦ ?_⟩
    have h : (Finset.univ \ occ).Nonempty := ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩
    obtain ⟨s', hs'⟩ : ∃ s', circleStep occ pref true = some s' := by rw [circleStep_def]; simp [h]
    exact cwDist_injective pref (le_antisymm ((hspec hs').2 s hs) (hmin s' (hspec hs').1)) ▸ hs'

/-- Any spot returned by `circleStep` was previously unoccupied. -/
theorem notMem_of_circleStep_eq_some {N : ℕ} {occ : Finset (Fin N)} {pref : Fin N} {dir : Bool}
    {s : Fin N} (hs : circleStep occ pref dir = some s) : s ∉ occ :=
  (circleStep_eq_some_iff.mp hs).1

/-- On a circular street, an unoccupied preferred spot is always taken directly. -/
@[simp, grind =]
theorem circleStep_of_notMem {N : ℕ} {occ : Finset (Fin N)} {pref : Fin N} (dir : Bool)
    (h : pref ∉ occ) : circleStep occ pref dir = some pref := by
  rw [circleStep_eq_some_iff]; refine ⟨h, fun t _ ↦ ?_⟩; cases dir <;> simp

/-- Sequential finset of occupied spots on a circular street `Fin N` before step `r : ℕ`. -/
@[expose] def circleOccupiedBefore {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    ℕ → Finset (Fin N)
  | 0 => ∅
  | r + 1 =>
    if hr : r < m then
      match circleStep (circleOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) with
      | some s => insert s (circleOccupiedBefore α ω r)
      | none => circleOccupiedBefore α ω r
    else circleOccupiedBefore α ω r

@[simp, grind =]
theorem circleOccupiedBefore_zero {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    circleOccupiedBefore α ω 0 = ∅ := by rfl

theorem circleOccupiedBefore_succ {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : ℕ) :
    circleOccupiedBefore α ω (r + 1) =
      if hr : r < m then
        match circleStep (circleOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) with
        | some s => insert s (circleOccupiedBefore α ω r)
        | none => circleOccupiedBefore α ω r
      else circleOccupiedBefore α ω r := by rfl

/-- Final finset of occupied spots on the circular street `Fin N` after all `m` cars have acted. -/
@[expose] def circleOccupiedFinal {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    Finset (Fin N) :=
  circleOccupiedBefore α ω m

theorem circleOccupiedFinal_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    circleOccupiedFinal α ω = circleOccupiedBefore α ω m := by rfl

/-- Parking outcome of car `r : Fin m` on the circular street `Fin N`. -/
@[expose] def circleParkAt {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) :
    Option (Fin N) :=
  circleStep (circleOccupiedBefore α ω r.1) (α r) (ω r)

theorem circleParkAt_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) :
    circleParkAt α ω r = circleStep (circleOccupiedBefore α ω r.1) (α r) (ω r) := by rfl

@[simp]
theorem circleOccupiedBefore_succ_fin {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    (r : Fin m) :
    circleOccupiedBefore α ω (r.1 + 1) =
      match circleParkAt α ω r with
      | some s => insert s (circleOccupiedBefore α ω r.1)
      | none => circleOccupiedBefore α ω r.1 := by
  simp [circleOccupiedBefore_succ, r.2, circleParkAt_def]

/-- Monotonicity of the occupied-spot finset across steps of the circular parking protocol. -/
theorem circleOccupiedBefore_mono {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    circleOccupiedBefore α ω r₁ ⊆ circleOccupiedBefore α ω r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    refine ih.trans ?_; rw [circleOccupiedBefore_succ]; split_ifs with hk
    · cases circleStep (circleOccupiedBefore α ω k) (α ⟨k, hk⟩) (ω ⟨k, hk⟩) with
      | none => exact Finset.Subset.refl _
      | some s => exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

/-- Car `r : Fin m` is *lucky* on `Fin N` if `α r` is unoccupied upon arrival. -/
@[expose] def IsCircleLucky {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) : Prop :=
  α r ∉ circleOccupiedBefore α ω r.1

theorem isCircleLucky_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) :
    IsCircleLucky α ω r = (α r ∉ circleOccupiedBefore α ω r.1) := by rfl

theorem isCircleLucky_iff {N m : ℕ} {α : Fin m → Fin N} {ω : Fin m → Bool} {r : Fin m} :
    IsCircleLucky α ω r ↔ α r ∉ circleOccupiedBefore α ω r.1 := by rfl

/-- Decidability instance for `IsCircleLucky`. -/
instance instDecidableIsCircleLucky {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    (r : Fin m) : Decidable (IsCircleLucky α ω r) :=
  decidable_of_iff (α r ∉ circleOccupiedBefore α ω r.1) isCircleLucky_iff.symm

/-- Car `r` is lucky on a circular street if and only if it parks at `α r`. -/
theorem isCircleLucky_iff_parkAt_eq_some {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    (r : Fin m) : IsCircleLucky α ω r ↔ circleParkAt α ω r = some (α r) :=
  ⟨fun h ↦ circleStep_of_notMem (ω r) h, fun h ↦ notMem_of_circleStep_eq_some h⟩

/-- Car `r : Fin m` is *unlucky* on `Fin N` if `α r` is occupied upon arrival. -/
@[expose] def IsCircleUnlucky {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) :
    Prop :=
  α r ∈ circleOccupiedBefore α ω r.1

theorem isCircleUnlucky_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) (r : Fin m) :
    IsCircleUnlucky α ω r = (α r ∈ circleOccupiedBefore α ω r.1) := by rfl

theorem isCircleUnlucky_iff {N m : ℕ} {α : Fin m → Fin N} {ω : Fin m → Bool} {r : Fin m} :
    IsCircleUnlucky α ω r ↔ α r ∈ circleOccupiedBefore α ω r.1 := by rfl

/-- Decidability instance for `IsCircleUnlucky`. -/
instance instDecidableIsCircleUnlucky {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    (r : Fin m) : Decidable (IsCircleUnlucky α ω r) :=
  decidable_of_iff (α r ∈ circleOccupiedBefore α ω r.1) isCircleUnlucky_iff.symm

@[simp, grind =]
theorem not_isCircleLucky_iff {N m : ℕ} {α : Fin m → Fin N} {ω : Fin m → Bool} {r : Fin m} :
    ¬ IsCircleLucky α ω r ↔ IsCircleUnlucky α ω r := by
  simp [isCircleLucky_iff, isCircleUnlucky_iff]

@[simp, grind =]
theorem not_isCircleUnlucky_iff {N m : ℕ} {α : Fin m → Fin N} {ω : Fin m → Bool} {r : Fin m} :
    ¬ IsCircleUnlucky α ω r ↔ IsCircleLucky α ω r := by
  simp [isCircleLucky_iff, isCircleUnlucky_iff]

/-- Number of lucky cars on a circular street `Fin N` under `α` and `ω`. -/
@[expose] def circleLuckyCount {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (IsCircleLucky α ω)).card

theorem circleLuckyCount_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    circleLuckyCount α ω = (Finset.univ.filter (IsCircleLucky α ω)).card := by rfl

/-- Number of unlucky cars on a circular street `Fin N` under `α` and `ω`. -/
@[expose] def circleUnluckyCount {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (IsCircleUnlucky α ω)).card

theorem circleUnluckyCount_def {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    circleUnluckyCount α ω = (Finset.univ.filter (IsCircleUnlucky α ω)).card := by rfl

/-- Lucky and unlucky car counts partition all `m` cars on a circular street. -/
theorem circleLuckyCount_add_circleUnluckyCount {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool) :
    circleLuckyCount α ω + circleUnluckyCount α ω = m := by
  rw [circleLuckyCount_def, circleUnluckyCount_def,
    show Finset.univ.filter (IsCircleUnlucky α ω) =
      Finset.univ.filter (fun r ↦ ¬ IsCircleLucky α ω r) by ext r; simp,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The first car (`0`) enters an empty circular street and is always lucky. -/
theorem isCircleLucky_zero {N m : ℕ} (hm : 1 ≤ m) (α : Fin m → Fin N) (ω : Fin m → Bool) :
    IsCircleLucky α ω ⟨0, hm⟩ := by simp [isCircleLucky_iff]

/-- Whenever `r ≤ m` and `r ≤ N`, exactly `r` spots on `Fin N` are occupied before step `r`. -/
theorem card_circleOccupiedBefore {N m : ℕ} (α : Fin m → Fin N) (ω : Fin m → Bool)
    {r : ℕ} (hrm : r ≤ m) (hrN : r ≤ N) : (circleOccupiedBefore α ω r).card = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt_m : r < m := Nat.lt_of_succ_le hrm
    have hcard := ih (le_of_lt hlt_m) (le_of_lt (Nat.lt_of_succ_le hrN))
    have hne : (Finset.univ \ circleOccupiedBefore α ω r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard]; omega
    have hex : ∃ s : Fin N,
        circleStep (circleOccupiedBefore α ω r) (α ⟨r, hlt_m⟩) (ω ⟨r, hlt_m⟩) = some s := by
      rw [circleStep_def]; simp [hne]
    obtain ⟨s, hs⟩ := hex
    simp only [circleOccupiedBefore_succ, hlt_m, ↓reduceDIte, hs,
      Finset.card_insert_of_notMem (notMem_of_circleStep_eq_some hs), hcard]

/-- Whenever `m ≤ N`, every car `r : Fin m` successfully parks on the circular street `Fin N`. -/
theorem exists_circleParkAt_eq_some {N m : ℕ} (hmN : m ≤ N) (α : Fin m → Fin N)
    (ω : Fin m → Bool) (r : Fin m) : ∃ s : Fin N, circleParkAt α ω r = some s := by
  have hcard := card_circleOccupiedBefore α ω (le_of_lt r.2) ((le_of_lt r.2).trans hmN)
  have hne : (Finset.univ \ circleOccupiedBefore α ω r.1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcard]; have := r.2; omega
  rw [circleParkAt_def, circleStep_def]; simp [hne]

/-- Whenever `m ≤ N`, `circleParkAt α ω` is injective on `Fin m`. -/
theorem circleParkAt_injective {N m : ℕ} (hmN : m ≤ N) (α : Fin m → Fin N) (ω : Fin m → Bool) :
    Function.Injective (circleParkAt α ω) := by
  intro r₁ r₂ heq; by_contra hne
  obtain ⟨s, hs₁⟩ := exists_circleParkAt_eq_some hmN α ω r₁
  have hs₂ : circleParkAt α ω r₂ = some s := heq ▸ hs₁
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this heq.symm (Ne.symm hne) hs₂ hs₁ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact notMem_of_circleStep_eq_some hs₂
    (circleOccupiedBefore_mono α ω (Nat.succ_le_of_lt hlt) (by simp [hs₁]))

/-- Whenever `m ≤ N`, exactly `m` spots are occupied after all `m` cars park on `Fin N`. -/
theorem card_circleOccupiedFinal {N m : ℕ} (hmN : m ≤ N) (α : Fin m → Fin N) (ω : Fin m → Bool) :
    (circleOccupiedFinal α ω).card = m :=
  card_circleOccupiedBefore α ω le_rfl hmN

/-- Whenever `m ≤ N`, exactly `N - m` spots remain vacant after all `m` cars park on `Fin N`. -/
theorem card_sdiff_circleOccupiedFinal {N m : ℕ} (hmN : m ≤ N) (α : Fin m → Fin N)
    (ω : Fin m → Bool) : (Finset.univ \ circleOccupiedFinal α ω).card = N - m := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_circleOccupiedFinal hmN α ω]

/-- Clockwise modular shift `a ↦ (a + k) mod N` on `Fin N`. -/
def circleShift {N : ℕ} [NeZero N] (k : ℕ) (a : Fin N) : Fin N :=
  ⟨(a.1 + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem circleShift_def {N : ℕ} [NeZero N] (k : ℕ) (a : Fin N) :
    circleShift k a = ⟨(a.1 + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

@[simp, grind =]
theorem val_circleShift {N : ℕ} [NeZero N] (k : ℕ) (a : Fin N) :
    (circleShift k a).1 = (a.1 + k) % N := by rfl

@[simp, grind =]
theorem circleShift_zero {N : ℕ} [NeZero N] (a : Fin N) : circleShift 0 a = a :=
  Fin.ext (by simp [Nat.mod_eq_of_lt a.2])

/-- Composing two clockwise modular shifts adds their shift amounts. -/
theorem circleShift_add {N : ℕ} [NeZero N] (k₁ k₂ : ℕ) (a : Fin N) :
    circleShift k₂ (circleShift k₁ a) = circleShift (k₁ + k₂) a :=
  Fin.ext (by simp [Nat.add_assoc])

/-- Bundled permutation `Equiv.Perm (Fin N)` induced by clockwise modular shift by `k`. -/
def circleShiftEquiv {N : ℕ} [NeZero N] (k : ℕ) : Equiv.Perm (Fin N) where
  toFun := circleShift k
  invFun := circleShift (N - k % N)
  left_inv a := by
    have hlt : k % N < N := Nat.mod_lt k (NeZero.pos N)
    ext; rw [val_circleShift, val_circleShift, Nat.mod_add_mod,
      show a.1 + k + (N - k % N) = a.1 + N + N * (k / N) by have := Nat.mod_add_div k N; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  right_inv a := by
    have hlt : k % N < N := Nat.mod_lt k (NeZero.pos N)
    ext; rw [val_circleShift, val_circleShift, Nat.mod_add_mod,
      show a.1 + (N - k % N) + k = a.1 + N + N * (k / N) by have := Nat.mod_add_div k N; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]

@[simp, grind =]
theorem circleShiftEquiv_apply {N : ℕ} [NeZero N] (k : ℕ) (a : Fin N) :
    circleShiftEquiv k a = circleShift k a := by rfl

/-- Clockwise modular shift `circleShift k` is injective on `Fin N`. -/
theorem circleShift_injective {N : ℕ} [NeZero N] (k : ℕ) :
    Function.Injective (circleShift k : Fin N → Fin N) := (circleShiftEquiv k).injective

@[simp, grind =]
theorem cwDist_circleShift {N : ℕ} [NeZero N] (k : ℕ) (a b : Fin N) :
    cwDist (circleShift k a) (circleShift k b) = cwDist a b := by
  rw [cwDist_eq_zmod_val, cwDist_eq_zmod_val]; congr 1
  simp only [val_circleShift, ZMod.natCast_mod, Nat.cast_add]; ring

@[simp, grind =]
theorem ccwDist_circleShift {N : ℕ} [NeZero N] (k : ℕ) (a b : Fin N) :
    ccwDist (circleShift k a) (circleShift k b) = ccwDist a b := by
  rw [ccwDist_eq_cwDist, cwDist_circleShift, ccwDist_eq_cwDist]

/-- Single-step equivariance of `circleStep` under `circleShift`. -/
theorem circleStep_circleShift {N : ℕ} [NeZero N] (k : ℕ) (occ : Finset (Fin N)) (pref : Fin N)
    (dir : Bool) :
    circleStep (occ.image (circleShift k)) (circleShift k pref) dir =
      (circleStep occ pref dir).map (circleShift k) := by
  cases hs : circleStep occ pref dir with
  | none =>
    simp only [Option.map_none]; by_contra hne
    obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨t, rfl⟩ := (circleShiftEquiv k).surjective s'
    rw [circleShiftEquiv_apply, circleStep_eq_some_iff] at hs'
    have hne_avail : (Finset.univ \ occ).Nonempty :=
      ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun ht ↦ hs'.1 (Finset.mem_image_of_mem _ ht)⟩⟩
    rw [circleStep_def] at hs; simp [hne_avail] at hs
  | some s =>
    simp only [Option.map_some]; rw [circleStep_eq_some_iff] at hs ⊢
    refine ⟨?_, fun t' ht' ↦ ?_⟩
    · rw [Finset.mem_image]; rintro ⟨a, ha, heq⟩; exact hs.1 (circleShift_injective k heq ▸ ha)
    · obtain ⟨t, rfl⟩ := (circleShiftEquiv k).surjective t'
      rw [circleShiftEquiv_apply] at ht' ⊢
      have hmin := hs.2 t fun ht ↦ ht' (Finset.mem_image_of_mem _ ht)
      cases dir <;> simpa using hmin

/-- Equivariance of `circleOccupiedBefore` under modular shift of all preferences. -/
theorem circleOccupiedBefore_circleShift {N m : ℕ} [NeZero N] (k : ℕ) (α : Fin m → Fin N)
    (ω : Fin m → Bool) (r : ℕ) :
    circleOccupiedBefore (circleShift k ∘ α) ω r =
      (circleOccupiedBefore α ω r).image (circleShift k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [circleOccupiedBefore_succ, circleOccupiedBefore_succ]; split_ifs with hr
    · dsimp only [Function.comp_apply]; rw [ih, circleStep_circleShift]
      cases circleStep (circleOccupiedBefore α ω r) (α ⟨r, hr⟩) (ω ⟨r, hr⟩) <;>
        simp [Finset.image_insert]
    · exact ih

/-- Membership characterization of `circleOccupiedBefore` under modular shift. -/
theorem mem_circleOccupiedBefore_circleShift {N m : ℕ} [NeZero N] (k : ℕ) (α : Fin m → Fin N)
    (ω : Fin m → Bool) (r : ℕ) (s : Fin N) :
    s ∈ circleOccupiedBefore (circleShift k ∘ α) ω r ↔
      s ∈ (circleOccupiedBefore α ω r).image (circleShift k) := by
  rw [circleOccupiedBefore_circleShift]

/-- Equivariance of `circleParkAt` under modular shift of all preferences. -/
theorem circleParkAt_circleShift {N m : ℕ} [NeZero N] (k : ℕ) (α : Fin m → Fin N)
    (ω : Fin m → Bool) (r : Fin m) :
    circleParkAt (circleShift k ∘ α) ω r = (circleParkAt α ω r).map (circleShift k) := by
  rw [circleParkAt_def, circleParkAt_def, circleOccupiedBefore_circleShift]
  exact circleStep_circleShift k _ _ _

/-- Modular shift invariance of `IsCircleUnlucky`. -/
@[simp, grind =]
theorem isCircleUnlucky_circleShift {N m : ℕ} [NeZero N] (k : ℕ) (α : Fin m → Fin N)
    (ω : Fin m → Bool) (r : Fin m) :
    IsCircleUnlucky (circleShift k ∘ α) ω r ↔ IsCircleUnlucky α ω r := by
  simp [isCircleUnlucky_iff, circleOccupiedBefore_circleShift, (circleShift_injective k).eq_iff]

/-- Modular shift invariance of `circleUnluckyCount`. -/
@[simp, grind =]
theorem circleUnluckyCount_circleShift {N m : ℕ} [NeZero N] (k : ℕ) (α : Fin m → Fin N)
    (ω : Fin m → Bool) :
    circleUnluckyCount (circleShift k ∘ α) ω = circleUnluckyCount α ω := by
  simp [circleUnluckyCount_def]

/-! ### Coupling between circular parking on `Fin (n + 1)` and one-way parking on `Fin n` -/

private theorem cwDist_castSucc_of_le {n : ℕ} {a b : Fin n} (h : a ≤ b) :
    cwDist a.castSucc b.castSucc = b.1 - a.1 := by
  simp [cwDist_eq_ite, Fin.castSucc_le_castSucc_iff.mpr h]

private theorem cwDist_castSucc_of_gt {n : ℕ} {a b : Fin n} (h : b < a) :
    cwDist a.castSucc b.castSucc = b.1 + (n + 1) - a.1 := by
  simp [cwDist_eq_ite, not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr h)]

/-- Single-step Pollak coupling: when all occupied circular spots lie in `occ.image Fin.castSucc`,
a car preferring `pref.castSucc` parks at `s.castSucc` if `oneWayStep occ pref dir = some s`, and
overflows to `Fin.last n` if `oneWayStep occ pref dir = none`. -/
theorem circleStep_image_castSucc {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) (dir : Bool) :
    circleStep (occ.image Fin.castSucc) pref.castSucc dir =
      match oneWayStep occ pref dir with
      | some s => some s.castSucc
      | none => some (Fin.last n) := by
  have hlast_not : Fin.last n ∉ occ.image Fin.castSucc := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
  have hmem_iff : ∀ j : Fin n, j.castSucc ∈ occ.image Fin.castSucc ↔ j ∈ occ := fun j ↦ by simp
  have hd_cw : cwDist pref.castSucc (Fin.last n) = n - pref.1 := by
    simp [cwDist_eq_ite, (Fin.castSucc_lt_last pref).le]
  have hd_ccw : cwDist (Fin.last n) pref.castSucc = pref.1 + 1 := by
    simp only [cwDist_eq_ite, not_le.mpr (Fin.castSucc_lt_last pref), ↓reduceIte, Fin.val_castSucc,
      Fin.val_last]; omega
  by_cases hp : pref ∈ occ
  · cases dir
    · rw [oneWayStep_def]; simp only [hp, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
      split_ifs with h
      · set s := (Finset.univ.filter fun j : Fin n ↦ j < pref ∧ j ∉ occ).max' h
        have hs_mem := Finset.mem_filter.mp (Finset.max'_mem _ h)
        rw [circleStep_eq_some_iff]; refine ⟨mt (hmem_iff s).mp hs_mem.2.2, fun t ht ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, ccwDist_eq_cwDist]
        rw [cwDist_castSucc_of_le hs_mem.2.1.le]
        exact Fin.lastCases (motive := fun x ↦ x ∉ occ.image Fin.castSucc →
            pref.1 - s.1 ≤ cwDist x pref.castSucc)
          (fun _ ↦ by rw [hd_ccw]; omega)
          (fun j hj' ↦ by
            have hj_not : j ∉ occ := mt (hmem_iff j).mpr hj'
            rcases lt_or_gt_of_ne (fun heq : j = pref ↦ hj_not (heq ▸ hp)) with hjlt | hjgt
            · have hjs : j.1 ≤ s.1 := Finset.le_max' _ j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hj_not⟩)
              rw [cwDist_castSucc_of_le hjlt.le]; omega
            · rw [cwDist_castSucc_of_gt hjgt]; have := j.2; omega) t ht
      · rw [circleStep_eq_some_iff]; refine ⟨hlast_not, fun t ht ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, ccwDist_eq_cwDist, hd_ccw]
        exact Fin.lastCases (motive := fun x ↦ x ∉ occ.image Fin.castSucc →
            pref.1 + 1 ≤ cwDist x pref.castSucc) (fun _ ↦ by rw [hd_ccw])
          (fun j hj' ↦ by
            have hj_not : j ∉ occ := mt (hmem_iff j).mpr hj'
            have hjgt : pref < j :=
              (lt_or_gt_of_ne (fun heq : j = pref ↦ hj_not (heq ▸ hp))).resolve_left
                fun hjlt ↦ h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt, hj_not⟩⟩
            rw [cwDist_castSucc_of_gt hjgt]; have := j.2; omega) t ht
    · rw [oneWayStep_def]; simp only [hp, not_true_eq_false, ↓reduceIte]
      split_ifs with h
      · set s := (Finset.univ.filter fun j : Fin n ↦ pref < j ∧ j ∉ occ).min' h
        have hs_mem := Finset.mem_filter.mp (Finset.min'_mem _ h)
        rw [circleStep_eq_some_iff]; refine ⟨mt (hmem_iff s).mp hs_mem.2.2, fun t ht ↦ ?_⟩
        simp only [↓reduceIte]; rw [cwDist_castSucc_of_le hs_mem.2.1.le]
        exact Fin.lastCases (motive := fun x ↦ x ∉ occ.image Fin.castSucc →
            s.1 - pref.1 ≤ cwDist pref.castSucc x)
          (fun _ ↦ by rw [hd_cw]; have := s.2; omega)
          (fun j hj' ↦ by
            have hj_not : j ∉ occ := mt (hmem_iff j).mpr hj'
            rcases lt_or_gt_of_ne (fun heq : j = pref ↦ hj_not (heq ▸ hp)) with hjlt | hjgt
            · rw [cwDist_castSucc_of_gt hjlt]; have := s.2; omega
            · have hsj : s.1 ≤ j.1 := Finset.min'_le _ j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt, hj_not⟩)
              rw [cwDist_castSucc_of_le hjgt.le]; omega) t ht
      · rw [circleStep_eq_some_iff]; refine ⟨hlast_not, fun t ht ↦ ?_⟩
        simp only [↓reduceIte, hd_cw]
        exact Fin.lastCases (motive := fun x ↦ x ∉ occ.image Fin.castSucc →
            n - pref.1 ≤ cwDist pref.castSucc x) (fun _ ↦ by rw [hd_cw])
          (fun j hj' ↦ by
            have hj_not : j ∉ occ := mt (hmem_iff j).mpr hj'
            have hjlt : j < pref :=
              (lt_or_gt_of_ne (fun heq : j = pref ↦ hj_not (heq ▸ hp))).resolve_right
                fun hjgt ↦ h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt, hj_not⟩⟩
            rw [cwDist_castSucc_of_gt hjlt]; omega) t ht
  · rw [oneWayStep_of_notMem dir hp, circleStep_of_notMem dir (mt (hmem_iff pref).mp hp)]

private theorem circleOccupiedBefore_castSucc_of_all_lt {n m : ℕ} (α₀ : Fin m → Fin n)
    (ω : Fin m → Bool) : ∀ {r : ℕ}, r ≤ m →
      (∀ i : Fin m, i.1 < r → (oneWayParkAt α₀ ω i).isSome) →
      circleOccupiedBefore (Fin.castSucc ∘ α₀) ω r =
        (oneWayOccupiedBefore α₀ ω r).image Fin.castSucc
  | 0, _, _ => by simp
  | r + 1, hrm, hall => by
    have hlt : r < m := Nat.lt_of_succ_le hrm
    have ih := circleOccupiedBefore_castSucc_of_all_lt α₀ ω (le_of_lt hlt)
      (fun i hi ↦ hall i (Nat.lt_succ_of_lt hi))
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hall ⟨r, hlt⟩ (Nat.lt_succ_self r))
    have hs' : oneWayStep (oneWayOccupiedBefore α₀ ω r) (α₀ ⟨r, hlt⟩) (ω ⟨r, hlt⟩) = some s := by
      simpa [oneWayParkAt_def] using hs
    simp only [circleOccupiedBefore_succ, oneWayOccupiedBefore_succ, hlt, ↓reduceDIte,
      Function.comp_apply, ih, circleStep_image_castSucc, hs', Finset.image_insert]

/-- When `OneWayAllPark α₀ ω` holds on `Fin n`, every car's circular parking spot under
`Fin.castSucc ∘ α₀` on `Fin (n + 1)` equals its one-way parking spot embedded via `Fin.castSucc`. -/
theorem circleParkAt_castSucc_of_oneWayAllPark {n m : ℕ} {α₀ : Fin m → Fin n}
    {ω : Fin m → Bool} (h : OneWayAllPark α₀ ω) (r : Fin m) :
    circleParkAt (Fin.castSucc ∘ α₀) ω r = (oneWayParkAt α₀ ω r).map Fin.castSucc := by
  have hocc := circleOccupiedBefore_castSucc_of_all_lt α₀ ω (le_of_lt r.2)
    fun i _ ↦ oneWayAllPark_iff.mp h i
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (oneWayAllPark_iff.mp h r)
  have hs' : oneWayStep (oneWayOccupiedBefore α₀ ω r.1) (α₀ r) (ω r) = some s := by
    rwa [← oneWayParkAt_def]
  rw [circleParkAt_def, hocc, Function.comp_apply, circleStep_image_castSucc, hs, hs',
    Option.map_some]

/-- When `OneWayAllPark α₀ ω` holds on `Fin n`, the unlucky car count on `Fin (n + 1)` under
`Fin.castSucc ∘ α₀` equals `oneWayUnluckyCount α₀ ω`. -/
theorem circleUnluckyCount_castSucc_of_oneWayAllPark {n m : ℕ} {α₀ : Fin m → Fin n}
    {ω : Fin m → Bool} (h : OneWayAllPark α₀ ω) :
    circleUnluckyCount (Fin.castSucc ∘ α₀) ω = oneWayUnluckyCount α₀ ω := by
  rw [circleUnluckyCount_def, oneWayUnluckyCount_def]; congr 1; ext r
  have hocc := circleOccupiedBefore_castSucc_of_all_lt α₀ ω (le_of_lt r.2)
    fun i _ ↦ oneWayAllPark_iff.mp h i
  simp [isCircleUnlucky_iff, isOneWayUnlucky_iff, hocc, Fin.castSucc_inj]

/-- Spot `Fin.last n` remains vacant after `m` cars park on `Fin (n + 1)` under `α` and `ω` if and
only if `α = Fin.castSucc ∘ α₀` for some `α₀ : Fin m → Fin n` satisfying `OneWayAllPark α₀ ω`. -/
theorem last_notMem_circleOccupiedFinal_iff {n m : ℕ} (α : Fin m → Fin (n + 1))
    (ω : Fin m → Bool) :
    Fin.last n ∉ circleOccupiedFinal α ω ↔
      ∃ α₀ : Fin m → Fin n, α = Fin.castSucc ∘ α₀ ∧ OneWayAllPark α₀ ω := by
  constructor
  · intro hnot
    have hne_last : ∀ r : Fin m, α r ≠ Fin.last n := fun r heq ↦ by
      have hnot_r : Fin.last n ∉ circleOccupiedBefore α ω r.1 := fun hm ↦
        hnot (circleOccupiedFinal_def α ω ▸ circleOccupiedBefore_mono α ω (le_of_lt r.2) hm)
      have hstep : circleParkAt α ω r = some (Fin.last n) := by
        rw [circleParkAt_def, heq]; exact circleStep_of_notMem (ω r) hnot_r
      exact hnot (circleOccupiedFinal_def α ω ▸
        circleOccupiedBefore_mono α ω (Nat.succ_le_of_lt r.2) (by simp [hstep]))
    let α₀ : Fin m → Fin n := fun r ↦ (α r).castPred (hne_last r)
    have hα : α = Fin.castSucc ∘ α₀ :=
      funext fun r ↦ (Fin.castSucc_castPred (α r) (hne_last r)).symm
    refine ⟨α₀, hα, ?_⟩
    rw [oneWayAllPark_iff]; by_contra hfail; push Not at hfail
    let bad := Finset.univ.filter fun r : Fin m ↦ ¬ (oneWayParkAt α₀ ω r).isSome
    have hbad_ne : bad.Nonempty := by
      obtain ⟨r, hr⟩ := hfail
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simp [hr]⟩⟩
    let r₀ : Fin m := bad.min' hbad_ne
    have hr₀_none : oneWayStep (oneWayOccupiedBefore α₀ ω r₀.1) (α₀ r₀) (ω r₀) = none := by
      have hn := (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
      simpa [oneWayParkAt_def, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hn
    have hprev : ∀ i : Fin m, i.1 < r₀.1 → (oneWayParkAt α₀ ω i).isSome := fun i hi ↦ by
      by_contra hni
      exact not_le_of_gt (show i < r₀ from hi)
        (Finset.min'_le bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩))
    have hocc := circleOccupiedBefore_castSucc_of_all_lt α₀ ω (le_of_lt r₀.2) hprev
    have hpark_last : circleParkAt α ω r₀ = some (Fin.last n) := by
      rw [hα, circleParkAt_def, hocc, Function.comp_apply, circleStep_image_castSucc, hr₀_none]
    exact hnot (circleOccupiedFinal_def α ω ▸
      circleOccupiedBefore_mono α ω (Nat.succ_le_of_lt r₀.2) (by simp [hpark_last]))
  · rintro ⟨α₀, rfl, hall⟩
    rw [circleOccupiedFinal_def,
      circleOccupiedBefore_castSucc_of_all_lt α₀ ω le_rfl (fun i _ ↦ oneWayAllPark_iff.mp hall i),
      Finset.mem_image]
    rintro ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj

@[simp, grind =]
theorem last_notMem_circleOccupiedFinal_castSucc_iff {n m : ℕ} (α₀ : Fin m → Fin n)
    (ω : Fin m → Bool) :
    Fin.last n ∉ circleOccupiedFinal (Fin.castSucc ∘ α₀) ω ↔ OneWayAllPark α₀ ω := by
  rw [last_notMem_circleOccupiedFinal_iff]
  refine ⟨?_, fun h ↦ ⟨α₀, rfl, h⟩⟩
  rintro ⟨α₁, hα, hall⟩
  have heq : α₀ = α₁ := funext fun r ↦ Fin.castSucc_inj.mp (congrFun hα r)
  exact heq ▸ hall

end Papers.arxiv_2211_00536
