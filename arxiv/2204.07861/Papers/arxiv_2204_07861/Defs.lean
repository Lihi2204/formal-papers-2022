module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

/-!
# Checker Paths, Geometry of Turns, and Finite Enumeration

This module defines the lattice-path carrier for one-dimensional quantum walks ("Feynman
checkers"): checker steps `(1, 1)` and `(-1, 1)` in `ℤ × ℤ`, finite non-empty lattice paths,
coordinate and parity invariants, the discrete intermediate value property across vertical lines,
geometric orthogonality of consecutive step vectors, turn points and turn counts, and finite
enumeration of `n`-step paths from any starting vertex.

## Main declarations

* `Papers.arxiv_2204_07861.IsCheckerStep`: diagonal step vectors `(1, 1)` and `(-1, 1)` in
  `ℤ × ℤ`.
* `Papers.arxiv_2204_07861.CheckerPath`: finite non-empty sequences of integer lattice points
  whose consecutive differences are valid checker steps.
* `Papers.arxiv_2204_07861.IntVecOrthogonal`,
  `Papers.arxiv_2204_07861.CheckerPath.IsTurnIndex`,
  `Papers.arxiv_2204_07861.CheckerPath.IsTurnPoint`,
  `Papers.arxiv_2204_07861.CheckerPath.turns`: geometric orthogonality of consecutive
  displacements and turn counting along a checker path.
* `Papers.arxiv_2204_07861.singletonPath`,
  `Papers.arxiv_2204_07861.CheckerPath.snocStep`,
  `Papers.arxiv_2204_07861.pathsFrom`: inductive construction and finite set of all `n`-step
  checker paths from a given lattice point.

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`), model definition section
  (L81–134) and  (L124–134).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_07861

/-! ### Checker steps and lattice paths -/

/-- A vector in `ℤ × ℤ` is a valid diagonal checker move if it equals `(1, 1)` (right-up) or
`(-1, 1)` (left-up). -/
def IsCheckerStep (v : ℤ × ℤ) : Prop :=
  v = (1, 1) ∨ v = (-1, 1)

theorem isCheckerStep_def (v : ℤ × ℤ) :
    IsCheckerStep v ↔ v = (1, 1) ∨ v = (-1, 1) := by
  rfl

/-- Decidability of `IsCheckerStep`. -/
instance instDecidablePredIsCheckerStep : DecidablePred IsCheckerStep :=
  fun v ↦ decidable_of_iff (v = (1, 1) ∨ v = (-1, 1)) (by rw [isCheckerStep_def])

@[simp]
theorem isCheckerStep_one_one : IsCheckerStep (1, 1) :=
  Or.inl rfl

@[simp]
theorem isCheckerStep_neg_one_one : IsCheckerStep (-1, 1) :=
  Or.inr rfl

theorem isCheckerStep_iff_coords {v : ℤ × ℤ} :
    IsCheckerStep v ↔ (v.1 = 1 ∨ v.1 = -1) ∧ v.2 = 1 := by
  rcases v with ⟨x, y⟩
  simp [IsCheckerStep, Prod.ext_iff]
  tauto

theorem IsCheckerStep.snd_eq_one {v : ℤ × ℤ} (hv : IsCheckerStep v) : v.2 = 1 :=
  (isCheckerStep_iff_coords.mp hv).2

theorem IsCheckerStep.fst_cases {v : ℤ × ℤ} (hv : IsCheckerStep v) :
    v.1 = 1 ∨ v.1 = -1 :=
  (isCheckerStep_iff_coords.mp hv).1

theorem IsCheckerStep.abs_fst_eq_one {v : ℤ × ℤ} (hv : IsCheckerStep v) : |v.1| = 1 := by
  rcases hv.fst_cases with h | h <;> simp [h]

theorem isCheckerStep_neg_fst {x y : ℤ} :
    IsCheckerStep (-x, y) ↔ IsCheckerStep (x, y) := by
  simp only [isCheckerStep_iff_coords]
  omega

/-- A checker path is a finite non-empty sequence of integer points in the plane `ℤ × ℤ` such
that the displacement vector from each point (except the last) to the next is `(1, 1)` or
`(-1, 1)`. -/
@[ext]
structure CheckerPath where
  /-- Ordered list of visited lattice points in `ℤ × ℤ`. -/
  pts : List (ℤ × ℤ)
  /-- A checker path has at least an initial point. -/
  pts_ne_nil : pts ≠ []
  /-- Each consecutive displacement vector is a valid diagonal checker step. -/
  valid_step : ∀ k (hk : k + 1 < pts.length), IsCheckerStep (pts[k + 1] - pts[k])
  deriving DecidableEq

namespace CheckerPath

@[simp]
theorem length_pts_pos (s : CheckerPath) : 0 < s.pts.length :=
  List.length_pos_of_ne_nil s.pts_ne_nil

/-- The number of moves (steps) in a checker path. -/
def stepsCount (s : CheckerPath) : ℕ :=
  s.pts.length - 1

theorem stepsCount_def (s : CheckerPath) : s.stepsCount = s.pts.length - 1 := by
  rfl

theorem length_pts_eq (s : CheckerPath) : s.pts.length = s.stepsCount + 1 := by
  have h := s.length_pts_pos
  have hs := s.stepsCount_def
  omega

/-- Initial lattice point of a checker path. -/
def startPt (s : CheckerPath) : ℤ × ℤ :=
  s.pts[0]'(s.length_pts_pos)

theorem startPt_def (s : CheckerPath) : s.startPt = s.pts[0]'(s.length_pts_pos) := by
  rfl

/-- Final lattice point of a checker path. -/
def endPt (s : CheckerPath) : ℤ × ℤ :=
  s.pts[s.pts.length - 1]'(Nat.sub_lt s.length_pts_pos Nat.one_pos)

theorem endPt_def (s : CheckerPath) :
    s.endPt = s.pts[s.pts.length - 1]'(Nat.sub_lt s.length_pts_pos Nat.one_pos) := by
  rfl

theorem endPt_eq_getElem_stepsCount (s : CheckerPath) :
    s.endPt = s.pts[s.stepsCount]'(by rw [s.length_pts_eq]; omega) := by
  simp only [endPt_def, stepsCount_def]

theorem getElem_zero_eq_startPt (s : CheckerPath) :
    s.pts[0]'(s.length_pts_pos) = s.startPt := by
  rfl

theorem step_snd_eq_one (s : CheckerPath) {k : ℕ} (hk : k + 1 < s.pts.length) :
    (s.pts[k + 1]).2 - (s.pts[k]).2 = 1 := by
  have hv := (s.valid_step k hk).snd_eq_one
  simpa using hv

theorem step_fst_cases (s : CheckerPath) {k : ℕ} (hk : k + 1 < s.pts.length) :
    (s.pts[k + 1]).1 - (s.pts[k]).1 = 1 ∨ (s.pts[k + 1]).1 - (s.pts[k]).1 = -1 := by
  have hv := (s.valid_step k hk).fst_cases
  simpa using hv

@[simp]
theorem pts_snd_eq (s : CheckerPath) (k : ℕ) (hk : k < s.pts.length) :
    (s.pts[k]).2 = s.startPt.2 + (k : ℤ) := by
  induction k with
  | zero =>
    rw [← startPt_def]
    simp
  | succ k ih =>
    have hk' : k < s.pts.length := Nat.lt_of_succ_lt hk
    have hstep := s.step_snd_eq_one hk
    have ih' := ih hk'
    omega

@[simp]
theorem endPt_snd_eq (s : CheckerPath) :
    s.endPt.2 = s.startPt.2 + (s.stepsCount : ℤ) := by
  rw [s.endPt_eq_getElem_stepsCount,
    s.pts_snd_eq s.stepsCount (by rw [s.length_pts_eq]; omega)]

/-- Every point on a checker path has a distinct vertical coordinate, so `s.pts` has no
duplicates. -/
theorem pts_nodup (s : CheckerPath) : s.pts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fin.mk.injEq]
  have hi2 := s.pts_snd_eq i hi
  have hj2 := s.pts_snd_eq j hj
  have heq : (s.pts[i]).2 = (s.pts[j]).2 := congrArg Prod.snd hij
  omega

/-- Parity invariant along a checker path: `x + y` mod 2 is constant across all visited points. -/
theorem pts_coord_sum_even_sub (s : CheckerPath) (k : ℕ) (hk : k < s.pts.length) :
    Even (((s.pts[k]).1 + (s.pts[k]).2) - (s.startPt.1 + s.startPt.2)) := by
  induction k with
  | zero =>
    rw [← startPt_def]
    simp
  | succ k ih =>
    have hk' : k < s.pts.length := Nat.lt_of_succ_lt hk
    rcases ih hk' with ⟨m, hm⟩
    have hsy := s.step_snd_eq_one hk
    rcases s.step_fst_cases hk with hsx | hsx
    · refine ⟨m + 1, ?_⟩
      omega
    · refine ⟨m, ?_⟩
      omega

theorem endPt_coord_sum_even_sub (s : CheckerPath) :
    Even ((s.endPt.1 + s.endPt.2) - (s.startPt.1 + s.startPt.2)) := by
  rw [s.endPt_eq_getElem_stepsCount]
  exact s.pts_coord_sum_even_sub s.stepsCount (by rw [s.length_pts_eq]; omega)

/-- Discrete intermediate value property: if a checker path avoids `x = x₀` on an index interval
`[a, b]`, then all horizontal coordinates on `[a, b]` lie strictly on the same side of `x₀`. -/
theorem fst_lt_iff_of_forall_ne (s : CheckerPath) {a b : ℕ} {x₀ : ℤ}
    (hab : a ≤ b) (hb : b < s.pts.length)
    (hne : ∀ k (hk : k < s.pts.length), a ≤ k → k ≤ b → (s.pts[k]).1 ≠ x₀) :
    (s.pts[a]'(Nat.lt_of_le_of_lt hab hb)).1 < x₀ ↔ (s.pts[b]'hb).1 < x₀ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    have hk_lt : k < s.pts.length := Nat.lt_of_succ_lt hb
    have ih' := ih hk_lt (fun j hj hja hjk ↦ hne j hj hja (Nat.le_succ_of_le hjk))
    rw [ih']
    have hnek : (s.pts[k]'hk_lt).1 ≠ x₀ := hne k hk_lt hak (Nat.le_succ k)
    have hnek1 : (s.pts[k + 1]'hb).1 ≠ x₀ := hne (k + 1) hb (Nat.le_succ_of_le hak) (le_refl _)
    rcases s.step_fst_cases hb with hsx | hsx <;> omega

theorem mem_pts_iff_getElem_of_startPt_zero {s : CheckerPath} (h0 : s.startPt = (0, 0))
    (x : ℤ) (k : ℕ) :
    (x, (k : ℤ)) ∈ s.pts ↔ ∃ hk : k < s.pts.length, s.pts[k]'hk = (x, (k : ℤ)) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hpt⟩
    have hi2 := s.pts_snd_eq i hi
    rw [h0] at hi2
    have hik : i = k := by
      have h2 : (s.pts[i]'hi).2 = (k : ℤ) := congrArg Prod.snd hpt
      omega
    subst hik
    exact ⟨hi, hpt⟩
  · rintro ⟨hk, hpt⟩
    exact ⟨k, hk, hpt⟩

/-- For a checker path starting at `(0, 0)`, passing through `(1, 1)` is equivalent to having at
least one move and its first move going to `(1, 1)`. -/
theorem mem_one_one_iff {s : CheckerPath} (h0 : s.startPt = (0, 0)) :
    ((1 : ℤ), (1 : ℤ)) ∈ s.pts ↔ ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1) :=
  s.mem_pts_iff_getElem_of_startPt_zero h0 1 1

end CheckerPath

/-! ### Turns and orthogonality -/

/-- Two integer lattice vectors in `ℤ × ℤ` are orthogonal when their standard Euclidean dot
product vanishes. -/
def IntVecOrthogonal (u v : ℤ × ℤ) : Prop :=
  u.1 * v.1 + u.2 * v.2 = 0

@[simp]
theorem intVecOrthogonal_iff (u v : ℤ × ℤ) :
    IntVecOrthogonal u v ↔ u.1 * v.1 + u.2 * v.2 = 0 := by
  rfl

/-- Decidability of `IntVecOrthogonal`. -/
instance instDecidableIntVecOrthogonal (u v : ℤ × ℤ) : Decidable (IntVecOrthogonal u v) :=
  decidable_of_iff (u.1 * v.1 + u.2 * v.2 = 0) (by rw [intVecOrthogonal_iff])

namespace CheckerPath

/-- An interior index `k` (`0 < k` and `k + 1 < s.pts.length`) of `s` is a turn index if the
vector connecting `s.pts[k]` to the previous point `s.pts[k - 1]` is orthogonal to the vector
connecting `s.pts[k]` to the next point `s.pts[k + 1]`. -/
def IsTurnIndex (s : CheckerPath) (k : ℕ) : Prop :=
  ∃ (hk₀ : 0 < k) (hk₁ : k + 1 < s.pts.length),
    IntVecOrthogonal
      (s.pts[k - 1]'(by omega) - s.pts[k]'(Nat.lt_of_succ_lt hk₁))
      (s.pts[k + 1]'hk₁ - s.pts[k]'(Nat.lt_of_succ_lt hk₁))

theorem isTurnIndex_def (s : CheckerPath) (k : ℕ) :
    s.IsTurnIndex k ↔
      ∃ (hk₀ : 0 < k) (hk₁ : k + 1 < s.pts.length),
        IntVecOrthogonal
          (s.pts[k - 1]'(by omega) - s.pts[k]'(Nat.lt_of_succ_lt hk₁))
          (s.pts[k + 1]'hk₁ - s.pts[k]'(Nat.lt_of_succ_lt hk₁)) := by
  rfl

/-- Decidability of `IsTurnIndex`. -/
instance instDecidablePredIsTurnIndex (s : CheckerPath) : DecidablePred s.IsTurnIndex := fun k ↦
  if hk₀ : 0 < k then
    if hk₁ : k + 1 < s.pts.length then
      decidable_of_iff
        (IntVecOrthogonal
          (s.pts[k - 1]'(by omega) - s.pts[k]'(Nat.lt_of_succ_lt hk₁))
          (s.pts[k + 1]'hk₁ - s.pts[k]'(Nat.lt_of_succ_lt hk₁)))
        (by
          rw [isTurnIndex_def]
          exact ⟨fun h ↦ ⟨hk₀, hk₁, h⟩, fun ⟨_, _, h⟩ ↦ h⟩)
    else isFalse (by rw [isTurnIndex_def]; exact fun ⟨_, h, _⟩ ↦ hk₁ h)
  else isFalse (by rw [isTurnIndex_def]; exact fun ⟨h, _, _⟩ ↦ hk₀ h)

/-- An interior index `k` is a turn if and only if the horizontal coordinates immediately before
and after `k` coincide (equivalently, the step direction reverses at `k`). -/
theorem isTurnIndex_iff_fst_eq (s : CheckerPath) {k : ℕ}
    (hk₀ : 0 < k) (hk₁ : k + 1 < s.pts.length) :
    s.IsTurnIndex k ↔
      (s.pts[k + 1]'hk₁).1 = (s.pts[k - 1]'(by omega)).1 := by
  have hk_prev : (k - 1) + 1 < s.pts.length := by omega
  have hprev_eq : (k - 1) + 1 = k := by omega
  have h1y := s.step_snd_eq_one hk_prev
  have h2y := s.step_snd_eq_one hk₁
  have h1x := s.step_fst_cases hk_prev
  have h2x := s.step_fst_cases hk₁
  simp only [isTurnIndex_def, intVecOrthogonal_iff, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨_, _, horth⟩
    rcases h1x with h1x | h1x <;> rcases h2x with h2x | h2x <;>
      · simp only [hprev_eq] at h1x h1y
        nlinarith
  · intro hxeq
    refine ⟨hk₀, hk₁, ?_⟩
    rcases h1x with h1x | h1x <;> rcases h2x with h2x | h2x <;>
      · simp only [hprev_eq] at h1x h1y
        nlinarith

/-- A lattice point `p` is a turn point of `s` if it is an interior vertex of `s` at which the
incoming and outgoing displacement vectors are orthogonal. -/
def IsTurnPoint (s : CheckerPath) (p : ℤ × ℤ) : Prop :=
  ∃ k, s.IsTurnIndex k ∧ ∃ hk : k < s.pts.length, s.pts[k]'hk = p

theorem isTurnPoint_def (s : CheckerPath) (p : ℤ × ℤ) :
    s.IsTurnPoint p ↔ ∃ k, s.IsTurnIndex k ∧ ∃ hk : k < s.pts.length, s.pts[k]'hk = p := by
  rfl

/-- Decidability of `IsTurnPoint`. -/
instance instDecidablePredIsTurnPoint (s : CheckerPath) : DecidablePred s.IsTurnPoint := fun p ↦
  decidable_of_iff
    (∃ k ∈ Finset.range s.pts.length, ∃ hk : k < s.pts.length,
      s.IsTurnIndex k ∧ s.pts[k]'hk = p)
    (by
      rw [isTurnPoint_def]
      exact ⟨fun ⟨k, _, hk, ht, hp⟩ ↦ ⟨k, ht, hk, hp⟩,
        fun ⟨k, ht, hk, hp⟩ ↦ ⟨k, Finset.mem_range.mpr hk, hk, ht, hp⟩⟩)

/-- Total number of turns along a checker path `s`. -/
def turns (s : CheckerPath) : ℕ :=
  ((Finset.range s.pts.length).filter s.IsTurnIndex).card

theorem turns_def (s : CheckerPath) :
    s.turns = ((Finset.range s.pts.length).filter s.IsTurnIndex).card := by
  rfl

theorem turns_eq_card_Ioo (s : CheckerPath) :
    s.turns = ((Finset.Ioo 0 s.stepsCount).filter s.IsTurnIndex).card := by
  rw [turns_def]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, s.length_pts_eq]
  constructor
  · rintro ⟨_, hk⟩
    rcases hk with ⟨hk₀, hk₁, horth⟩
    rw [s.length_pts_eq] at hk₁
    exact ⟨⟨hk₀, by omega⟩, ⟨hk₀, by rw [s.length_pts_eq]; exact hk₁, horth⟩⟩
  · rintro ⟨⟨hk₀, hk₁⟩, ht⟩
    exact ⟨by omega, ht⟩

/-- Counting turn indices coincides with counting turn points in `s.pts` since `s.pts` has no
duplicate vertices. -/
theorem turns_eq_card_turnPoints (s : CheckerPath) :
    s.turns = (s.pts.toFinset.filter s.IsTurnPoint).card := by
  rw [turns_def]
  refine Finset.card_bij
    (fun k hk ↦ s.pts[k]'(Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hkt⟩
    have hk_lt : k < s.pts.length := Finset.mem_range.mp hkr
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.getElem_mem hk_lt), ⟨k, hkt, hk_lt, rfl⟩⟩
  · intro i hi j hj hij
    have hi_lt : i < s.pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj_lt : j < s.pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hnodup := List.nodup_iff_injective_getElem.mp s.pts_nodup
    exact Fin.mk.inj (hnodup (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hij)
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨k, hkt, hk_lt, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hkt⟩, rfl⟩

end CheckerPath

/-! ### Path constructors and finite enumeration -/

/-- The zero-step checker path consisting of a single lattice point `p₀`. -/
def singletonPath (p₀ : ℤ × ℤ) : CheckerPath where
  pts := [p₀]
  pts_ne_nil := List.cons_ne_nil p₀ []
  valid_step k hk := by simp at hk

theorem singletonPath_pts (p₀ : ℤ × ℤ) : (singletonPath p₀).pts = [p₀] := by
  rfl

@[simp]
theorem mem_singletonPath_pts (p p₀ : ℤ × ℤ) : p ∈ (singletonPath p₀).pts ↔ p = p₀ := by
  simp [singletonPath_pts]

@[simp]
theorem singletonPath_startPt (p₀ : ℤ × ℤ) : (singletonPath p₀).startPt = p₀ := by
  rfl

@[simp]
theorem singletonPath_endPt (p₀ : ℤ × ℤ) : (singletonPath p₀).endPt = p₀ := by
  rfl

@[simp]
theorem singletonPath_stepsCount (p₀ : ℤ × ℤ) : (singletonPath p₀).stepsCount = 0 := by
  rfl

@[simp]
theorem singletonPath_turns (p₀ : ℤ × ℤ) : (singletonPath p₀).turns = 0 := by
  simp [CheckerPath.turns_eq_card_Ioo]

/-- Append one valid diagonal step `v` to the end of a checker path `s`. -/
def CheckerPath.snocStep (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v) : CheckerPath where
  pts := s.pts ++ [s.endPt + v]
  pts_ne_nil := by simp
  valid_step k hk := by
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hk_lt : k + 1 < s.pts.length
    · rw [List.getElem_append_left hk_lt,
        List.getElem_append_left (Nat.lt_of_succ_lt hk_lt)]
      exact s.valid_step k hk_lt
    · have hk_eq : k = s.pts.length - 1 := by
        have hpos := s.length_pts_pos
        omega
      subst hk_eq
      have hlast : s.pts.length - 1 + 1 = s.pts.length := Nat.sub_add_cancel s.length_pts_pos
      simp only [hlast, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton, List.getElem_append_left (Nat.sub_lt s.length_pts_pos Nat.one_pos),
        ← s.endPt_def, add_sub_cancel_left]
      exact hv

theorem CheckerPath.snocStep_pts (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v) :
    (s.snocStep v hv).pts = s.pts ++ [s.endPt + v] := by
  rfl

@[simp]
theorem CheckerPath.mem_snocStep_pts (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v)
    (p : ℤ × ℤ) :
    p ∈ (s.snocStep v hv).pts ↔ p ∈ s.pts ∨ p = s.endPt + v := by
  simp [CheckerPath.snocStep_pts]

@[simp]
theorem CheckerPath.snocStep_startPt (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v) :
    (s.snocStep v hv).startPt = s.startPt := by
  simp [CheckerPath.snocStep_pts, CheckerPath.startPt_def,
    List.getElem_append_left s.length_pts_pos]

@[simp]
theorem CheckerPath.snocStep_endPt (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v) :
    (s.snocStep v hv).endPt = s.endPt + v := by
  simp [CheckerPath.snocStep_pts, CheckerPath.endPt_def]

@[simp]
theorem CheckerPath.snocStep_stepsCount (s : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v) :
    (s.snocStep v hv).stepsCount = s.stepsCount + 1 := by
  have hpos := s.length_pts_pos
  simp [CheckerPath.snocStep_pts, CheckerPath.stepsCount_def]
  omega

@[simp]
theorem singletonPath_snocStep_turns (p₀ v : ℤ × ℤ) (hv : IsCheckerStep v) :
    ((singletonPath p₀).snocStep v hv).turns = 0 := by
  have hIoo : Finset.Ioo 0 (((singletonPath p₀).snocStep v hv).stepsCount) = ∅ := by
    ext k
    simp only [CheckerPath.snocStep_stepsCount, singletonPath_stepsCount, zero_add,
      Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  rw [CheckerPath.turns_eq_card_Ioo, hIoo]
  simp

@[simp]
theorem CheckerPath.snocStep_snocStep_turns (s : CheckerPath) (u v : ℤ × ℤ)
    (hu : IsCheckerStep u) (hv : IsCheckerStep v) :
    ((s.snocStep u hu).snocStep v hv).turns =
      if u = v then (s.snocStep u hu).turns else (s.snocStep u hu).turns + 1 := by
  let s₁ := s.snocStep u hu
  let s₂ := s₁.snocStep v hv
  have hs₁_sc : s₁.stepsCount = s.stepsCount + 1 := s.snocStep_stepsCount u hu
  have hs₂_sc : s₂.stepsCount = s₁.stepsCount + 1 := s₁.snocStep_stepsCount v hv
  have hs₁_pos : 0 < s₁.stepsCount := by omega
  rw [s₂.turns_eq_card_Ioo, s₁.turns_eq_card_Ioo, hs₂_sc]
  have hIoo :
      Finset.Ioo 0 (s₁.stepsCount + 1) =
        insert s₁.stepsCount (Finset.Ioo 0 s₁.stepsCount) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  have hnotMem : s₁.stepsCount ∉ Finset.Ioo 0 s₁.stepsCount := by simp
  rw [hIoo, Finset.filter_insert]
  have hfilt_eq :
      (Finset.Ioo 0 s₁.stepsCount).filter s₂.IsTurnIndex =
        (Finset.Ioo 0 s₁.stepsCount).filter s₁.IsTurnIndex := by
    refine Finset.filter_congr fun k hk ↦ ?_
    rcases Finset.mem_Ioo.mp hk with ⟨hk₀, hk₁⟩
    have hk₁_len : k + 1 < s₁.pts.length := by rw [s₁.length_pts_eq]; omega
    have hk₂_len : k + 1 < s₂.pts.length := by rw [s₂.length_pts_eq]; omega
    rw [s₂.isTurnIndex_iff_fst_eq hk₀ hk₂_len, s₁.isTurnIndex_iff_fst_eq hk₀ hk₁_len]
    have h1 : s₂.pts[k + 1]'hk₂_len = s₁.pts[k + 1]'hk₁_len := by
      simp only [s₂, CheckerPath.snocStep_pts, List.getElem_append_left hk₁_len]
    have h2 : s₂.pts[k - 1]'(by omega) = s₁.pts[k - 1]'(by omega) := by
      have hk_prev : k - 1 < s₁.pts.length := by omega
      simp only [s₂, CheckerPath.snocStep_pts, List.getElem_append_left hk_prev]
    rw [h1, h2]
  rw [hfilt_eq]
  have hlast_turn : s₂.IsTurnIndex s₁.stepsCount ↔ u ≠ v := by
    have hk₂_len : s₁.stepsCount + 1 < s₂.pts.length := by rw [s₂.length_pts_eq]; omega
    rw [s₂.isTurnIndex_iff_fst_eq hs₁_pos hk₂_len]
    have hp_next : s₂.pts[s₁.stepsCount + 1]'hk₂_len = s.endPt + u + v := by
      have h1 : s₂.pts[s₁.stepsCount + 1]'hk₂_len = s₂.pts[s₂.stepsCount]'(by
          rw [s₂.length_pts_eq]; omega) := by
        congr 1
        exact hs₂_sc.symm
      rw [h1, ← s₂.endPt_eq_getElem_stepsCount]
      simp [s₂, s₁]
    have hp_prev : s₂.pts[s₁.stepsCount - 1]'(by omega) = s.endPt := by
      have hidx : s₁.stepsCount - 1 = s.stepsCount := by omega
      have hk_s : s.stepsCount < s.pts.length := by rw [s.length_pts_eq]; omega
      have hk_s1 : s.stepsCount < s₁.pts.length := by rw [s₁.length_pts_eq]; omega
      simp only [hidx]
      have h1 : s₂.pts[s.stepsCount]'(by omega) = s₁.pts[s.stepsCount]'hk_s1 := by
        simp only [s₂, CheckerPath.snocStep_pts, List.getElem_append_left hk_s1]
      have h2 : s₁.pts[s.stepsCount]'hk_s1 = s.pts[s.stepsCount]'hk_s := by
        simp only [s₁, CheckerPath.snocStep_pts, List.getElem_append_left hk_s]
      rw [h1, h2, ← s.endPt_eq_getElem_stepsCount]
    rw [hp_next, hp_prev]
    rcases u with ⟨ux, uy⟩
    rcases v with ⟨vx, vy⟩
    rcases isCheckerStep_iff_coords.mp hu with ⟨rfl | rfl, rfl⟩ <;>
      rcases isCheckerStep_iff_coords.mp hv with ⟨rfl | rfl, rfl⟩ <;>
      simp <;> omega
  by_cases huv : u = v
  · simp [huv, hlast_turn]
  · have ht : s₂.IsTurnIndex s₁.stepsCount := hlast_turn.mpr huv
    simp only [huv, ↓reduceIte, ht]
    rw [Finset.card_insert_of_notMem (fun hm ↦ hnotMem (Finset.mem_filter.mp hm).1)]

/-- Finite set of all `n`-step checker paths starting from `p₀`. -/
def pathsFrom (p₀ : ℤ × ℤ) : ℕ → Finset CheckerPath
  | 0 => {singletonPath p₀}
  | n + 1 =>
    (pathsFrom p₀ n).biUnion fun s ↦
      {s.snocStep (1, 1) isCheckerStep_one_one, s.snocStep (-1, 1) isCheckerStep_neg_one_one}

@[simp]
theorem pathsFrom_zero (p₀ : ℤ × ℤ) : pathsFrom p₀ 0 = {singletonPath p₀} := by
  rfl

theorem pathsFrom_succ (p₀ : ℤ × ℤ) (n : ℕ) :
    pathsFrom p₀ (n + 1) =
      (pathsFrom p₀ n).biUnion fun s ↦
        {s.snocStep (1, 1) isCheckerStep_one_one,
         s.snocStep (-1, 1) isCheckerStep_neg_one_one} := by
  rfl

private theorem eq_singletonPath_of_stepsCount_zero {s : CheckerPath} (hs : s.stepsCount = 0) :
    s = singletonPath s.startPt := by
  ext1
  have hlen : s.pts.length = 1 := by
    rw [s.length_pts_eq, hs]
  rcases s1 : s.pts with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact absurd s1 s.pts_ne_nil
  · simp [singletonPath_pts, CheckerPath.startPt_def, s1]
  · simp [s1] at hlen

private theorem dropLast_checkerPath (s : CheckerPath) (hs : 0 < s.stepsCount) :
    ∃ (s' : CheckerPath) (v : ℤ × ℤ) (hv : IsCheckerStep v),
      s = s'.snocStep v hv ∧ s'.startPt = s.startPt ∧ s'.stepsCount = s.stepsCount - 1 := by
  have hlen2 : 2 ≤ s.pts.length := by
    have := s.length_pts_eq
    omega
  let initPts := s.pts.dropLast
  have hinit_len : initPts.length = s.pts.length - 1 := List.length_dropLast
  have hinit_pos : 0 < initPts.length := by omega
  let s' : CheckerPath :=
    { pts := initPts
      pts_ne_nil := List.ne_nil_of_length_pos hinit_pos
      valid_step := fun k hk ↦ by
        rw [hinit_len] at hk
        have hk' : k + 1 < s.pts.length := by omega
        simpa [initPts, List.getElem_dropLast] using s.valid_step k hk' }
  have hlast_idx : s.pts.length - 2 + 1 < s.pts.length := by omega
  let v := s.pts[s.pts.length - 2 + 1]'hlast_idx - s.pts[s.pts.length - 2]'(by omega)
  have hv : IsCheckerStep v := s.valid_step (s.pts.length - 2) hlast_idx
  refine ⟨s', v, hv, ?_, ?_, ?_⟩
  · ext1
    rw [CheckerPath.snocStep_pts]
    have hend : s'.endPt + v = s.pts.getLast s.pts_ne_nil := by
      have hs'_end : s'.endPt = s.pts[s.pts.length - 2]'(by omega) := by
        simp only [s', initPts, CheckerPath.endPt_def, hinit_len, List.getElem_dropLast]
        congr 1
      have hgetLast : s.pts.getLast s.pts_ne_nil = s.pts[s.pts.length - 2 + 1]'hlast_idx := by
        rw [List.getLast_eq_getElem s.pts_ne_nil]
        congr 1
        omega
      rw [hs'_end, hgetLast]
      simp [v]
    rw [hend]
    exact (List.dropLast_append_getLast s.pts_ne_nil).symm
  · simp [s', initPts, CheckerPath.startPt_def, List.getElem_dropLast]
  · simp [s', CheckerPath.stepsCount_def, hinit_len]

@[simp]
theorem mem_pathsFrom (p₀ : ℤ × ℤ) (n : ℕ) (s : CheckerPath) :
    s ∈ pathsFrom p₀ n ↔ s.startPt = p₀ ∧ s.stepsCount = n := by
  induction n generalizing s with
  | zero =>
    simp only [pathsFrom_zero, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨rfl, hs0⟩
      exact eq_singletonPath_of_stepsCount_zero hs0
  | succ n ih =>
    simp only [pathsFrom_succ, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s', hs', rfl | rfl⟩ <;>
      · rcases (ih s').mp hs' with ⟨hstart, hsteps⟩
        simp [hstart, hsteps]
    · rintro ⟨hstart, hsteps⟩
      rcases dropLast_checkerPath s (by omega) with ⟨s', v, hv, rfl, hstart', hsteps'⟩
      refine ⟨s', (ih s').mpr ⟨by simpa using hstart, by omega⟩, ?_⟩
      rcases hv with rfl | rfl
      · left; rfl
      · right; rfl

end Papers.arxiv_2204_07861
