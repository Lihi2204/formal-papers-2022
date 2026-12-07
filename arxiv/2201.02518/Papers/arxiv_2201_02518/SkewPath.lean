module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v2),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Geometric and Decorated Skew Dyck Paths

This module formalizes the geometric skew Dyck path model in the upper half-lattice `ℤ × ℕ`, the
decorated (two-colored) Dyck path model on `ℕ`, their canonical height-preserving bijection, and
the exact enumeration of excursions of small lengths (Figures 3 and 4) from Section 3 of Helmut
Prodinger, *Skew Dyck paths with catastrophes* (`arXiv:2201.02518v2`).

A geometric skew Dyck path starts at `(0, 0)`, stays in `ℤ × ℕ` using north-east steps `(1, 1)`,
south-east steps `(1, -1)`, and south-west steps `(-1, -1)`, and never revisits a lattice vertex
(`Function.Injective pos`). Since `x - y` is invariant under `(1, 1)` and `(-1, -1)` and increases
by `2` under `(1, -1)`, global vertex self-avoidance is equivalent to forbidding adjacent opposing
pairs `((1, 1), (-1, -1))` and `((-1, -1), (1, 1))`. Replacing each `(-1, -1)` step by a red
downward step on `ℕ` yields an equivalent model forbidding adjacent `(up, downRed)` and
`(downRed, up)` pairs.

## Main declarations

- `Papers.arxiv_2201_02518.SkewGeoStep`, `Papers.arxiv_2201_02518.SkewGeoStep.delta`,
  `Papers.arxiv_2201_02518.SkewGeoStep.nextPos?`,
  `Papers.arxiv_2201_02518.SkewGeoStep.AllowedAdj`: planar skew steps, displacements, guarded
  `ℤ × ℕ` transitions, and local step-adjacency rule.
- `Papers.arxiv_2201_02518.skewGeoTrajectory_injective_iff`: equivalence between global vertex
  self-avoidance (`Function.Injective pos`) and local `SkewGeoStep.AllowedAdj`.
- `Papers.arxiv_2201_02518.SkewGeoWalk`, `Papers.arxiv_2201_02518.SkewGeoWalkAt`,
  `Papers.arxiv_2201_02518.SkewGeoExcursion`: self-avoiding geometric skew Dyck walks in `ℤ × ℕ`,
  level-`j` walks, and excursions.
- `Papers.arxiv_2201_02518.SkewDecoratedStep`,
  `Papers.arxiv_2201_02518.SkewDecoratedStep.nextHeight?`,
  `Papers.arxiv_2201_02518.SkewDecoratedStep.AllowedAdj`,
  `Papers.arxiv_2201_02518.SkewDecoratedWalk`,
  `Papers.arxiv_2201_02518.SkewDecoratedWalk.equivInitLastStep`,
  `Papers.arxiv_2201_02518.SkewDecoratedWalkAt`,
  `Papers.arxiv_2201_02518.SkewDecoratedExcursion`: decorated steps and walks on `ℕ` with
  `Fintype`.
- `Papers.arxiv_2201_02518.SkewGeoStep.equivDecorated`,
  `Papers.arxiv_2201_02518.skewGeoWalkEquivDecorated`,
  `Papers.arxiv_2201_02518.skewGeoWalkAtEquivDecorated`,
  `Papers.arxiv_2201_02518.skewGeoExcursionEquivDecorated`: canonical height-preserving
  bijections, cardinality equalities, and odd-length emptiness.
- `Papers.arxiv_2201_02518.card_skewDecoratedExcursion_six`,
  `Papers.arxiv_2201_02518.card_skewGeoExcursion_six`,
  `Papers.arxiv_2201_02518.map_card_skewDecoratedExcursion_even_range`,
  `Papers.arxiv_2201_02518.map_card_skewGeoExcursion_even_range`: exact excursion counts (`10` at
  length `6` in Figures 3 and 4, and `[1, 1, 3, 10, 36]` for even lengths `0, 2, 4, 6, 8`).

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v2`):

- Section 3, geometric skew Dyck paths and Figure 3 (, lines 268–321):
  `SkewGeoStep`, `SkewGeoStep.delta`, `SkewGeoStep.nextPos?`, `SkewGeoStep.AllowedAdj`,
  `skewGeoTrajectory_injective_iff`, `SkewGeoWalk`, `SkewGeoWalkAt`, `SkewGeoExcursion`,
  `card_skewGeoExcursion_six`, `map_card_skewGeoExcursion_even_range`.
- Section 3, red-decorated Dyck path model and Figure 4 (, lines 323–389):
  `SkewDecoratedStep`, `SkewDecoratedStep.nextHeight?`, `SkewDecoratedStep.AllowedAdj`,
  `SkewDecoratedWalk`, `SkewDecoratedWalkAt`, `SkewDecoratedExcursion`,
  `SkewGeoStep.equivDecorated`, `skewGeoWalkEquivDecorated`, `skewGeoWalkAtEquivDecorated`,
  `skewGeoExcursionEquivDecorated`, `card_skewDecoratedExcursion_six`,
  `map_card_skewDecoratedExcursion_even_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02518

/-! ### 1. Geometric Skew Dyck Paths in `ℤ × ℕ` and Self-Avoidance Characterization -/

/-- Elementary planar steps for geometric skew Dyck paths: `northEast` `(1, 1)`, `southEast`
`(1, -1)`, or `southWest` `(-1, -1)`. -/
inductive SkewGeoStep : Type
  | /-- North-east step with displacement `(1, 1)`. -/ northEast
  | /-- South-east step with displacement `(1, -1)`. -/ southEast
  | /-- South-west step with displacement `(-1, -1)`. -/ southWest
  deriving DecidableEq, Repr

/-- Explicit enumeration of the three geometric step types. -/
instance : Fintype SkewGeoStep where
  elems := {.northEast, .southEast, .southWest}
  complete s := by cases s <;> simp

@[simp, grind =] theorem card_skewGeoStep : Fintype.card SkewGeoStep = 3 := by decide

namespace SkewGeoStep

/-- Planar lattice displacement `(Δx, Δy) ∈ ℤ × ℤ` associated with a `SkewGeoStep`. -/
def delta : SkewGeoStep → ℤ × ℤ
  | .northEast => (1, 1)
  | .southEast => (1, -1)
  | .southWest => (-1, -1)

/-- Unfolding equation for `SkewGeoStep.delta`. -/
theorem delta_def (s : SkewGeoStep) :
    s.delta =
      match s with | .northEast => (1, 1) | .southEast => (1, -1) | .southWest => (-1, -1) := by
  cases s <;> rfl

@[simp, grind =] theorem delta_northEast : northEast.delta = (1, 1) := by rfl
@[simp, grind =] theorem delta_southEast : southEast.delta = (1, -1) := by rfl
@[simp, grind =] theorem delta_southWest : southWest.delta = (-1, -1) := by rfl

/-- Partial transition function giving the next lattice position `Option (ℤ × ℕ)` in the upper
half-plane from `p : ℤ × ℕ` under a `SkewGeoStep`. -/
def nextPos? (p : ℤ × ℕ) : SkewGeoStep → Option (ℤ × ℕ)
  | .northEast => some (p.1 + 1, p.2 + 1)
  | .southEast => match p.2 with | 0 => none | y + 1 => some (p.1 + 1, y)
  | .southWest => match p.2 with | 0 => none | y + 1 => some (p.1 - 1, y)

/-- Unfolding equation for `SkewGeoStep.nextPos?`. -/
theorem nextPos?_def (p : ℤ × ℕ) (s : SkewGeoStep) :
    s.nextPos? p = match s with
      | .northEast => some (p.1 + 1, p.2 + 1)
      | .southEast => match p.2 with | 0 => none | y + 1 => some (p.1 + 1, y)
      | .southWest => match p.2 with | 0 => none | y + 1 => some (p.1 - 1, y) := by
  cases s <;> rfl

@[simp, grind =] theorem nextPos?_northEast (p : ℤ × ℕ) :
    northEast.nextPos? p = some (p.1 + 1, p.2 + 1) := by rfl
@[simp, grind =] theorem nextPos?_southEast_zero (x : ℤ) :
    southEast.nextPos? (x, 0) = none := by rfl
@[simp, grind =] theorem nextPos?_southEast_succ (x : ℤ) (y : ℕ) :
    southEast.nextPos? (x, y + 1) = some (x + 1, y) := by rfl
@[simp, grind =] theorem nextPos?_southWest_zero (x : ℤ) :
    southWest.nextPos? (x, 0) = none := by rfl
@[simp, grind =] theorem nextPos?_southWest_succ (x : ℤ) (y : ℕ) :
    southWest.nextPos? (x, y + 1) = some (x - 1, y) := by rfl

/-- Characterization of valid single-step transitions `s.nextPos? p = some q` in `ℤ × ℕ`. -/
theorem nextPos?_eq_some_iff {p q : ℤ × ℕ} {s : SkewGeoStep} :
    s.nextPos? p = some q ↔
      (s = .northEast ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨
        (s = .southEast ∧ q.1 = p.1 + 1 ∧ p.2 = q.2 + 1) ∨
        (s = .southWest ∧ q.1 = p.1 - 1 ∧ p.2 = q.2 + 1) := by
  rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩
  cases s with
  | northEast => simp [Prod.ext_iff, eq_comm]
  | southEast => cases y <;> simp [Prod.ext_iff, eq_comm]
  | southWest => cases y <;> simp [Prod.ext_iff, eq_comm]

/-- Every valid transition `s.nextPos? p = some q` shifts `(p.1, (p.2 : ℤ))` by `s.delta`. -/
theorem nextPos?_eq_some_delta {p q : ℤ × ℕ} {s : SkewGeoStep} (h : s.nextPos? p = some q) :
    q.1 = p.1 + s.delta.1 ∧ (q.2 : ℤ) = (p.2 : ℤ) + s.delta.2 := by
  rcases nextPos?_eq_some_iff.mp h with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ <;>
    (simp only [delta_northEast, delta_southEast, delta_southWest]; omega)

/-- Local step-adjacency condition for geometric skew Dyck paths: `northEast` and `southWest` may
not immediately follow one another in either order. -/
def AllowedAdj (s₁ s₂ : SkewGeoStep) : Prop :=
  ¬((s₁ = .northEast ∧ s₂ = .southWest) ∨ (s₁ = .southWest ∧ s₂ = .northEast))

/-- Unfolding equation for `SkewGeoStep.AllowedAdj`. -/
theorem allowedAdj_def (s₁ s₂ : SkewGeoStep) :
    AllowedAdj s₁ s₂ ↔
      ¬((s₁ = .northEast ∧ s₂ = .southWest) ∨ (s₁ = .southWest ∧ s₂ = .northEast)) := by rfl

@[simp, grind =] theorem allowedAdj_iff (s₁ s₂ : SkewGeoStep) :
    AllowedAdj s₁ s₂ ↔
      ¬((s₁ = .northEast ∧ s₂ = .southWest) ∨ (s₁ = .southWest ∧ s₂ = .northEast)) := by rfl

/-- Decidability of `SkewGeoStep.AllowedAdj`. -/
instance instDecidableAllowedAdj (s₁ s₂ : SkewGeoStep) : Decidable (AllowedAdj s₁ s₂) := by
  rw [allowedAdj_iff]; infer_instance

end SkewGeoStep

private def skewDiagDiff (p : ℤ × ℕ) : ℤ := p.1 - (p.2 : ℤ)

private theorem eq_of_ne_southEast_of_allowedAdj {s₁ s₂ : SkewGeoStep}
    (h₁ : s₁ ≠ .southEast) (h₂ : s₂ ≠ .southEast) (hadj : SkewGeoStep.AllowedAdj s₁ s₂) :
    s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all

section Trajectory

variable {n : ℕ} {steps : Fin n → SkewGeoStep} {pos : Fin (n + 1) → ℤ × ℕ}

private theorem skewDiagDiff_step
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ)) (k : Fin n) :
    skewDiagDiff (pos k.castSucc) ≤ skewDiagDiff (pos k.succ) ∧
      (skewDiagDiff (pos k.castSucc) = skewDiagDiff (pos k.succ) ↔ steps k ≠ .southEast) := by
  obtain ⟨hx, hy⟩ := SkewGeoStep.nextPos?_eq_some_delta (hstep k)
  cases hsk : steps k <;> simp only [skewDiagDiff, hx, hy, hsk, SkewGeoStep.delta_northEast,
    SkewGeoStep.delta_southEast, SkewGeoStep.delta_southWest, ne_eq, reduceCtorEq,
    not_false_eq_true, not_true_eq_false, iff_true, iff_false] <;> omega

private theorem skewDiagDiff_mono
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ))
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    skewDiagDiff (pos i) ≤ skewDiagDiff (pos j) := by
  obtain ⟨b, hb⟩ := j
  induction b with
  | zero => rw [show i = ⟨0, hb⟩ from Fin.ext (Nat.eq_zero_of_le_zero hij)]
  | succ b' ih =>
    have hij_val : i.val ≤ b' + 1 := hij
    rcases Nat.eq_or_lt_of_le hij_val with h | hlt
    · rw [show i = ⟨b' + 1, hb⟩ from Fin.ext h]
    · have hb' : b' < n := Nat.lt_of_succ_lt_succ hb
      exact (ih (Nat.lt_succ_of_lt hb') (Nat.le_of_lt_succ hlt)).trans
        (skewDiagDiff_step hstep ⟨b', hb'⟩).1

private theorem step_ne_southEast_of_skewDiagDiff_eq
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ))
    {i j : Fin (n + 1)} (heq : skewDiagDiff (pos i) = skewDiagDiff (pos j))
    {m : ℕ} (him : i.val ≤ m) (hmj : m < j.val) :
    steps ⟨m, Nat.lt_of_lt_of_le hmj (Nat.le_of_lt_succ j.isLt)⟩ ≠ .southEast := by
  let k : Fin n := ⟨m, Nat.lt_of_lt_of_le hmj (Nat.le_of_lt_succ j.isLt)⟩
  have h1 : skewDiagDiff (pos i) ≤ skewDiagDiff (pos k.castSucc) := skewDiagDiff_mono hstep him
  have h2 := (skewDiagDiff_step hstep k).1
  have h3 : skewDiagDiff (pos k.succ) ≤ skewDiagDiff (pos j) := skewDiagDiff_mono hstep hmj
  exact (skewDiagDiff_step hstep k).2.mp (by omega)

private theorem steps_const_of_skewDiagDiff_eq
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ))
    (hadj : ∀ (k : Fin n) (hk : k.val + 1 < n),
      SkewGeoStep.AllowedAdj (steps k) (steps ⟨k.val + 1, hk⟩))
    {i j : Fin (n + 1)} (heq : skewDiagDiff (pos i) = skewDiagDiff (pos j))
    (d : ℕ) (hd : i.val + d < j.val) :
    steps ⟨i.val + d, Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ j.isLt)⟩ =
      steps ⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hd)
        (Nat.le_of_lt_succ j.isLt)⟩ := by
  induction d with
  | zero => simp
  | succ d' ih =>
    have hd' : i.val + d' < j.val := Nat.lt_of_succ_lt hd
    have hprev := step_ne_southEast_of_skewDiagDiff_eq hstep heq (Nat.le_add_right _ _) hd'
    have hcurr := step_ne_southEast_of_skewDiagDiff_eq hstep heq (Nat.le_add_right _ _) hd
    have hn : i.val + d' + 1 < n := Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ j.isLt)
    exact (eq_of_ne_southEast_of_allowedAdj hprev hcurr
      (hadj ⟨i.val + d', Nat.lt_of_succ_lt hn⟩ hn)).symm.trans (ih hd')

private theorem height_shift_of_steps_const
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ))
    (s₀ : SkewGeoStep) (i : Fin (n + 1)) (d : ℕ) (hd : i.val + d ≤ n)
    (hconst : ∀ (t : ℕ) (ht : t < d),
      steps ⟨i.val + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht i.val) hd⟩ = s₀) :
    ((pos ⟨i.val + d, Nat.lt_succ_of_le hd⟩).2 : ℤ) = ((pos i).2 : ℤ) + (d : ℤ) * s₀.delta.2 := by
  induction d with
  | zero => simp
  | succ d' ih =>
    have hd' : i.val + d' < n := Nat.lt_of_succ_le hd
    have hprev := ih (Nat.le_of_lt hd') (fun t ht ↦ hconst t (Nat.lt_succ_of_lt ht))
    have hdel := (SkewGeoStep.nextPos?_eq_some_delta (hstep ⟨i.val + d', hd'⟩)).2
    have hsd : steps ⟨i.val + d', hd'⟩ = s₀ := hconst d' (Nat.lt_succ_self d')
    have hfin : (⟨i.val + (d' + 1), Nat.lt_succ_of_le hd⟩ : Fin (n + 1)) =
        (⟨i.val + d', hd'⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
    have hcast : (⟨i.val + d', Nat.lt_succ_of_le (Nat.le_of_lt hd')⟩ : Fin (n + 1)) =
        (⟨i.val + d', hd'⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hfin, hdel, hsd, ← hcast, hprev]
    push_cast
    cases s₀ <;> simp only [SkewGeoStep.delta_northEast, SkewGeoStep.delta_southEast,
      SkewGeoStep.delta_southWest] <;> omega

/-- Global vertex non-self-intersection (`Function.Injective pos`) of any valid geometric skew
trajectory on `ℤ × ℕ` holds if and only if no two consecutive steps form an opposing pair
`(northEast, southWest)` or `(southWest, northEast)`. -/
theorem skewGeoTrajectory_injective_iff
    (hstep : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ)) :
    Function.Injective pos ↔
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        SkewGeoStep.AllowedAdj (steps k) (steps ⟨k.val + 1, hk⟩) := by
  constructor
  · intro hinj k hk
    by_contra hbad
    rw [SkewGeoStep.allowedAdj_iff, not_not] at hbad
    let k' : Fin n := ⟨k.val + 1, hk⟩
    have hsucc : k.succ = k'.castSucc := Fin.ext rfl
    obtain ⟨hx₁, hy₁⟩ := SkewGeoStep.nextPos?_eq_some_delta (hstep k)
    obtain ⟨hx₂, hy₂⟩ := SkewGeoStep.nextPos?_eq_some_delta (hstep k')
    rw [← hsucc] at hx₂ hy₂
    have hp : pos k'.succ = pos k.castSucc := by
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1] at hx₁ hy₁; rw [h2] at hx₂ hy₂;
         apply Prod.ext <;> simp only [SkewGeoStep.delta_northEast,
           SkewGeoStep.delta_southWest] at hx₁ hy₁ hx₂ hy₂ <;> omega)
    have hidx := congrArg Fin.val (hinj hp)
    change k.val + 1 + 1 = k.val at hidx; omega
  · intro hadj
    suffices hlt : ∀ {i j : Fin (n + 1)}, i < j → pos i ≠ pos j by
      intro i j hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact absurd hij (hlt h)
      · rfl
      · exact absurd hij.symm (hlt h)
    intro i j hij hp
    have hij_val : i.val < j.val := hij
    have hi_lt : i.val < n := Nat.lt_of_lt_of_le hij_val (Nat.le_of_lt_succ j.isLt)
    have heq_diag : skewDiagDiff (pos i) = skewDiagDiff (pos j) := congrArg skewDiagDiff hp
    let d : ℕ := j.val - i.val
    have hd_eq : i.val + d = j.val := Nat.add_sub_of_le (Nat.le_of_lt hij_val)
    have hd_le : i.val + d ≤ n := by omega
    generalize hs₀ : steps ⟨i.val, hi_lt⟩ = s₀
    have hshift := height_shift_of_steps_const hstep s₀ i d hd_le (fun t ht ↦
      (steps_const_of_skewDiagDiff_eq hstep hadj heq_diag t (by omega)).trans hs₀)
    have hj_fin : (⟨i.val + d, Nat.lt_succ_of_le hd_le⟩ : Fin (n + 1)) = j := Fin.ext hd_eq
    rw [hj_fin, hp] at hshift
    have hd_pos : 0 < d := by omega
    cases s₀ <;> simp only [SkewGeoStep.delta_northEast, SkewGeoStep.delta_southEast,
      SkewGeoStep.delta_southWest] at hshift <;> omega

end Trajectory

/-- A self-avoiding geometric skew Dyck walk of `n` steps in `ℤ × ℕ` starting at `(0, 0)`. -/
structure SkewGeoWalk (n : ℕ) where
  /-- Sequence of `n` elementary planar steps. -/
  steps : Fin n → SkewGeoStep
  /-- Sequence of lattice coordinates at times `0, 1, …, n` in the upper half-plane `ℤ × ℕ`. -/
  pos : Fin (n + 1) → ℤ × ℕ
  /-- Every walk starts at the origin `(0, 0)`. -/
  pos_zero : pos 0 = (0, 0)
  /-- Each single-step transition obeys `SkewGeoStep.nextPos?`. -/
  step_valid : ∀ k : Fin n, (steps k).nextPos? (pos k.castSucc) = some (pos k.succ)
  /-- Global vertex self-avoidance: the walk never visits the same lattice point twice. -/
  selfAvoiding : Function.Injective pos

namespace SkewGeoWalk

@[simp, grind =] theorem pos_zero_eq {n : ℕ} (w : SkewGeoWalk n) : w.pos 0 = (0, 0) := w.pos_zero

/-- Two geometric skew walks with the same step sequence have identical trajectories, hence are
equal. -/
@[ext]
theorem ext {n : ℕ} {w₁ w₂ : SkewGeoWalk n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hsteps : w₁.steps = w₂.steps := funext h
  have hpos : ∀ j : Fin (n + 1), w₁.pos j = w₂.pos j := by
    refine Fin.induction (by rw [w₁.pos_zero, w₂.pos_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k
    rw [h k, ih, w₂.step_valid k] at h₁
    exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨hsteps, funext hpos⟩

/-- Injectivity of `SkewGeoWalk.steps`. -/
theorem steps_injective (n : ℕ) : Function.Injective (SkewGeoWalk.steps (n := n)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `SkewGeoWalk n` induced by its step sequence. -/
instance instDecidableEq {n : ℕ} : DecidableEq (SkewGeoWalk n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) ⟨fun h ↦ steps_injective n h, congrArg steps⟩

/-- The final lattice position reached by a geometric skew walk of length `n`. -/
def endPos {n : ℕ} (w : SkewGeoWalk n) : ℤ × ℕ := w.pos (Fin.last n)

/-- Unfolding equation for `SkewGeoWalk.endPos`. -/
theorem endPos_def {n : ℕ} (w : SkewGeoWalk n) : w.endPos = w.pos (Fin.last n) := by rfl

/-- The final vertical height reached by a geometric skew walk of length `n`. -/
def endHeight {n : ℕ} (w : SkewGeoWalk n) : ℕ := w.endPos.2

/-- Unfolding equation for `SkewGeoWalk.endHeight`. -/
theorem endHeight_def {n : ℕ} (w : SkewGeoWalk n) : w.endHeight = w.endPos.2 := by rfl

/-- The unique empty geometric skew walk of length `0` at `(0, 0)`. -/
def nil : SkewGeoWalk 0 :=
  ⟨Fin.elim0, fun _ ↦ (0, 0), rfl, fun k ↦ Fin.elim0 k, fun _ _ _ ↦ Fin.ext (by omega)⟩

@[simp, grind =] theorem endPos_nil : nil.endPos = (0, 0) := by rfl
@[simp, grind =] theorem endHeight_nil : nil.endHeight = 0 := by rfl

/-- Unique geometric skew walk of length `0`. -/
instance instUniqueZero : Unique (SkewGeoWalk 0) :=
  { default := nil, uniq := fun w ↦ @ext 0 w nil fun k ↦ Fin.elim0 k }

/-- Consecutive steps of any geometric skew walk satisfy `SkewGeoStep.AllowedAdj`. -/
theorem adj_valid {n : ℕ} (w : SkewGeoWalk n) (k : Fin n) (hk : k.val + 1 < n) :
    SkewGeoStep.AllowedAdj (w.steps k) (w.steps ⟨k.val + 1, hk⟩) :=
  (skewGeoTrajectory_injective_iff w.step_valid).mp w.selfAvoiding k hk

/-- At step `j`, the height coordinate `(w.pos j).2` is at most `j`. -/
theorem height_le_val {n : ℕ} (w : SkewGeoWalk n) (j : Fin (n + 1)) : (w.pos j).2 ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewGeoStep.nextPos?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- The final height of a geometric skew walk of length `n` is at most `n`. -/
theorem endHeight_le {n : ℕ} (w : SkewGeoWalk n) : w.endHeight ≤ n := w.height_le_val (Fin.last n)

end SkewGeoWalk

/-- Self-avoiding geometric skew Dyck walks of length `n` ending at vertical height `j`. -/
abbrev SkewGeoWalkAt (n j : ℕ) : Type := { w : SkewGeoWalk n // w.endHeight = j }

/-- Self-avoiding geometric skew Dyck excursions of length `n` (walks ending at height `0`). -/
abbrev SkewGeoExcursion (n : ℕ) : Type := SkewGeoWalkAt n 0

/-! ### 2. Decorated Skew Dyck Paths on `ℕ` -/

/-- Elementary steps for decorated skew Dyck paths on `ℕ`: `up` (`y ↦ y + 1`), `downBlack`
(`y + 1 ↦ y`), or `downRed` (`y + 1 ↦ y`). -/
inductive SkewDecoratedStep : Type
  | /-- Upward step from height `y` to height `y + 1`. -/ up
  | /-- Black downward step from height `y + 1` to height `y`. -/ downBlack
  | /-- Red downward step from height `y + 1` to height `y` (encoding `(-1, -1)`). -/ downRed
  deriving DecidableEq, Repr

/-- Explicit enumeration of the three decorated step types. -/
instance : Fintype SkewDecoratedStep where
  elems := {.up, .downBlack, .downRed}
  complete s := by cases s <;> simp

@[simp, grind =] theorem card_skewDecoratedStep : Fintype.card SkewDecoratedStep = 3 := by decide

namespace SkewDecoratedStep

/-- Partial transition function giving the next height `Option ℕ` from height `y : ℕ` under a
`SkewDecoratedStep`. -/
def nextHeight? (y : ℕ) : SkewDecoratedStep → Option ℕ
  | .up => some (y + 1)
  | .downBlack => match y with | 0 => none | y' + 1 => some y'
  | .downRed => match y with | 0 => none | y' + 1 => some y'

/-- Unfolding equation for `SkewDecoratedStep.nextHeight?`. -/
theorem nextHeight?_def (y : ℕ) (s : SkewDecoratedStep) :
    s.nextHeight? y = match s with
      | .up => some (y + 1)
      | .downBlack | .downRed => match y with | 0 => none | y' + 1 => some y' := by
  cases s <;> rfl

@[simp, grind =] theorem nextHeight?_up (y : ℕ) : up.nextHeight? y = some (y + 1) := by rfl
@[simp, grind =] theorem nextHeight?_downBlack_zero : downBlack.nextHeight? 0 = none := by rfl
@[simp, grind =] theorem nextHeight?_downBlack_succ (y : ℕ) :
    downBlack.nextHeight? (y + 1) = some y := by rfl
@[simp, grind =] theorem nextHeight?_downRed_zero : downRed.nextHeight? 0 = none := by rfl
@[simp, grind =] theorem nextHeight?_downRed_succ (y : ℕ) :
    downRed.nextHeight? (y + 1) = some y := by rfl

/-- Characterization of valid single-step transitions `s.nextHeight? y = some z` on `ℕ`. -/
theorem nextHeight?_eq_some_iff {y z : ℕ} {s : SkewDecoratedStep} :
    s.nextHeight? y = some z ↔
      (s = .up ∧ z = y + 1) ∨ (s = .downBlack ∧ y = z + 1) ∨ (s = .downRed ∧ y = z + 1) := by
  cases s with
  | up => simp [eq_comm]
  | downBlack => cases y <;> simp [eq_comm]
  | downRed => cases y <;> simp [eq_comm]

/-- Local step-adjacency rule for decorated skew Dyck paths: neither `(up, downRed)` nor
`(downRed, up)` may appear consecutively. -/
def AllowedAdj (s₁ s₂ : SkewDecoratedStep) : Prop :=
  ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up))

/-- Unfolding equation for `SkewDecoratedStep.AllowedAdj`. -/
theorem allowedAdj_def (s₁ s₂ : SkewDecoratedStep) :
    AllowedAdj s₁ s₂ ↔ ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up)) := by rfl

@[simp, grind =] theorem allowedAdj_iff (s₁ s₂ : SkewDecoratedStep) :
    AllowedAdj s₁ s₂ ↔ ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up)) := by rfl

/-- Decidability of `SkewDecoratedStep.AllowedAdj`. -/
instance instDecidableAllowedAdj (s₁ s₂ : SkewDecoratedStep) : Decidable (AllowedAdj s₁ s₂) := by
  rw [allowedAdj_iff]; infer_instance

end SkewDecoratedStep

/-- A decorated skew Dyck walk of `n` steps on `ℕ`, recording its colored step sequence and height
trajectory starting at `0` while forbidding adjacent `(up, downRed)` and `(downRed, up)` pairs. -/
structure SkewDecoratedWalk (n : ℕ) where
  /-- Sequence of `n` decorated steps. -/
  steps : Fin n → SkewDecoratedStep
  /-- Sequence of heights at times `0, 1, …, n`. -/
  height : Fin (n + 1) → ℕ
  /-- Every walk starts at height `0`. -/
  height_zero : height 0 = 0
  /-- Each transition obeys `SkewDecoratedStep.nextHeight?`. -/
  step_valid : ∀ k : Fin n, (steps k).nextHeight? (height k.castSucc) = some (height k.succ)
  /-- Adjacent steps obey `SkewDecoratedStep.AllowedAdj`. -/
  adj_valid : ∀ (k : Fin n) (hk : k.val + 1 < n),
    SkewDecoratedStep.AllowedAdj (steps k) (steps ⟨k.val + 1, hk⟩)

namespace SkewDecoratedWalk

@[simp, grind =] theorem height_zero_eq {n : ℕ} (w : SkewDecoratedWalk n) : w.height 0 = 0 :=
  w.height_zero

/-- Two decorated skew walks with the same steps have identical height sequences, hence are
equal. -/
@[ext]
theorem ext {n : ℕ} {w₁ w₂ : SkewDecoratedWalk n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hsteps : w₁.steps = w₂.steps := funext h
  have hheight : ∀ j : Fin (n + 1), w₁.height j = w₂.height j := by
    refine Fin.induction (by rw [w₁.height_zero, w₂.height_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k
    rw [h k, ih, w₂.step_valid k] at h₁
    exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨hsteps, funext hheight⟩

/-- Injectivity of `SkewDecoratedWalk.steps`. -/
theorem steps_injective (n : ℕ) : Function.Injective (SkewDecoratedWalk.steps (n := n)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `SkewDecoratedWalk n` induced by its step sequence. -/
instance instDecidableEq {n : ℕ} : DecidableEq (SkewDecoratedWalk n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) ⟨fun h ↦ steps_injective n h, congrArg steps⟩

/-- The final height reached by a decorated skew walk of length `n`. -/
def endHeight {n : ℕ} (w : SkewDecoratedWalk n) : ℕ := w.height (Fin.last n)

/-- Unfolding equation for `SkewDecoratedWalk.endHeight`. -/
theorem endHeight_def {n : ℕ} (w : SkewDecoratedWalk n) : w.endHeight = w.height (Fin.last n) := by
  rfl

/-- The unique empty decorated skew walk of length `0` at height `0`. -/
def nil : SkewDecoratedWalk 0 :=
  ⟨Fin.elim0, fun _ ↦ 0, rfl, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

@[simp, grind =] theorem endHeight_nil : nil.endHeight = 0 := by rfl

/-- Unique decorated skew walk of length `0`. -/
instance instUniqueZero : Unique (SkewDecoratedWalk 0) :=
  { default := nil, uniq := fun w ↦ @ext 0 w nil fun k ↦ Fin.elim0 k }

/-- Prefix walk of length `n` obtained by dropping the final step of a walk of length `n + 1`. -/
def init {n : ℕ} (w : SkewDecoratedWalk (n + 1)) : SkewDecoratedWalk n :=
  ⟨fun k ↦ w.steps k.castSucc, fun j ↦ w.height j.castSucc, w.height_zero,
    fun k ↦ by rw [← Fin.succ_castSucc]; exact w.step_valid k.castSucc,
    fun k hk ↦ w.adj_valid k.castSucc (Nat.lt_succ_of_lt hk)⟩

@[simp, grind =] theorem init_steps {n : ℕ} (w : SkewDecoratedWalk (n + 1)) (k : Fin n) :
    w.init.steps k = w.steps k.castSucc := by rfl
@[simp, grind =] theorem init_height {n : ℕ} (w : SkewDecoratedWalk (n + 1)) (j : Fin (n + 1)) :
    w.init.height j = w.height j.castSucc := by rfl
@[simp, grind =] theorem init_endHeight {n : ℕ} (w : SkewDecoratedWalk (n + 1)) :
    w.init.endHeight = w.height (Fin.castSucc (Fin.last n)) := by rfl

/-- The final step of a decorated skew walk of length `n + 1`. -/
def lastStep {n : ℕ} (w : SkewDecoratedWalk (n + 1)) : SkewDecoratedStep := w.steps (Fin.last n)

/-- Unfolding equation for `SkewDecoratedWalk.lastStep`. -/
theorem lastStep_def {n : ℕ} (w : SkewDecoratedWalk (n + 1)) : w.lastStep = w.steps (Fin.last n) :=
  by rfl

/-- The final step of `w` transitions from `w.init.endHeight` to `w.endHeight`. -/
theorem lastStep_nextHeight? {n : ℕ} (w : SkewDecoratedWalk (n + 1)) :
    w.lastStep.nextHeight? w.init.endHeight = some w.endHeight := by
  simp only [lastStep_def, endHeight_def, ← Fin.succ_last]
  exact w.step_valid (Fin.last n)

/-- When `0 < n`, the final step of `w : SkewDecoratedWalk (n + 1)` is allowed after the last step
of `w.init`. -/
theorem lastStep_adj {n : ℕ} (w : SkewDecoratedWalk (n + 1)) (hn : 0 < n) :
    SkewDecoratedStep.AllowedAdj
      (w.init.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) w.lastStep := by
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hk : i₀.castSucc.val + 1 < n + 1 := by dsimp [i₀]; omega
  have hlast : (⟨i₀.castSucc.val + 1, hk⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by dsimp [i₀]; omega)
  simpa only [init_steps, lastStep_def, ← hlast] using w.adj_valid i₀.castSucc hk

/-- Append a valid step `s` reaching height `z` and obeying the final-step adjacency rule to the
end of a decorated skew walk `w` of length `n`. -/
def snoc {n : ℕ} (w : SkewDecoratedWalk n) (s : SkewDecoratedStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z)
    (hadj : ∀ hn : 0 < n,
      SkewDecoratedStep.AllowedAdj (w.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) s) :
    SkewDecoratedWalk (n + 1) where
  steps := Fin.snoc w.steps s
  height := Fin.snoc w.height z
  height_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, w.height_zero]
  step_valid k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, endHeight_def] using hs
    · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using w.step_valid i
  adj_valid k hk := by
    let k₀ : Fin n := ⟨k.val, Nat.lt_of_succ_lt_succ hk⟩
    have h1 : @Fin.snoc n (fun _ ↦ SkewDecoratedStep) w.steps s k = w.steps k₀ :=
      @Fin.snoc_castSucc n (fun _ ↦ SkewDecoratedStep) s w.steps k₀
    rw [h1]
    by_cases hk1 : k.val + 1 < n
    · have h2 : @Fin.snoc n (fun _ ↦ SkewDecoratedStep) w.steps s ⟨k.val + 1, hk⟩ =
          w.steps ⟨k.val + 1, hk1⟩ :=
        @Fin.snoc_castSucc n (fun _ ↦ SkewDecoratedStep) s w.steps ⟨k.val + 1, hk1⟩
      rw [h2]; exact w.adj_valid k₀ hk1
    · have hn : 0 < n := by omega
      have hlast : (⟨k.val + 1, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      have hk₀_eq : k₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp [k₀]; omega)
      rw [hlast, Fin.snoc_last, hk₀_eq]; exact hadj hn

section Snoc
variable {n : ℕ} (w : SkewDecoratedWalk n) (s : SkewDecoratedStep) (z : ℕ)
  (hs : s.nextHeight? w.endHeight = some z)
  (hadj : ∀ hn : 0 < n,
    SkewDecoratedStep.AllowedAdj (w.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) s)

@[simp, grind =] theorem snoc_steps_castSucc (k : Fin n) :
    (w.snoc s z hs hadj).steps k.castSucc = w.steps k := by simp [snoc]
@[simp, grind =] theorem snoc_steps_last :
    (w.snoc s z hs hadj).steps (Fin.last n) = s := by simp [snoc]
@[simp, grind =] theorem snoc_init : (w.snoc s z hs hadj).init = w := by ext k; simp
@[simp, grind =] theorem snoc_lastStep : (w.snoc s z hs hadj).lastStep = s := by
  simp [snoc, lastStep]
@[simp, grind =] theorem snoc_endHeight : (w.snoc s z hs hadj).endHeight = z := by
  simp [snoc, endHeight]
end Snoc

@[simp, grind =] theorem snoc_init_lastStep {n : ℕ} (w : SkewDecoratedWalk (n + 1)) :
    w.init.snoc w.lastStep w.endHeight w.lastStep_nextHeight? w.lastStep_adj = w := by
  ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k; simp [lastStep_def]

/-- Decomposition of decorated skew walks of length `n + 1` into a prefix walk of length `n` and
a valid, adjacency-compatible final step. -/
def equivInitLastStep (n : ℕ) :
    SkewDecoratedWalk (n + 1) ≃
      Σ w : SkewDecoratedWalk n,
        { s : SkewDecoratedStep //
          (s.nextHeight? w.endHeight).isSome ∧
            ∀ hn : 0 < n,
              SkewDecoratedStep.AllowedAdj (w.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) s } where
  toFun w := ⟨w.init, ⟨w.lastStep, ⟨by rw [w.lastStep_nextHeight?]; rfl, w.lastStep_adj⟩⟩⟩
  invFun p := p.1.snoc p.2.1 ((p.2.1.nextHeight? p.1.endHeight).get p.2.2.1)
    (Option.some_get p.2.2.1).symm p.2.2.2
  left_inv w := by ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k; simp [lastStep_def]
  right_inv p := by rcases p with ⟨w, ⟨s, hs, hadj⟩⟩; ext <;> simp

/-- Computable decidability of the final-step adjacency condition on `SkewDecoratedWalk n`. -/
instance instDecidableForallPosAllowedAdj {n : ℕ} (w : SkewDecoratedWalk n)
    (s : SkewDecoratedStep) :
    Decidable (∀ hn : 0 < n,
      SkewDecoratedStep.AllowedAdj (w.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) s) :=
  decidable_of_iff
    (if hn : 0 < n then
      SkewDecoratedStep.AllowedAdj (w.steps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) s
    else True) (by split_ifs <;> simp_all)

/-- Computable `Fintype` instance on `SkewDecoratedWalk n` built via `equivInitLastStep`. -/
instance instFintype : ∀ {n : ℕ}, Fintype (SkewDecoratedWalk n)
  | 0 => Fintype.ofSubsingleton nil
  | n + 1 =>
    let _ : Fintype (SkewDecoratedWalk n) := instFintype
    Fintype.ofEquiv _ (equivInitLastStep n).symm

/-- At step `j`, the height of any decorated skew walk is at most `j`. -/
theorem height_le_val {n : ℕ} (w : SkewDecoratedWalk n) (j : Fin (n + 1)) :
    w.height j ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewDecoratedStep.nextHeight?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- The final height of a decorated skew walk of length `n` is at most `n`. -/
theorem endHeight_le {n : ℕ} (w : SkewDecoratedWalk n) : w.endHeight ≤ n :=
  w.height_le_val (Fin.last n)

/-- Along any decorated skew walk, the sum `w.height j + j` is always even. -/
theorem height_add_val_mod_two {n : ℕ} (w : SkewDecoratedWalk n) (j : Fin (n + 1)) :
    (w.height j + j.val) % 2 = 0 := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewDecoratedStep.nextHeight?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- For any decorated skew walk of length `n`, `w.endHeight + n` is even. -/
theorem endHeight_add_mod_two {n : ℕ} (w : SkewDecoratedWalk n) : (w.endHeight + n) % 2 = 0 :=
  w.height_add_val_mod_two (Fin.last n)

end SkewDecoratedWalk

/-- Decorated skew Dyck walks of length `n` ending at height `j`. -/
abbrev SkewDecoratedWalkAt (n j : ℕ) : Type := { w : SkewDecoratedWalk n // w.endHeight = j }

/-- Decorated skew Dyck excursions of length `n` (walks ending at height `0`). -/
abbrev SkewDecoratedExcursion (n : ℕ) : Type := SkewDecoratedWalkAt n 0

/-! ### 3. Canonical Bijection Between Geometric and Decorated Skew Dyck Paths -/

namespace SkewGeoStep

/-- Canonical bijection between elementary geometric steps in `ℤ × ℕ` and decorated steps on `ℕ`:
`northEast ↔ up`, `southEast ↔ downBlack`, and `southWest ↔ downRed`. -/
def equivDecorated : SkewGeoStep ≃ SkewDecoratedStep where
  toFun | .northEast => .up | .southEast => .downBlack | .southWest => .downRed
  invFun | .up => .northEast | .downBlack => .southEast | .downRed => .southWest
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] theorem equivDecorated_northEast : equivDecorated .northEast = .up := by rfl
@[simp, grind =] theorem equivDecorated_southEast : equivDecorated .southEast = .downBlack := by
  rfl
@[simp, grind =] theorem equivDecorated_southWest : equivDecorated .southWest = .downRed := by rfl
@[simp, grind =] theorem equivDecorated_symm_up : equivDecorated.symm .up = .northEast := by rfl
@[simp, grind =] theorem equivDecorated_symm_downBlack :
    equivDecorated.symm .downBlack = .southEast := by rfl
@[simp, grind =] theorem equivDecorated_symm_downRed :
    equivDecorated.symm .downRed = .southWest := by rfl

/-- `SkewGeoStep.equivDecorated` preserves local adjacency validity. -/
theorem allowedAdj_equivDecorated_iff (s₁ s₂ : SkewGeoStep) :
    SkewDecoratedStep.AllowedAdj (equivDecorated s₁) (equivDecorated s₂) ↔ AllowedAdj s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp

/-- Vertical projection of a valid `SkewGeoStep.nextPos?` transition yields a valid
`SkewDecoratedStep.nextHeight?` transition under `SkewGeoStep.equivDecorated`. -/
theorem nextHeight?_equivDecorated {p q : ℤ × ℕ} {s : SkewGeoStep} (h : s.nextPos? p = some q) :
    (equivDecorated s).nextHeight? p.2 = some q.2 := by
  rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩; cases s <;> cases y <;> simp_all

end SkewGeoStep

private def skewGeoXCoord {n : ℕ} (steps : Fin n → SkewGeoStep) : Fin (n + 1) → ℤ :=
  Fin.induction 0 (fun k x ↦ x + (steps k).delta.1)

private theorem nextPos?_equivDecorated_symm (x : ℤ) {y z : ℕ} {s : SkewDecoratedStep}
    (h : s.nextHeight? y = some z) :
    (SkewGeoStep.equivDecorated.symm s).nextPos? (x, y) =
      some (x + (SkewGeoStep.equivDecorated.symm s).delta.1, z) := by
  cases s <;> cases y <;> simp_all [sub_eq_add_neg]

/-- Canonical height-preserving bijection between self-avoiding geometric skew Dyck walks in
`ℤ × ℕ` and decorated skew Dyck walks on `ℕ` of length `n`. -/
def skewGeoWalkEquivDecorated (n : ℕ) : SkewGeoWalk n ≃ SkewDecoratedWalk n where
  toFun w := ⟨fun k ↦ SkewGeoStep.equivDecorated (w.steps k), fun j ↦ (w.pos j).2,
    by rw [w.pos_zero], fun k ↦ SkewGeoStep.nextHeight?_equivDecorated (w.step_valid k),
    fun k hk ↦ (SkewGeoStep.allowedAdj_equivDecorated_iff _ _).mpr (w.adj_valid k hk)⟩
  invFun w :=
    let gsteps : Fin n → SkewGeoStep := fun k ↦ SkewGeoStep.equivDecorated.symm (w.steps k)
    let gpos : Fin (n + 1) → ℤ × ℕ := fun j ↦ (skewGeoXCoord gsteps j, w.height j)
    have hgstep : ∀ k : Fin n, (gsteps k).nextPos? (gpos k.castSucc) = some (gpos k.succ) :=
      fun k ↦ by
        dsimp only [gpos, gsteps, skewGeoXCoord]
        rw [Fin.induction_succ]; exact nextPos?_equivDecorated_symm _ (w.step_valid k)
    ⟨gsteps, gpos, Prod.ext rfl w.height_zero, hgstep,
      (skewGeoTrajectory_injective_iff hgstep).mpr fun k hk ↦ by
        rw [← SkewGeoStep.allowedAdj_equivDecorated_iff]
        simpa only [gsteps, Equiv.apply_symm_apply] using w.adj_valid k hk⟩
  left_inv w := by ext k; simp
  right_inv w := by ext k; simp

@[simp, grind =] theorem skewGeoWalkEquivDecorated_steps {n : ℕ} (w : SkewGeoWalk n) (k : Fin n) :
    (skewGeoWalkEquivDecorated n w).steps k = SkewGeoStep.equivDecorated (w.steps k) := by rfl
@[simp, grind =] theorem skewGeoWalkEquivDecorated_symm_steps {n : ℕ} (w : SkewDecoratedWalk n)
    (k : Fin n) :
    ((skewGeoWalkEquivDecorated n).symm w).steps k =
      SkewGeoStep.equivDecorated.symm (w.steps k) := by rfl
@[simp, grind =] theorem skewGeoWalkEquivDecorated_height {n : ℕ} (w : SkewGeoWalk n)
    (j : Fin (n + 1)) : (skewGeoWalkEquivDecorated n w).height j = (w.pos j).2 := by rfl
@[simp, grind =] theorem skewGeoWalkEquivDecorated_symm_pos_snd {n : ℕ} (w : SkewDecoratedWalk n)
    (j : Fin (n + 1)) : (((skewGeoWalkEquivDecorated n).symm w).pos j).2 = w.height j := by rfl
@[simp, grind =] theorem endHeight_skewGeoWalkEquivDecorated {n : ℕ} (w : SkewGeoWalk n) :
    (skewGeoWalkEquivDecorated n w).endHeight = w.endHeight := by rfl
@[simp, grind =] theorem endHeight_skewGeoWalkEquivDecorated_symm {n : ℕ}
    (w : SkewDecoratedWalk n) :
    ((skewGeoWalkEquivDecorated n).symm w).endHeight = w.endHeight := by rfl

/-- Computable `Fintype` instance on `SkewGeoWalk n` transported across
`skewGeoWalkEquivDecorated`. -/
instance SkewGeoWalk.instFintype {n : ℕ} : Fintype (SkewGeoWalk n) :=
  Fintype.ofEquiv _ (skewGeoWalkEquivDecorated n).symm

/-- Along any geometric skew walk, `(w.pos j).2 + j` is even. -/
theorem SkewGeoWalk.height_add_val_mod_two {n : ℕ} (w : SkewGeoWalk n) (j : Fin (n + 1)) :
    ((w.pos j).2 + j.val) % 2 = 0 :=
  (skewGeoWalkEquivDecorated n w).height_add_val_mod_two j

/-- Induced bijection between geometric and decorated skew Dyck walks of length `n` ending at
height `j`. -/
def skewGeoWalkAtEquivDecorated (n j : ℕ) : SkewGeoWalkAt n j ≃ SkewDecoratedWalkAt n j where
  toFun w := ⟨skewGeoWalkEquivDecorated n w.1, w.2⟩
  invFun w := ⟨(skewGeoWalkEquivDecorated n).symm w.1, w.2⟩
  left_inv w := Subtype.ext ((skewGeoWalkEquivDecorated n).symm_apply_apply w.1)
  right_inv w := Subtype.ext ((skewGeoWalkEquivDecorated n).apply_symm_apply w.1)

@[simp, grind =] theorem skewGeoWalkAtEquivDecorated_coe {n j : ℕ} (w : SkewGeoWalkAt n j) :
    (skewGeoWalkAtEquivDecorated n j w : SkewDecoratedWalk n) =
      skewGeoWalkEquivDecorated n w.1 := by rfl
@[simp, grind =] theorem skewGeoWalkAtEquivDecorated_symm_coe {n j : ℕ}
    (w : SkewDecoratedWalkAt n j) :
    ((skewGeoWalkAtEquivDecorated n j).symm w : SkewGeoWalk n) =
      (skewGeoWalkEquivDecorated n).symm w.1 := by rfl

/-- Induced bijection between geometric and decorated skew Dyck excursions of length `n`. -/
def skewGeoExcursionEquivDecorated (n : ℕ) : SkewGeoExcursion n ≃ SkewDecoratedExcursion n :=
  skewGeoWalkAtEquivDecorated n 0

/-- Geometric and decorated skew Dyck walks of length `n` have the same cardinality. -/
theorem card_skewGeoWalk_eq (n : ℕ) :
    Fintype.card (SkewGeoWalk n) = Fintype.card (SkewDecoratedWalk n) :=
  Fintype.card_congr (skewGeoWalkEquivDecorated n)

/-- Geometric and decorated skew Dyck walks of length `n` ending at height `j` have the same
cardinality. -/
theorem card_skewGeoWalkAt_eq (n j : ℕ) :
    Fintype.card (SkewGeoWalkAt n j) = Fintype.card (SkewDecoratedWalkAt n j) :=
  Fintype.card_congr (skewGeoWalkAtEquivDecorated n j)

/-- Geometric and decorated skew Dyck excursions of length `n` have the same cardinality. -/
theorem card_skewGeoExcursion_eq (n : ℕ) :
    Fintype.card (SkewGeoExcursion n) = Fintype.card (SkewDecoratedExcursion n) :=
  Fintype.card_congr (skewGeoExcursionEquivDecorated n)

/-! ### 4. Parity Obstruction and Exact Enumeration (Figures 3 and 4) -/

/-- No decorated skew Dyck excursion has odd length `2 * k + 1`. -/
instance instIsEmptySkewDecoratedExcursionOdd (k : ℕ) :
    IsEmpty (SkewDecoratedExcursion (2 * k + 1)) :=
  ⟨fun ⟨w, hw⟩ ↦ by have h := w.endHeight_add_mod_two; rw [hw, zero_add] at h; omega⟩

/-- No geometric skew Dyck excursion has odd length `2 * k + 1`. -/
instance instIsEmptySkewGeoExcursionOdd (k : ℕ) : IsEmpty (SkewGeoExcursion (2 * k + 1)) :=
  (skewGeoExcursionEquivDecorated (2 * k + 1)).isEmpty

/-- The number of decorated skew Dyck excursions of odd length `2 * k + 1` is `0`. -/
theorem card_skewDecoratedExcursion_odd (k : ℕ) :
    Fintype.card (SkewDecoratedExcursion (2 * k + 1)) = 0 := by simp

/-- The number of geometric skew Dyck excursions of odd length `2 * k + 1` is `0`. -/
theorem card_skewGeoExcursion_odd (k : ℕ) :
    Fintype.card (SkewGeoExcursion (2 * k + 1)) = 0 := by simp

private abbrev SkewDecoratedAtStep (n j : ℕ) (s : SkewDecoratedStep) : Type :=
  { w : SkewDecoratedWalk (n + 1) // w.endHeight = j ∧ w.lastStep = s }

private def skewDecoratedStepDP : ℕ → ℕ → SkewDecoratedStep → ℕ
  | 0, 1, .up => 1
  | 0, 0, _ | 0, 1, .downBlack | 0, 1, .downRed | 0, _ + 2, _ | _ + 1, 0, .up => 0
  | n + 1, j + 1, .up => skewDecoratedStepDP n j .up + skewDecoratedStepDP n j .downBlack
  | n + 1, j, .downBlack =>
    skewDecoratedStepDP n (j + 1) .up + skewDecoratedStepDP n (j + 1) .downBlack +
      skewDecoratedStepDP n (j + 1) .downRed
  | n + 1, j, .downRed =>
    skewDecoratedStepDP n (j + 1) .downBlack + skewDecoratedStepDP n (j + 1) .downRed

private def skewDecoratedWalkAtDP : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, _ + 1 => 0
  | n + 1, j => skewDecoratedStepDP n j .up + skewDecoratedStepDP n j .downBlack +
      skewDecoratedStepDP n j .downRed

private def sigmaSkewDecoratedStepEquiv (P : SkewDecoratedStep → Type*) :
    (Σ s : SkewDecoratedStep, P s) ≃ (P .up ⊕ P .downBlack) ⊕ P .downRed where
  toFun | ⟨.up, x⟩ => .inl (.inl x) | ⟨.downBlack, x⟩ => .inl (.inr x) | ⟨.downRed, x⟩ => .inr x
  invFun | .inl (.inl x) => ⟨.up, x⟩ | .inl (.inr x) => ⟨.downBlack, x⟩ | .inr x => ⟨.downRed, x⟩
  left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
  right_inv := fun x ↦ by rcases x with (x | x) | x <;> rfl

private def skewDecoratedWalkOne : SkewDecoratedWalk 1 :=
  SkewDecoratedWalk.nil.snoc .up 1 rfl (fun h ↦ absurd h (Nat.not_lt_zero 0))

private theorem eq_skewDecoratedWalkOne (w : SkewDecoratedWalk 1) : w = skewDecoratedWalkOne := by
  ext k; rw [show k = 0 from Fin.ext (by omega)]
  have hv := w.step_valid 0; rw [Fin.castSucc_zero, w.height_zero] at hv
  rcases SkewDecoratedStep.nextHeight?_eq_some_iff.mp hv with ⟨hs, _⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
  · exact hs
  all_goals omega

private theorem card_subtype_of_unique {α : Type*} [Fintype α] (a : α) (ha : ∀ x, x = a)
    (P : α → Prop) [DecidablePred P] : Fintype.card { x : α // P x } = if P a then 1 else 0 := by
  split_ifs with h
  · have : Unique { x : α // P x } := { default := ⟨a, h⟩, uniq := fun ⟨x, _⟩ ↦ Subtype.ext (ha x) }
    exact Fintype.card_unique
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ ↦ h (ha x ▸ hx)⟩

private theorem card_skewDecoratedAtStep_zero (j : ℕ) (s : SkewDecoratedStep) :
    Fintype.card (SkewDecoratedAtStep 0 j s) = skewDecoratedStepDP 0 j s := by
  rw [card_subtype_of_unique skewDecoratedWalkOne eq_skewDecoratedWalkOne,
    show skewDecoratedWalkOne.endHeight = 1 from rfl,
    show skewDecoratedWalkOne.lastStep = .up from rfl]
  rcases j with _ | _ | _ <;> cases s <;> simp [skewDecoratedStepDP]

private def skewDecoratedAtStepSuccEquiv (n j : ℕ) (s : SkewDecoratedStep) :
    SkewDecoratedAtStep (n + 1) j s ≃
      { w' : SkewDecoratedWalk (n + 1) //
        s.nextHeight? w'.endHeight = some j ∧
          SkewDecoratedStep.AllowedAdj w'.lastStep s } where
  toFun := fun ⟨w, hj, hs⟩ ↦ ⟨w.init,
    ⟨by rw [← hs, ← hj]; exact w.lastStep_nextHeight?, by
      rw [SkewDecoratedWalk.lastStep_def]
      have hadj := w.lastStep_adj (Nat.succ_pos n)
      have hfin : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by simp)
      rw [hfin, hs] at hadj; exact hadj⟩⟩
  invFun := fun ⟨w', hnext, hadj⟩ ↦ ⟨w'.snoc s j hnext (fun hn ↦ by
      have hfin : (⟨n + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by simp)
      rw [hfin, ← SkewDecoratedWalk.lastStep_def]; exact hadj),
    ⟨SkewDecoratedWalk.snoc_endHeight _ _ _ _ _, SkewDecoratedWalk.snoc_lastStep _ _ _ _ _⟩⟩
  left_inv := fun ⟨w, _, hs⟩ ↦ by
    apply Subtype.ext; ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k
    simp [← hs, SkewDecoratedWalk.lastStep_def]
  right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (SkewDecoratedWalk.snoc_init _ _ _ _ _)

private abbrev SkewDecoratedStepFiber (n j : ℕ) (prev s : SkewDecoratedStep) : Type :=
  { w' : SkewDecoratedWalk (n + 1) //
    (s.nextHeight? w'.endHeight = some j ∧ SkewDecoratedStep.AllowedAdj prev s) ∧
      w'.lastStep = prev }

private theorem card_skewDecoratedAtStep_succ_decomp (n j : ℕ) (s : SkewDecoratedStep) :
    Fintype.card (SkewDecoratedAtStep (n + 1) j s) =
      Fintype.card (SkewDecoratedStepFiber n j .up s) +
      Fintype.card (SkewDecoratedStepFiber n j .downBlack s) +
      Fintype.card (SkewDecoratedStepFiber n j .downRed s) := by
  let Q := fun w' : SkewDecoratedWalk (n + 1) ↦
    s.nextHeight? w'.endHeight = some j ∧ SkewDecoratedStep.AllowedAdj w'.lastStep s
  have e := ((skewDecoratedAtStepSuccEquiv n j s).trans
    (Equiv.sigmaFiberEquiv (fun x : { w' // Q w' } ↦ x.1.lastStep)).symm).trans
    (sigmaSkewDecoratedStepEquiv _)
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
  have fiber_card (prev : SkewDecoratedStep) :
      Fintype.card { x : { w' // Q w' } // x.1.lastStep = prev } =
        Fintype.card (SkewDecoratedStepFiber n j prev s) := by
    refine Fintype.card_congr
      ((Equiv.subtypeSubtypeEquivSubtypeInter Q (fun w' ↦ w'.lastStep = prev)).trans
        (Equiv.subtypeEquivRight fun _ ↦ ?_))
    dsimp only [Q]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3 ▸ h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3.symm ▸ h2⟩, h3⟩⟩
  rw [fiber_card .up, fiber_card .downBlack, fiber_card .downRed]

private theorem card_skewDecoratedFiber_eq_zero {n j : ℕ} {s prev : SkewDecoratedStep}
    (h : ∀ y : ℕ, ¬(s.nextHeight? y = some j ∧ SkewDecoratedStep.AllowedAdj prev s)) :
    Fintype.card (SkewDecoratedStepFiber n j prev s) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w', hw', _⟩ ↦ h w'.endHeight hw'⟩

private theorem card_skewDecoratedFiber_eq {n j j' : ℕ} {s prev : SkewDecoratedStep}
    (h : ∀ y : ℕ, (s.nextHeight? y = some j ∧ SkewDecoratedStep.AllowedAdj prev s) ↔ y = j') :
    Fintype.card (SkewDecoratedStepFiber n j prev s) =
      Fintype.card (SkewDecoratedAtStep n j' prev) :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun w' ↦ and_congr_left' (h w'.endHeight))

private theorem card_skewDecoratedAtStep_eq_dp :
    ∀ (n j : ℕ) (s : SkewDecoratedStep),
      Fintype.card (SkewDecoratedAtStep n j s) = skewDecoratedStepDP n j s
  | 0, j, s => card_skewDecoratedAtStep_zero j s
  | n + 1, 0, .up => by
    rw [card_skewDecoratedAtStep_succ_decomp, skewDecoratedStepDP,
      card_skewDecoratedFiber_eq_zero (by simp), card_skewDecoratedFiber_eq_zero (by simp),
      card_skewDecoratedFiber_eq_zero (by simp)]
  | n + 1, j + 1, .up => by
    rw [card_skewDecoratedAtStep_succ_decomp, skewDecoratedStepDP,
      card_skewDecoratedFiber_eq (j' := j) (by simp),
      card_skewDecoratedFiber_eq (j' := j) (by simp), card_skewDecoratedFiber_eq_zero (by simp),
      add_zero, card_skewDecoratedAtStep_eq_dp n j .up,
      card_skewDecoratedAtStep_eq_dp n j .downBlack]
  | n + 1, j, .downBlack => by
    have hn (y : ℕ) : SkewDecoratedStep.downBlack.nextHeight? y = some j ↔ y = j + 1 := by
      cases y <;> simp [eq_comm]
    rw [card_skewDecoratedAtStep_succ_decomp, skewDecoratedStepDP,
      card_skewDecoratedFiber_eq (j' := j + 1) (by simp [hn]),
      card_skewDecoratedFiber_eq (j' := j + 1) (by simp [hn]),
      card_skewDecoratedFiber_eq (j' := j + 1) (by simp [hn]),
      card_skewDecoratedAtStep_eq_dp n (j + 1) .up,
      card_skewDecoratedAtStep_eq_dp n (j + 1) .downBlack,
      card_skewDecoratedAtStep_eq_dp n (j + 1) .downRed]
  | n + 1, j, .downRed => by
    have hn (y : ℕ) : SkewDecoratedStep.downRed.nextHeight? y = some j ↔ y = j + 1 := by
      cases y <;> simp [eq_comm]
    rw [card_skewDecoratedAtStep_succ_decomp, skewDecoratedStepDP,
      card_skewDecoratedFiber_eq_zero (by simp),
      card_skewDecoratedFiber_eq (j' := j + 1) (by simp [hn]),
      card_skewDecoratedFiber_eq (j' := j + 1) (by simp [hn]), zero_add,
      card_skewDecoratedAtStep_eq_dp n (j + 1) .downBlack,
      card_skewDecoratedAtStep_eq_dp n (j + 1) .downRed]

private theorem card_skewDecoratedWalkAt_eq_dp :
    ∀ (n j : ℕ), Fintype.card (SkewDecoratedWalkAt n j) = skewDecoratedWalkAtDP n j
  | 0, j => by
    rw [card_subtype_of_unique SkewDecoratedWalk.nil (fun w ↦ Subsingleton.elim w _),
      SkewDecoratedWalk.endHeight_nil]; cases j <;> simp [skewDecoratedWalkAtDP]
  | n + 1, j => by
    let e := ((Equiv.sigmaFiberEquiv (fun x : SkewDecoratedWalkAt (n + 1) j ↦ x.1.lastStep)).symm)
      |>.trans (sigmaSkewDecoratedStepEquiv _)
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, skewDecoratedWalkAtDP]
    have hf (s : SkewDecoratedStep) :
        Fintype.card { x : SkewDecoratedWalkAt (n + 1) j // x.1.lastStep = s } =
          skewDecoratedStepDP n j s :=
      (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun w : SkewDecoratedWalk (n + 1) ↦ w.endHeight = j) (fun w ↦ w.lastStep = s))).trans
        (card_skewDecoratedAtStep_eq_dp n j s)
    rw [hf .up, hf .downBlack, hf .downRed]

/-- There are `10` decorated skew Dyck excursions of length `6` (Figure 4). -/
theorem card_skewDecoratedExcursion_six : Fintype.card (SkewDecoratedExcursion 6) = 10 := by
  rw [card_skewDecoratedWalkAt_eq_dp 6 0]; rfl

/-- There are `10` self-avoiding geometric skew Dyck excursions of length `6` (Figure 3). -/
theorem card_skewGeoExcursion_six : Fintype.card (SkewGeoExcursion 6) = 10 := by
  rw [card_skewGeoExcursion_eq, card_skewDecoratedExcursion_six]

/-- Exact counts `[1, 1, 3, 10, 36]` of decorated skew Dyck excursions of even lengths `2 * k`
for `0 ≤ k ≤ 4`. -/
theorem map_card_skewDecoratedExcursion_even_range :
    (List.range 5).map (fun k ↦ Fintype.card (SkewDecoratedExcursion (2 * k))) =
      [1, 1, 3, 10, 36] := by
  rw [List.map_congr_left fun k _ ↦ card_skewDecoratedWalkAt_eq_dp (2 * k) 0]; rfl

/-- Exact counts `[1, 1, 3, 10, 36]` of self-avoiding geometric skew Dyck excursions of even
lengths `2 * k` for `0 ≤ k ≤ 4`. -/
theorem map_card_skewGeoExcursion_even_range :
    (List.range 5).map (fun k ↦ Fintype.card (SkewGeoExcursion (2 * k))) =
      [1, 1, 3, 10, 36] := by
  rw [List.map_congr_left fun k _ ↦ card_skewGeoExcursion_eq (2 * k),
    map_card_skewDecoratedExcursion_even_range]

end Papers.arxiv_2201_02518
