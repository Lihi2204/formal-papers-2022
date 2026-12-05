module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Group.Indicator
import Mathlib.Data.Fintype.BigOperators

/-!
# Three-Layer State Automaton and Combinatorial Recurrences for Skew Dyck Paths with Catastrophes

This module formalizes the decorated skew Dyck walk model with catastrophes, the three-layer state
automaton (Figure 5, ), the canonical bijection between adjacency-checked
decorated skew walks and three-layer automaton walks, the Section 4 generalization to arbitrary
catastrophe level sets `C : Set ℕ`, and the combinatorial last-step recurrences and initial count
tables from Sections 3 and 4 of Helmut Prodinger, *Skew Dyck paths with catastrophes*
(`arXiv:2201.02518v1`).

In the decorated Dyck model of skew Dyck paths with catastrophes, each step is an upward step
`y ↦ y + 1`, a black downward step `y + 1 ↦ y`, a red downward step `y + 1 ↦ y` (representing a
south-west step `(-1, -1)`), or a catastrophe step `y ↦ 0` from any height `y ≥ 2`, subject to the
adjacency rule forbidding `up` followed by `downRed` and `downRed` followed by `up`. Splitting each
height into three layers (`upLayer`, `downBlackLayer`, `downRedLayer`) according to the incoming
step type (with origin and catastrophes in `(.upLayer, 0)`) makes the transition graph memoryless.

## Main declarations

- `Papers.arxiv_2201_02518.SkewCatastropheStep`,
  `Papers.arxiv_2201_02518.SkewCatastropheStep.nextHeight?`,
  `Papers.arxiv_2201_02518.SkewCatastropheStep.AllowedAdj`: elementary steps, height transition
  rule, and consecutive-step adjacency predicate.
- `Papers.arxiv_2201_02518.SkewCatastropheWalk`,
  `Papers.arxiv_2201_02518.SkewCatastropheWalkAt`,
  `Papers.arxiv_2201_02518.SkewCatastropheExcursion`: decorated skew Dyck walks of length `n`
  with catastrophes, walks ending at height `j`, and excursions ending at height `0`.
- `Papers.arxiv_2201_02518.SkewLayer`,
  `Papers.arxiv_2201_02518.SkewCatastropheStep.nextState?`,
  `Papers.arxiv_2201_02518.SkewLayerWalk`, `Papers.arxiv_2201_02518.SkewLayerWalkAt`,
  `Papers.arxiv_2201_02518.skewCatastropheWalkEquivLayerWalk`: three-layer state automaton,
  automaton walks, and canonical step- and height-preserving bijection with `SkewCatastropheWalk n`.
- `Papers.arxiv_2201_02518.SkewCatastropheStep.nextGenState?`,
  `Papers.arxiv_2201_02518.SkewGenLayerWalk`, `Papers.arxiv_2201_02518.SkewGenLayerWalkAt`,
  `Papers.arxiv_2201_02518.skewGenLayerWalkAtLeastTwoEquiv`,
  `Papers.arxiv_2201_02518.skewGenLayerWalkEmptyEquivCatastropheFree`: Section 4 automaton walks
  for an arbitrary catastrophe set `C : Set ℕ`, specialized to `{y | 2 ≤ y}` and `C = ∅`.
- `Papers.arxiv_2201_02518.skewFCount`, `Papers.arxiv_2201_02518.skewGCount`,
  `Papers.arxiv_2201_02518.skewHCount`, `Papers.arxiv_2201_02518.skewExcursionCount`,
  `Papers.arxiv_2201_02518.skewOpenCount`, `Papers.arxiv_2201_02518.skewGenFCount`,
  `Papers.arxiv_2201_02518.skewGenGCount`, `Papers.arxiv_2201_02518.skewGenHCount`,
  `Papers.arxiv_2201_02518.skewGenExcursionCount`,
  `Papers.arxiv_2201_02518.skewGenOpenCount`: layer-refined, excursion, and open-ended counts,
  last-step recurrences, and DP sequence evaluations.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v1`):

- Section 3, decorated skew Dyck rules and Fig. 5 (, lines 382–492):
  `SkewCatastropheStep`, `SkewCatastropheStep.AllowedAdj`, `SkewCatastropheWalk`, `SkewLayer`,
  `SkewCatastropheStep.nextState?`, `SkewLayerWalk`, `skewCatastropheWalkEquivLayerWalk`.
- Section 3, combinatorial layer recurrences and excursion/open partitions (lines 488–501,
  597–619): `skewFCount`, `skewGCount`, `skewHCount`, `skewExcursionCount`, `skewOpenCount`,
  `skewExcursionCount_eq`, `skewOpenCount_eq_sum`, `skewFCount_succ_zero`, `skewFCount_succ_succ`,
  `skewGCount_succ`, `skewHCount_succ`, `map_skewFCount_zero_range`,
  `map_skewExcursionCount_range`, `map_skewOpenCount_range`.
- Section 4, general catastrophe level sets modifying only the origin return equation
  (lines 644–647): `SkewCatastropheStep.nextGenState?`, `SkewGenLayerWalk`, `SkewGenLayerWalkAt`,
  `skewGenLayerWalkAtLeastTwoEquiv`, `skewGenLayerWalkEmptyEquivCatastropheFree`, `skewGenFCount`,
  `skewGenGCount`, `skewGenHCount`, `skewGenExcursionCount`, `skewGenOpenCount`,
  `skewGenFCount_succ_zero`, `skewGenFCount_succ_succ`, `skewGenGCount_succ`, `skewGenHCount_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02518

/-! ### 1. Decorated Skew Dyck Walks with Catastrophes -/

/-- Elementary steps for decorated skew Dyck paths with catastrophes on `ℕ`. -/
inductive SkewCatastropheStep : Type
  | /-- Upward step `(1, 1)` from height `y` to height `y + 1`. -/ up
  | /-- Black downward step `(1, -1)` from height `y + 1` to height `y`. -/ downBlack
  | /-- Red downward step (representing `(-1, -1)`) from height `y + 1` to height `y`. -/ downRed
  | /-- Catastrophe step dropping from any height `y ≥ 2` directly to `0`. -/ catastrophe
  deriving DecidableEq, Repr

/-- Explicit enumeration of the four elementary step types in `SkewCatastropheStep`. -/
instance : Fintype SkewCatastropheStep where
  elems := {.up, .downBlack, .downRed, .catastrophe}
  complete s := by cases s <;> simp

@[simp, grind =] theorem card_skewCatastropheStep : Fintype.card SkewCatastropheStep = 4 := by
  decide

/-- Partial transition function giving the next height `Option ℕ` from height `y : ℕ`. -/
def SkewCatastropheStep.nextHeight? (y : ℕ) : SkewCatastropheStep → Option ℕ
  | .up => some (y + 1)
  | .downBlack | .downRed => match y with | 0 => none | y' + 1 => some y'
  | .catastrophe => if 2 ≤ y then some 0 else none

/-- Unfolding equation for `SkewCatastropheStep.nextHeight?`. -/
theorem SkewCatastropheStep.nextHeight?_def (y : ℕ) (s : SkewCatastropheStep) :
    s.nextHeight? y = match s with
      | .up => some (y + 1)
      | .downBlack | .downRed => match y with | 0 => none | y' + 1 => some y'
      | .catastrophe => if 2 ≤ y then some 0 else none := by cases s <;> rfl

@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_up (y : ℕ) :
    SkewCatastropheStep.up.nextHeight? y = some (y + 1) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_downBlack_zero :
    SkewCatastropheStep.downBlack.nextHeight? 0 = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_downBlack_succ (y : ℕ) :
    SkewCatastropheStep.downBlack.nextHeight? (y + 1) = some y := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_downRed_zero :
    SkewCatastropheStep.downRed.nextHeight? 0 = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_downRed_succ (y : ℕ) :
    SkewCatastropheStep.downRed.nextHeight? (y + 1) = some y := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextHeight?_catastrophe (y : ℕ) :
    SkewCatastropheStep.catastrophe.nextHeight? y = if 2 ≤ y then some 0 else none := by rfl

/-- Characterization of valid single-step height transitions `s.nextHeight? y = some z`. -/
theorem SkewCatastropheStep.nextHeight?_eq_some_iff {y z : ℕ} {s : SkewCatastropheStep} :
    s.nextHeight? y = some z ↔
      (s = .up ∧ z = y + 1) ∨ (s = .downBlack ∧ y = z + 1) ∨
      (s = .downRed ∧ y = z + 1) ∨ (s = .catastrophe ∧ 2 ≤ y ∧ z = 0) := by
  cases s with
  | up => simp [eq_comm]
  | downBlack | downRed => cases y <;> simp [eq_comm]
  | catastrophe => simp only [nextHeight?_catastrophe]; split_ifs <;> simp_all [eq_comm]

/-- Adjacency rule forbidding `.up` followed by `.downRed` and `.downRed` followed by `.up`. -/
def SkewCatastropheStep.AllowedAdj (s₁ s₂ : SkewCatastropheStep) : Prop :=
  ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up))

/-- Unfolding equation for `SkewCatastropheStep.AllowedAdj`. -/
theorem SkewCatastropheStep.allowedAdj_def (s₁ s₂ : SkewCatastropheStep) :
    s₁.AllowedAdj s₂ ↔ ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up)) := by rfl

@[simp, grind =] theorem SkewCatastropheStep.allowedAdj_iff (s₁ s₂ : SkewCatastropheStep) :
    s₁.AllowedAdj s₂ ↔ ¬((s₁ = .up ∧ s₂ = .downRed) ∨ (s₁ = .downRed ∧ s₂ = .up)) := by rfl

/-- Decidability of `SkewCatastropheStep.AllowedAdj`. -/
instance SkewCatastropheStep.instDecidableAllowedAdj (s₁ s₂ : SkewCatastropheStep) :
    Decidable (s₁.AllowedAdj s₂) := by rw [allowedAdj_iff]; infer_instance

/-- A decorated skew Dyck walk of `n` steps with catastrophes on `ℕ`. -/
structure SkewCatastropheWalk (n : ℕ) where
  /-- Sequence of `n` elementary steps. -/
  steps : Fin n → SkewCatastropheStep
  /-- Sequence of heights at times `0, 1, …, n`. -/
  height : Fin (n + 1) → ℕ
  /-- Every walk starts at the origin (`height 0 = 0`). -/
  height_zero : height 0 = 0
  /-- Each transition obeys `SkewCatastropheStep.nextHeight?`. -/
  step_valid : ∀ k : Fin n, (steps k).nextHeight? (height k.castSucc) = some (height k.succ)
  /-- Every pair of consecutive steps obeys `SkewCatastropheStep.AllowedAdj`. -/
  adj_valid : ∀ (k : Fin n) (hk : k.val + 1 < n),
    SkewCatastropheStep.AllowedAdj (steps k) (steps ⟨k.val + 1, hk⟩)

namespace SkewCatastropheWalk

variable {n : ℕ}

@[simp, grind =] theorem height_zero_eq (w : SkewCatastropheWalk n) : w.height 0 = 0 :=
  w.height_zero

/-- Two decorated skew walks with the same steps have identical height sequences, hence are
equal. -/
@[ext] theorem ext {w₁ w₂ : SkewCatastropheWalk n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hheight : ∀ j : Fin (n + 1), w₁.height j = w₂.height j := by
    refine Fin.induction (by rw [w₁.height_zero, w₂.height_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k; rw [h k, ih, w₂.step_valid k] at h₁; exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨funext h, funext hheight⟩

/-- Injectivity of `SkewCatastropheWalk.steps`. -/
theorem steps_injective (n : ℕ) : Function.Injective (SkewCatastropheWalk.steps (n := n)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `SkewCatastropheWalk n` induced by its step sequence. -/
instance instDecidableEq : DecidableEq (SkewCatastropheWalk n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) ⟨fun h ↦ steps_injective n h, congrArg steps⟩

/-- The final height reached by a walk of length `n`. -/
def endHeight (w : SkewCatastropheWalk n) : ℕ := w.height (Fin.last n)

/-- Unfolding equation for `SkewCatastropheWalk.endHeight`. -/
theorem endHeight_def (w : SkewCatastropheWalk n) : w.endHeight = w.height (Fin.last n) := by rfl

/-- A decorated skew walk is catastrophe-free if none of its steps is `.catastrophe`. -/
def IsCatastropheFree (w : SkewCatastropheWalk n) : Prop := ∀ k : Fin n, w.steps k ≠ .catastrophe

/-- Unfolding equation for `SkewCatastropheWalk.IsCatastropheFree`. -/
theorem isCatastropheFree_def (w : SkewCatastropheWalk n) :
    w.IsCatastropheFree ↔ ∀ k : Fin n, w.steps k ≠ .catastrophe := by rfl

@[simp, grind =] theorem isCatastropheFree_iff (w : SkewCatastropheWalk n) :
    w.IsCatastropheFree ↔ ∀ k : Fin n, w.steps k ≠ .catastrophe := by rfl

/-- Decidability of `SkewCatastropheWalk.IsCatastropheFree`. -/
instance instDecidableIsCatastropheFree (w : SkewCatastropheWalk n) :
    Decidable w.IsCatastropheFree := by rw [isCatastropheFree_iff]; infer_instance

/-- The unique empty walk of length `0` at height `0`. -/
def nil : SkewCatastropheWalk 0 :=
  ⟨Fin.elim0, fun _ ↦ 0, rfl, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

@[simp, grind =] theorem endHeight_nil : nil.endHeight = 0 := by rfl

/-- Unique walk of length `0`. -/
instance instUniqueZero : Unique (SkewCatastropheWalk 0) :=
  ⟨⟨nil⟩, fun w ↦ @ext 0 w nil fun k ↦ Fin.elim0 k⟩

/-- Prefix walk of length `n` obtained by dropping the final step of a walk of length `n + 1`. -/
def init (w : SkewCatastropheWalk (n + 1)) : SkewCatastropheWalk n where
  steps k := w.steps k.castSucc
  height j := w.height j.castSucc
  height_zero := w.height_zero
  step_valid k := by rw [← Fin.succ_castSucc]; exact w.step_valid k.castSucc
  adj_valid k hk := w.adj_valid k.castSucc (Nat.lt_succ_of_lt hk)

/-- The final step of a walk of length `n + 1`. -/
def lastStep (w : SkewCatastropheWalk (n + 1)) : SkewCatastropheStep := w.steps (Fin.last n)

/-- Unfolding equation for `SkewCatastropheWalk.lastStep`. -/
theorem lastStep_def (w : SkewCatastropheWalk (n + 1)) : w.lastStep = w.steps (Fin.last n) := by rfl

/-- The final step of `w` transitions from `w.init.endHeight` to `w.endHeight`. -/
theorem lastStep_nextHeight? (w : SkewCatastropheWalk (n + 1)) :
    w.lastStep.nextHeight? w.init.endHeight = some w.endHeight := by
  simp only [lastStep_def, endHeight_def, init, ← Fin.succ_last]; exact w.step_valid (Fin.last n)

/-- The final step of `w` is adjacency-compatible with the final step of `w.init` (when `n > 0`). -/
theorem lastStep_adj (w : SkewCatastropheWalk (n + 1)) (i : Fin n) (hi : i.val + 1 = n) :
    (w.init.steps i).AllowedAdj w.lastStep := by
  have hk : i.castSucc.val + 1 < n + 1 := by simp [hi]
  have hlast : (⟨i.castSucc.val + 1, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hi])
  simpa only [init, lastStep_def, hlast] using w.adj_valid i.castSucc hk

/-- Append a valid, adjacency-compatible step `s` reaching height `z` to a walk `w`. -/
def snoc (w : SkewCatastropheWalk n) (s : SkewCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z)
    (hadj : ∀ i : Fin n, i.val + 1 = n → (w.steps i).AllowedAdj s) :
    SkewCatastropheWalk (n + 1) where
  steps := Fin.snoc w.steps s
  height := Fin.snoc w.height z
  height_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, w.height_zero]
  step_valid k := Fin.lastCases
    (by simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, endHeight_def] using hs)
    (fun i ↦ by simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using w.step_valid i) k
  adj_valid k hk := by
    have hklt : k.val < n := by omega
    by_cases hnext : k.val + 1 < n
    · simpa [Fin.snoc, Fin.castLT, hklt, hnext] using w.adj_valid (k.castLT hklt) hnext
    · have hlast : k.val + 1 = n := by omega
      simpa [Fin.snoc, Fin.castLT, hklt, hnext] using hadj (k.castLT hklt) hlast

/-- Decomposition of decorated skew walks of length `n + 1` into a prefix walk and a valid,
adjacency-compatible last step. -/
def equivInitLastStep (n : ℕ) :
    SkewCatastropheWalk (n + 1) ≃
      Σ w : SkewCatastropheWalk n,
        { s : SkewCatastropheStep //
          (s.nextHeight? w.endHeight).isSome ∧
            ∀ i : Fin n, i.val + 1 = n → (w.steps i).AllowedAdj s } where
  toFun w := ⟨w.init, ⟨w.lastStep, ⟨by rw [w.lastStep_nextHeight?]; rfl, w.lastStep_adj⟩⟩⟩
  invFun p :=
    p.1.snoc p.2.1 ((p.2.1.nextHeight? p.1.endHeight).get p.2.2.1)
      (Option.some_get p.2.2.1).symm p.2.2.2
  left_inv w := by
    ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp [snoc, init]) k; simp [snoc, lastStep]
  right_inv p := by rcases p with ⟨w, ⟨s, hs⟩⟩; ext <;> simp [snoc, init, lastStep]

/-- Computable `Fintype` instance on `SkewCatastropheWalk n` built via `equivInitLastStep`. -/
instance instFintype : ∀ {n : ℕ}, Fintype (SkewCatastropheWalk n)
  | 0 => Fintype.ofSubsingleton nil
  | n + 1 =>
    let _ : Fintype (SkewCatastropheWalk n) := instFintype
    Fintype.ofEquiv _ (equivInitLastStep n).symm

/-- At step `j`, the height of any decorated skew walk is at most `j`. -/
theorem height_le_val (w : SkewCatastropheWalk n) (j : Fin (n + 1)) : w.height j ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewCatastropheStep.nextHeight?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

/-- The final height of a decorated skew walk of length `n` is at most `n`. -/
theorem endHeight_le (w : SkewCatastropheWalk n) : w.endHeight ≤ n := w.height_le_val (Fin.last n)

end SkewCatastropheWalk

/-- Decorated skew Dyck walks with catastrophes of length `n` ending at height `j`. -/
abbrev SkewCatastropheWalkAt (n j : ℕ) : Type := { w : SkewCatastropheWalk n // w.endHeight = j }

/-- Decorated skew Dyck excursions with catastrophes of length `n` (ending at height `0`). -/
abbrev SkewCatastropheExcursion (n : ℕ) : Type := SkewCatastropheWalkAt n 0

/-! ### 2. Three-Layer State Automaton and Canonical Bijection -/

/-- The three state layers of the skew Dyck automaton, recording the type of incoming step. -/
inductive SkewLayer : Type
  | /-- Top layer (`f_j`), entered at the origin, after `.up`, or after `.catastrophe`. -/ upLayer
  | /-- Middle layer (`g_j`), entered after `.downBlack`. -/ downBlackLayer
  | /-- Bottom layer (`h_j`), entered after `.downRed`. -/ downRedLayer
  deriving DecidableEq, Repr

/-- Explicit enumeration of the three layers in `SkewLayer`. -/
instance : Fintype SkewLayer where
  elems := {.upLayer, .downBlackLayer, .downRedLayer}
  complete L := by cases L <;> simp

@[simp, grind =] theorem card_skewLayer : Fintype.card SkewLayer = 3 := by decide

/-- Partial transition function on `SkewLayer × ℕ` for the three-layer skew Dyck automaton with
catastrophes from levels `y ≥ 2`. -/
def SkewCatastropheStep.nextState? (st : SkewLayer × ℕ) :
    SkewCatastropheStep → Option (SkewLayer × ℕ)
  | .up => match st.1 with | .upLayer | .downBlackLayer => some (.upLayer, st.2 + 1) | _ => none
  | .downBlack => match st.2 with | 0 => none | y + 1 => some (.downBlackLayer, y)
  | .downRed =>
    match st.1, st.2 with | .upLayer, _ | _, 0 => none | _, y + 1 => some (.downRedLayer, y)
  | .catastrophe => if 2 ≤ st.2 then some (.upLayer, 0) else none

/-- Unfolding equation for `SkewCatastropheStep.nextState?`. -/
theorem SkewCatastropheStep.nextState?_def (st : SkewLayer × ℕ) (s : SkewCatastropheStep) :
    s.nextState? st = match s with
      | .up => match st.1 with | .upLayer | .downBlackLayer => some (.upLayer, st.2 + 1) | _ => none
      | .downBlack => match st.2 with | 0 => none | y + 1 => some (.downBlackLayer, y)
      | .downRed =>
        match st.1, st.2 with | .upLayer, _ | _, 0 => none | _, y + 1 => some (.downRedLayer, y)
      | .catastrophe => if 2 ≤ st.2 then some (.upLayer, 0) else none := by cases s <;> rfl

@[simp, grind =] theorem SkewCatastropheStep.nextState?_up_upLayer (y : ℕ) :
    SkewCatastropheStep.up.nextState? (.upLayer, y) = some (.upLayer, y + 1) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_up_downBlackLayer (y : ℕ) :
    SkewCatastropheStep.up.nextState? (.downBlackLayer, y) = some (.upLayer, y + 1) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_up_downRedLayer (y : ℕ) :
    SkewCatastropheStep.up.nextState? (.downRedLayer, y) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downBlack_zero (L : SkewLayer) :
    SkewCatastropheStep.downBlack.nextState? (L, 0) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downBlack_succ (L : SkewLayer) (y : ℕ) :
    SkewCatastropheStep.downBlack.nextState? (L, y + 1) = some (.downBlackLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downRed_upLayer (y : ℕ) :
    SkewCatastropheStep.downRed.nextState? (.upLayer, y) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downRed_zero (L : SkewLayer) :
    SkewCatastropheStep.downRed.nextState? (L, 0) = none := by cases L <;> rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downRed_downBlackLayer_succ (y : ℕ) :
    SkewCatastropheStep.downRed.nextState? (.downBlackLayer, y + 1) =
      some (.downRedLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_downRed_downRedLayer_succ (y : ℕ) :
    SkewCatastropheStep.downRed.nextState? (.downRedLayer, y + 1) =
      some (.downRedLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextState?_catastrophe (st : SkewLayer × ℕ) :
    SkewCatastropheStep.catastrophe.nextState? st =
      if 2 ≤ st.2 then some (.upLayer, 0) else none := by rfl

/-- Characterization of valid single-step transitions `s.nextState? st = some st'`. -/
theorem SkewCatastropheStep.nextState?_eq_some_iff {st st' : SkewLayer × ℕ}
    {s : SkewCatastropheStep} :
    s.nextState? st = some st' ↔
      (s = .up ∧ st.1 ≠ .downRedLayer ∧ st' = (.upLayer, st.2 + 1)) ∨
      (s = .downBlack ∧ ∃ y, st.2 = y + 1 ∧ st' = (.downBlackLayer, y)) ∨
      (s = .downRed ∧ st.1 ≠ .upLayer ∧ ∃ y, st.2 = y + 1 ∧ st' = (.downRedLayer, y)) ∨
      (s = .catastrophe ∧ 2 ≤ st.2 ∧ st' = (.upLayer, 0)) := by
  rcases st with ⟨L, y⟩; cases s with
  | up => cases L <;> simp [eq_comm]
  | downBlack => cases y <;> simp [eq_comm]
  | downRed => cases L <;> cases y <;> simp [eq_comm]
  | catastrophe => simp only [nextState?_catastrophe]; split_ifs <;> simp_all [eq_comm]

/-- A walk of length `n` in the three-layer skew Dyck state automaton with catastrophes. -/
structure SkewLayerWalk (n : ℕ) where
  /-- Sequence of `n` elementary steps. -/
  steps : Fin n → SkewCatastropheStep
  /-- Sequence of `(layer, height)` states at times `0, 1, …, n`. -/
  state : Fin (n + 1) → SkewLayer × ℕ
  /-- Every automaton walk starts at `(.upLayer, 0)`. -/
  state_zero : state 0 = (.upLayer, 0)
  /-- Each transition obeys `SkewCatastropheStep.nextState?`. -/
  step_valid : ∀ k : Fin n, (steps k).nextState? (state k.castSucc) = some (state k.succ)

namespace SkewLayerWalk

variable {n : ℕ}

@[simp, grind =] theorem state_zero_eq (w : SkewLayerWalk n) : w.state 0 = (.upLayer, 0) :=
  w.state_zero

/-- Two three-layer walks with the same steps have identical state trajectories, hence are equal. -/
@[ext] theorem ext {w₁ w₂ : SkewLayerWalk n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hstate : ∀ j : Fin (n + 1), w₁.state j = w₂.state j := by
    refine Fin.induction (by rw [w₁.state_zero, w₂.state_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k; rw [h k, ih, w₂.step_valid k] at h₁; exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨funext h, funext hstate⟩

/-- Injectivity of `SkewLayerWalk.steps`. -/
theorem steps_injective (n : ℕ) : Function.Injective (SkewLayerWalk.steps (n := n)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `SkewLayerWalk n` induced by its step sequence. -/
instance instDecidableEq : DecidableEq (SkewLayerWalk n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) ⟨fun h ↦ steps_injective n h, congrArg steps⟩

/-- The final `(layer, height)` state reached by a walk of length `n`. -/
def endState (w : SkewLayerWalk n) : SkewLayer × ℕ := w.state (Fin.last n)

/-- Unfolding equation for `SkewLayerWalk.endState`. -/
theorem endState_def (w : SkewLayerWalk n) : w.endState = w.state (Fin.last n) := by rfl

/-- The final layer reached by a walk of length `n`. -/
def endLayer (w : SkewLayerWalk n) : SkewLayer := w.endState.1

/-- Unfolding equation for `SkewLayerWalk.endLayer`. -/
theorem endLayer_def (w : SkewLayerWalk n) : w.endLayer = w.endState.1 := by rfl

/-- The final height reached by a walk of length `n`. -/
def endHeight (w : SkewLayerWalk n) : ℕ := w.endState.2

/-- Unfolding equation for `SkewLayerWalk.endHeight`. -/
theorem endHeight_def (w : SkewLayerWalk n) : w.endHeight = w.endState.2 := by rfl

/-- A three-layer walk is catastrophe-free if none of its steps is `.catastrophe`. -/
def IsCatastropheFree (w : SkewLayerWalk n) : Prop := ∀ k : Fin n, w.steps k ≠ .catastrophe

/-- Unfolding equation for `SkewLayerWalk.IsCatastropheFree`. -/
theorem isCatastropheFree_def (w : SkewLayerWalk n) :
    w.IsCatastropheFree ↔ ∀ k : Fin n, w.steps k ≠ .catastrophe := by rfl

/-- Decidability of `SkewLayerWalk.IsCatastropheFree`. -/
instance instDecidableIsCatastropheFree (w : SkewLayerWalk n) : Decidable w.IsCatastropheFree := by
  rw [isCatastropheFree_def]; infer_instance

/-- The unique empty three-layer walk of length `0` at `(.upLayer, 0)`. -/
def nil : SkewLayerWalk 0 := ⟨Fin.elim0, fun _ ↦ (.upLayer, 0), rfl, fun k ↦ Fin.elim0 k⟩

@[simp, grind =] theorem endState_nil : nil.endState = (.upLayer, 0) := by rfl

/-- Unique three-layer walk of length `0`. -/
instance instUniqueZero : Unique (SkewLayerWalk 0) :=
  ⟨⟨nil⟩, fun w ↦ @ext 0 w nil fun k ↦ Fin.elim0 k⟩

/-- Prefix walk of length `n` obtained by dropping the final step of a walk of length `n + 1`. -/
def init (w : SkewLayerWalk (n + 1)) : SkewLayerWalk n where
  steps k := w.steps k.castSucc
  state j := w.state j.castSucc
  state_zero := w.state_zero
  step_valid k := by rw [← Fin.succ_castSucc]; exact w.step_valid k.castSucc

/-- The final step of a three-layer walk of length `n + 1`. -/
def lastStep (w : SkewLayerWalk (n + 1)) : SkewCatastropheStep := w.steps (Fin.last n)

/-- Unfolding equation for `SkewLayerWalk.lastStep`. -/
theorem lastStep_def (w : SkewLayerWalk (n + 1)) : w.lastStep = w.steps (Fin.last n) := by rfl

/-- The final step of `w` transitions from `w.init.endState` to `w.endState`. -/
theorem lastStep_nextState? (w : SkewLayerWalk (n + 1)) :
    w.lastStep.nextState? w.init.endState = some w.endState := by
  simp only [lastStep_def, endState_def, init, ← Fin.succ_last]; exact w.step_valid (Fin.last n)

/-- Append a valid step `s` reaching state `st` to the end of a three-layer walk `w`. -/
def snoc (w : SkewLayerWalk n) (s : SkewCatastropheStep) (st : SkewLayer × ℕ)
    (hs : s.nextState? w.endState = some st) : SkewLayerWalk (n + 1) where
  steps := Fin.snoc w.steps s
  state := Fin.snoc w.state st
  state_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, w.state_zero]
  step_valid k := Fin.lastCases
    (by simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, endState_def] using hs)
    (fun i ↦ by simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using w.step_valid i) k

/-- Decomposition of three-layer walks of length `n + 1` into a prefix walk and a valid last
step. -/
def equivInitLastStep (n : ℕ) :
    SkewLayerWalk (n + 1) ≃
      Σ w : SkewLayerWalk n, { s : SkewCatastropheStep // (s.nextState? w.endState).isSome } where
  toFun w := ⟨w.init, ⟨w.lastStep, by rw [w.lastStep_nextState?]; rfl⟩⟩
  invFun p :=
    p.1.snoc p.2.1 ((p.2.1.nextState? p.1.endState).get p.2.2) (Option.some_get p.2.2).symm
  left_inv w := by
    ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp [snoc, init]) k; simp [snoc, lastStep]
  right_inv p := by rcases p with ⟨w, ⟨s, hs⟩⟩; ext <;> simp [snoc, init, lastStep]

/-- Computable `Fintype` instance on `SkewLayerWalk n` built via `equivInitLastStep`. -/
instance instFintype : ∀ {n : ℕ}, Fintype (SkewLayerWalk n)
  | 0 => Fintype.ofSubsingleton nil
  | n + 1 =>
    let _ : Fintype (SkewLayerWalk n) := instFintype
    Fintype.ofEquiv _ (equivInitLastStep n).symm

/-- At step `j`, the height coordinate of any three-layer walk is at most `j`. -/
theorem height_le_val (w : SkewLayerWalk n) (j : Fin (n + 1)) : (w.state j).2 ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewCatastropheStep.nextState?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; omega)

/-- The final height of a three-layer walk of length `n` is at most `n`. -/
theorem endHeight_le (w : SkewLayerWalk n) : w.endHeight ≤ n := w.height_le_val (Fin.last n)

end SkewLayerWalk

/-- Three-layer skew Dyck walks with catastrophes of length `n` ending in `(L, j)`. -/
abbrev SkewLayerWalkAt (L : SkewLayer) (n j : ℕ) : Type :=
  { w : SkewLayerWalk n // w.endState = (L, j) }

private def skewStepTargetLayer : SkewCatastropheStep → SkewLayer
  | .up | .catastrophe => .upLayer
  | .downBlack => .downBlackLayer
  | .downRed => .downRedLayer

private def skewWalkLayerOf {n : ℕ} (w : SkewCatastropheWalk n) : Fin (n + 1) → SkewLayer :=
  Fin.cases .upLayer fun k ↦ skewStepTargetLayer (w.steps k)

private theorem skewWalkLayerOf_eq_downRedLayer_iff {n : ℕ} (w : SkewCatastropheWalk n)
    (j : Fin (n + 1)) :
    skewWalkLayerOf w j = .downRedLayer ↔ ∃ k : Fin n, j = k.succ ∧ w.steps k = .downRed := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [skewWalkLayerOf, Fin.cases_zero, reduceCtorEq, false_iff]
    rintro ⟨x, hx, _⟩; exact Fin.succ_ne_zero x hx.symm
  · simp only [skewWalkLayerOf, Fin.cases_succ, Fin.succ_inj]
    exact ⟨fun h ↦ ⟨k, rfl, by cases hs : w.steps k <;> simp_all [skewStepTargetLayer]⟩,
      fun ⟨_, hk, hs⟩ ↦ by subst hk; simp [skewStepTargetLayer, hs]⟩

private theorem skewWalkLayerOf_eq_upLayer_of_pos {n : ℕ} (w : SkewCatastropheWalk n)
    (j : Fin (n + 1)) (hL : skewWalkLayerOf w j = .upLayer) (hy : 1 ≤ w.height j) :
    ∃ k : Fin n, j = k.succ ∧ w.steps k = .up := by
  revert hL hy; refine Fin.cases ?_ (fun k hL hy ↦ ⟨k, rfl, ?_⟩) j
  · intro _ hy; rw [w.height_zero] at hy; omega
  · rcases SkewCatastropheStep.nextHeight?_eq_some_iff.mp (w.step_valid k) with
      ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, _, hz⟩
    · exact hs
    · simp [skewWalkLayerOf, skewStepTargetLayer, hs] at hL
    · simp [skewWalkLayerOf, skewStepTargetLayer, hs] at hL
    · omega

private theorem skewWalk_adj_prev {n : ℕ} (w : SkewCatastropheWalk n) {i k : Fin n}
    (hi : k.castSucc = i.succ) : (w.steps i).AllowedAdj (w.steps k) := by
  have hik : i.val + 1 < n := by have hv := congrArg Fin.val hi; simp at hv; omega
  have hkeq : k = ⟨i.val + 1, hik⟩ := Fin.ext (by have hv := congrArg Fin.val hi; simpa using hv)
  simpa only [← hkeq] using w.adj_valid i hik

private theorem nextHeight?_of_nextState?_eq_some {st st' : SkewLayer × ℕ}
    {s : SkewCatastropheStep} (h : s.nextState? st = some st') :
    s.nextHeight? st.2 = some st'.2 := by
  rcases SkewCatastropheStep.nextState?_eq_some_iff.mp h with
    ⟨rfl, _, rfl⟩ | ⟨rfl, y, hy, rfl⟩ | ⟨rfl, _, y, hy, rfl⟩ | ⟨rfl, h2, rfl⟩ <;> simp_all

private theorem fst_of_nextState?_eq_some {st st' : SkewLayer × ℕ}
    {s : SkewCatastropheStep} (h : s.nextState? st = some st') :
    st'.1 = skewStepTargetLayer s := by
  rcases SkewCatastropheStep.nextState?_eq_some_iff.mp h with
    ⟨rfl, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> rfl

/-- Canonical bijection between adjacency-checked decorated skew Dyck walks `SkewCatastropheWalk n`
and three-layer state automaton walks `SkewLayerWalk n`, preserving step sequences and heights. -/
def skewCatastropheWalkEquivLayerWalk (n : ℕ) : SkewCatastropheWalk n ≃ SkewLayerWalk n where
  toFun w :=
    { steps := w.steps
      state := fun j ↦ (skewWalkLayerOf w j, w.height j)
      state_zero := by simp [skewWalkLayerOf]
      step_valid := fun k ↦ by
        rw [SkewCatastropheStep.nextState?_eq_some_iff]
        rcases SkewCatastropheStep.nextHeight?_eq_some_iff.mp (w.step_valid k) with
          ⟨hs, hz⟩ | ⟨hs, hy⟩ | ⟨hs, hy⟩ | ⟨hs, h2, hz⟩
        · refine Or.inl ⟨hs, fun hred ↦ ?_, by simp [skewWalkLayerOf, skewStepTargetLayer, hs, hz]⟩
          rcases (skewWalkLayerOf_eq_downRedLayer_iff w k.castSucc).mp hred with ⟨i, hi, hsi⟩
          have hadj := skewWalk_adj_prev w hi; rw [hsi, hs] at hadj; simp at hadj
        · exact Or.inr (Or.inl ⟨hs, w.height k.succ, hy,
            by simp [skewWalkLayerOf, skewStepTargetLayer, hs]⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨hs, fun hup ↦ ?_, w.height k.succ, hy,
            by simp [skewWalkLayerOf, skewStepTargetLayer, hs]⟩))
          rcases skewWalkLayerOf_eq_upLayer_of_pos w k.castSucc hup (by omega) with ⟨i, hi, hsi⟩
          have hadj := skewWalk_adj_prev w hi; rw [hsi, hs] at hadj; simp at hadj
        · exact Or.inr (Or.inr (Or.inr ⟨hs, h2,
            by simp [skewWalkLayerOf, skewStepTargetLayer, hs, hz]⟩)) }
  invFun v :=
    { steps := v.steps
      height := fun j ↦ (v.state j).2
      height_zero := by simp
      step_valid := fun k ↦ nextHeight?_of_nextState?_eq_some (v.step_valid k)
      adj_valid := fun k hk ↦ by
        let k' : Fin n := ⟨k.val + 1, hk⟩
        have hlayer : (v.state k'.castSucc).1 = skewStepTargetLayer (v.steps k) := by
          rw [show k'.castSucc = k.succ from Fin.ext rfl]
          exact fst_of_nextState?_eq_some (v.step_valid k)
        have hv' := v.step_valid k'
        rw [SkewCatastropheStep.allowedAdj_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        · rw [h1, skewStepTargetLayer] at hlayer; rcases hst : v.state k'.castSucc with ⟨L, y⟩
          rw [hst] at hlayer hv'; subst hlayer; rw [h2] at hv'; simp at hv' }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_steps {n : ℕ}
    (w : SkewCatastropheWalk n) (k : Fin n) :
    (skewCatastropheWalkEquivLayerWalk n w).steps k = w.steps k := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_symm_steps {n : ℕ}
    (w : SkewLayerWalk n) (k : Fin n) :
    ((skewCatastropheWalkEquivLayerWalk n).symm w).steps k = w.steps k := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_state_snd {n : ℕ}
    (w : SkewCatastropheWalk n) (j : Fin (n + 1)) :
    ((skewCatastropheWalkEquivLayerWalk n w).state j).2 = w.height j := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_symm_height {n : ℕ}
    (w : SkewLayerWalk n) (j : Fin (n + 1)) :
    ((skewCatastropheWalkEquivLayerWalk n).symm w).height j = (w.state j).2 := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_endHeight {n : ℕ}
    (w : SkewCatastropheWalk n) :
    (skewCatastropheWalkEquivLayerWalk n w).endHeight = w.endHeight := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_symm_endHeight {n : ℕ}
    (w : SkewLayerWalk n) :
    ((skewCatastropheWalkEquivLayerWalk n).symm w).endHeight = w.endHeight := by rfl
@[simp, grind =] theorem skewCatastropheWalkEquivLayerWalk_isCatastropheFree {n : ℕ}
    (w : SkewCatastropheWalk n) :
    (skewCatastropheWalkEquivLayerWalk n w).IsCatastropheFree ↔ w.IsCatastropheFree := by rfl
/-- Inverse of `skewCatastropheWalkEquivLayerWalk` preserves `IsCatastropheFree`. -/
@[grind =] theorem skewCatastropheWalkEquivLayerWalk_symm_isCatastropheFree {n : ℕ}
    (w : SkewLayerWalk n) :
    ((skewCatastropheWalkEquivLayerWalk n).symm w).IsCatastropheFree ↔ w.IsCatastropheFree := by
  rfl

/-! ### 3. General Catastrophe Level Sets (`C : Set ℕ`) -/

/-- Partial transition function on `SkewLayer × ℕ` for the three-layer skew Dyck automaton with
catastrophes permitted from an arbitrary level set `C : Set ℕ`. -/
noncomputable def SkewCatastropheStep.nextGenState? (C : Set ℕ) (st : SkewLayer × ℕ) :
    SkewCatastropheStep → Option (SkewLayer × ℕ)
  | .up => match st.1 with | .upLayer | .downBlackLayer => some (.upLayer, st.2 + 1) | _ => none
  | .downBlack => match st.2 with | 0 => none | y + 1 => some (.downBlackLayer, y)
  | .downRed =>
    match st.1, st.2 with | .upLayer, _ | _, 0 => none | _, y + 1 => some (.downRedLayer, y)
  | .catastrophe =>
    have := Classical.propDecidable (st.2 ∈ C)
    if st.2 ∈ C then some (.upLayer, 0) else none

/-- Unfolding equation for `SkewCatastropheStep.nextGenState?`. -/
theorem SkewCatastropheStep.nextGenState?_def (C : Set ℕ) (st : SkewLayer × ℕ)
    (s : SkewCatastropheStep) :
    s.nextGenState? C st = match s with
      | .up => match st.1 with | .upLayer | .downBlackLayer => some (.upLayer, st.2 + 1) | _ => none
      | .downBlack => match st.2 with | 0 => none | y + 1 => some (.downBlackLayer, y)
      | .downRed =>
        match st.1, st.2 with | .upLayer, _ | _, 0 => none | _, y + 1 => some (.downRedLayer, y)
      | .catastrophe =>
        have := Classical.propDecidable (st.2 ∈ C)
        if st.2 ∈ C then some (.upLayer, 0) else none := by cases s <;> rfl

@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_up_upLayer (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.up.nextGenState? C (.upLayer, y) = some (.upLayer, y + 1) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_up_downBlackLayer (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.up.nextGenState? C (.downBlackLayer, y) = some (.upLayer, y + 1) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_up_downRedLayer (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.up.nextGenState? C (.downRedLayer, y) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downBlack_zero (C : Set ℕ)
    (L : SkewLayer) : SkewCatastropheStep.downBlack.nextGenState? C (L, 0) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downBlack_succ (C : Set ℕ)
    (L : SkewLayer) (y : ℕ) :
    SkewCatastropheStep.downBlack.nextGenState? C (L, y + 1) = some (.downBlackLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downRed_upLayer (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.downRed.nextGenState? C (.upLayer, y) = none := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downRed_zero (C : Set ℕ)
    (L : SkewLayer) : SkewCatastropheStep.downRed.nextGenState? C (L, 0) = none := by
  cases L <;> rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downRed_downBlackLayer_succ
    (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.downRed.nextGenState? C (.downBlackLayer, y + 1) =
      some (.downRedLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_downRed_downRedLayer_succ
    (C : Set ℕ) (y : ℕ) :
    SkewCatastropheStep.downRed.nextGenState? C (.downRedLayer, y + 1) =
      some (.downRedLayer, y) := by rfl
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_catastrophe_of_mem {C : Set ℕ}
    {st : SkewLayer × ℕ} (h : st.2 ∈ C) :
    SkewCatastropheStep.catastrophe.nextGenState? C st = some (.upLayer, 0) := by
  simp [nextGenState?, h]
@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_catastrophe_of_notMem {C : Set ℕ}
    {st : SkewLayer × ℕ} (h : st.2 ∉ C) :
    SkewCatastropheStep.catastrophe.nextGenState? C st = none := by simp [nextGenState?, h]

@[simp, grind =] theorem SkewCatastropheStep.nextGenState?_atLeastTwo (st : SkewLayer × ℕ)
    (s : SkewCatastropheStep) : s.nextGenState? {y : ℕ | 2 ≤ y} st = s.nextState? st := by
  cases s with
  | up | downBlack | downRed => rfl
  | catastrophe =>
    by_cases h : 2 ≤ st.2
    · have hm : st.2 ∈ {y : ℕ | 2 ≤ y} := h; simp [nextGenState?_catastrophe_of_mem hm, h]
    · have hm : st.2 ∉ {y : ℕ | 2 ≤ y} := h; simp [nextGenState?_catastrophe_of_notMem hm, h]

/-- Characterization of valid transitions `s.nextGenState? C st = some st'` for `C : Set ℕ`. -/
theorem SkewCatastropheStep.nextGenState?_eq_some_iff {C : Set ℕ} {st st' : SkewLayer × ℕ}
    {s : SkewCatastropheStep} :
    s.nextGenState? C st = some st' ↔
      (s = .up ∧ st.1 ≠ .downRedLayer ∧ st' = (.upLayer, st.2 + 1)) ∨
      (s = .downBlack ∧ ∃ y, st.2 = y + 1 ∧ st' = (.downBlackLayer, y)) ∨
      (s = .downRed ∧ st.1 ≠ .upLayer ∧ ∃ y, st.2 = y + 1 ∧ st' = (.downRedLayer, y)) ∨
      (s = .catastrophe ∧ st.2 ∈ C ∧ st' = (.upLayer, 0)) := by
  rcases st with ⟨L, y⟩; cases s with
  | up => cases L <;> simp [eq_comm]
  | downBlack => cases y <;> simp [eq_comm]
  | downRed => cases L <;> cases y <;> simp [eq_comm]
  | catastrophe => by_cases h : y ∈ C <;> simp [h, eq_comm]

/-- A walk of length `n` in the three-layer skew Dyck automaton with catastrophe set `C`. -/
structure SkewGenLayerWalk (C : Set ℕ) (n : ℕ) where
  /-- Sequence of `n` elementary steps. -/
  steps : Fin n → SkewCatastropheStep
  /-- Sequence of `(layer, height)` states at times `0, 1, …, n`. -/
  state : Fin (n + 1) → SkewLayer × ℕ
  /-- Every automaton walk starts at `(.upLayer, 0)`. -/
  state_zero : state 0 = (.upLayer, 0)
  /-- Each transition obeys `SkewCatastropheStep.nextGenState? C`. -/
  step_valid : ∀ k : Fin n, (steps k).nextGenState? C (state k.castSucc) = some (state k.succ)

namespace SkewGenLayerWalk

variable {C : Set ℕ} {n : ℕ}

@[simp, grind =] theorem state_zero_eq (w : SkewGenLayerWalk C n) : w.state 0 = (.upLayer, 0) :=
  w.state_zero

/-- Two generalized three-layer walks with the same steps have identical states, hence are equal. -/
@[ext] theorem ext {w₁ w₂ : SkewGenLayerWalk C n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hstate : ∀ j : Fin (n + 1), w₁.state j = w₂.state j := by
    refine Fin.induction (by rw [w₁.state_zero, w₂.state_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k; rw [h k, ih, w₂.step_valid k] at h₁; exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨funext h, funext hstate⟩

/-- Injectivity of `SkewGenLayerWalk.steps`. -/
theorem steps_injective (C : Set ℕ) (n : ℕ) :
    Function.Injective (SkewGenLayerWalk.steps (C := C) (n := n)) := fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `SkewGenLayerWalk C n` induced by its step sequence. -/
instance instDecidableEq : DecidableEq (SkewGenLayerWalk C n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps)
    ⟨fun h ↦ steps_injective C n h, congrArg steps⟩

/-- The final `(layer, height)` state reached by a walk of length `n`. -/
def endState (w : SkewGenLayerWalk C n) : SkewLayer × ℕ := w.state (Fin.last n)

/-- Unfolding equation for `SkewGenLayerWalk.endState`. -/
theorem endState_def (w : SkewGenLayerWalk C n) : w.endState = w.state (Fin.last n) := by rfl

/-- The final layer reached by a walk of length `n`. -/
def endLayer (w : SkewGenLayerWalk C n) : SkewLayer := w.endState.1

/-- Unfolding equation for `SkewGenLayerWalk.endLayer`. -/
theorem endLayer_def (w : SkewGenLayerWalk C n) : w.endLayer = w.endState.1 := by rfl

/-- The final height reached by a walk of length `n`. -/
def endHeight (w : SkewGenLayerWalk C n) : ℕ := w.endState.2

/-- Unfolding equation for `SkewGenLayerWalk.endHeight`. -/
theorem endHeight_def (w : SkewGenLayerWalk C n) : w.endHeight = w.endState.2 := by rfl

/-- The unique empty walk of length `0` at `(.upLayer, 0)`. -/
def nil (C : Set ℕ) : SkewGenLayerWalk C 0 :=
  ⟨Fin.elim0, fun _ ↦ (.upLayer, 0), rfl, fun k ↦ Fin.elim0 k⟩

@[simp, grind =] theorem endState_nil (C : Set ℕ) : (nil C).endState = (.upLayer, 0) := by rfl

/-- Unique generalized three-layer walk of length `0`. -/
instance instUniqueZero (C : Set ℕ) : Unique (SkewGenLayerWalk C 0) :=
  ⟨⟨nil C⟩, fun w ↦ @ext C 0 w (nil C) fun k ↦ Fin.elim0 k⟩

/-- Prefix walk of length `n` obtained by dropping the final step of a walk of length `n + 1`. -/
def init (w : SkewGenLayerWalk C (n + 1)) : SkewGenLayerWalk C n where
  steps k := w.steps k.castSucc
  state j := w.state j.castSucc
  state_zero := w.state_zero
  step_valid k := by rw [← Fin.succ_castSucc]; exact w.step_valid k.castSucc

@[simp, grind =] theorem init_steps (w : SkewGenLayerWalk C (n + 1)) (k : Fin n) :
    w.init.steps k = w.steps k.castSucc := by rfl

/-- The final step of a generalized three-layer walk of length `n + 1`. -/
def lastStep (w : SkewGenLayerWalk C (n + 1)) : SkewCatastropheStep := w.steps (Fin.last n)

/-- Unfolding equation for `SkewGenLayerWalk.lastStep`. -/
theorem lastStep_def (w : SkewGenLayerWalk C (n + 1)) : w.lastStep = w.steps (Fin.last n) := by rfl

/-- The final step of `w` transitions from `w.init.endState` to `w.endState`. -/
theorem lastStep_nextGenState? (w : SkewGenLayerWalk C (n + 1)) :
    w.lastStep.nextGenState? C w.init.endState = some w.endState := by
  simp only [lastStep_def, endState_def, init, ← Fin.succ_last]; exact w.step_valid (Fin.last n)

/-- Append a valid step `s` reaching state `st` to the end of a generalized three-layer walk. -/
def snoc (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep) (st : SkewLayer × ℕ)
    (hs : s.nextGenState? C w.endState = some st) : SkewGenLayerWalk C (n + 1) where
  steps := Fin.snoc w.steps s
  state := Fin.snoc w.state st
  state_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, w.state_zero]
  step_valid k := Fin.lastCases
    (by simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, endState_def] using hs)
    (fun i ↦ by simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using w.step_valid i) k

@[simp, grind =] theorem snoc_steps_castSucc (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep)
    (st : SkewLayer × ℕ) (hs : s.nextGenState? C w.endState = some st) (k : Fin n) :
    (w.snoc s st hs).steps k.castSucc = w.steps k := by simp [snoc]
@[simp, grind =] theorem snoc_steps_last (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep)
    (st : SkewLayer × ℕ) (hs : s.nextGenState? C w.endState = some st) :
    (w.snoc s st hs).steps (Fin.last n) = s := by simp [snoc]
@[simp, grind =] theorem snoc_init (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep)
    (st : SkewLayer × ℕ) (hs : s.nextGenState? C w.endState = some st) :
    (w.snoc s st hs).init = w := by ext k; simp [snoc]
@[simp, grind =] theorem snoc_lastStep (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep)
    (st : SkewLayer × ℕ) (hs : s.nextGenState? C w.endState = some st) :
    (w.snoc s st hs).lastStep = s := by simp [snoc, lastStep]
@[simp, grind =] theorem snoc_endState (w : SkewGenLayerWalk C n) (s : SkewCatastropheStep)
    (st : SkewLayer × ℕ) (hs : s.nextGenState? C w.endState = some st) :
    (w.snoc s st hs).endState = st := by simp [snoc, endState]

/-- Decomposition of generalized three-layer walks of length `n + 1` into prefix and last step. -/
noncomputable def equivInitLastStep (C : Set ℕ) (n : ℕ) :
    SkewGenLayerWalk C (n + 1) ≃
      Σ w : SkewGenLayerWalk C n,
        { s : SkewCatastropheStep // (s.nextGenState? C w.endState).isSome } where
  toFun w := ⟨w.init, ⟨w.lastStep, by rw [w.lastStep_nextGenState?]; rfl⟩⟩
  invFun p :=
    p.1.snoc p.2.1 ((p.2.1.nextGenState? C p.1.endState).get p.2.2) (Option.some_get p.2.2).symm
  left_inv w := by ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k; simp [lastStep_def]
  right_inv p := by rcases p with ⟨w, ⟨s, hs⟩⟩; ext <;> simp

/-- `Fintype` instance on `SkewGenLayerWalk C n` for an arbitrary catastrophe level set `C`. -/
noncomputable instance instFintype (C : Set ℕ) : ∀ {n : ℕ}, Fintype (SkewGenLayerWalk C n)
  | 0 => Fintype.ofSubsingleton (nil C)
  | n + 1 => by
    classical
    let _ : Fintype (SkewGenLayerWalk C n) := instFintype C
    exact Fintype.ofEquiv _ (equivInitLastStep C n).symm

/-- At step `j`, the height coordinate of any generalized three-layer walk is at most `j`. -/
theorem height_le_val (w : SkewGenLayerWalk C n) (j : Fin (n + 1)) : (w.state j).2 ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := SkewCatastropheStep.nextGenState?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; omega)

/-- The final height of a generalized three-layer walk of length `n` is at most `n`. -/
theorem endHeight_le (w : SkewGenLayerWalk C n) : w.endHeight ≤ n := w.height_le_val (Fin.last n)

end SkewGenLayerWalk

/-- Generalized three-layer skew Dyck walks of length `n` with catastrophe set `C` at `(L, j)`. -/
abbrev SkewGenLayerWalkAt (C : Set ℕ) (L : SkewLayer) (n j : ℕ) : Type :=
  { w : SkewGenLayerWalk C n // w.endState = (L, j) }

/-- Canonical equivalence specializing `SkewGenLayerWalk {y : ℕ | 2 ≤ y} n` to `SkewLayerWalk n`. -/
def skewGenLayerWalkAtLeastTwoEquiv (n : ℕ) :
    SkewGenLayerWalk {y : ℕ | 2 ≤ y} n ≃ SkewLayerWalk n where
  toFun w := ⟨w.steps, w.state, w.state_zero, fun k ↦ by
    simpa only [SkewCatastropheStep.nextGenState?_atLeastTwo] using w.step_valid k⟩
  invFun w := ⟨w.steps, w.state, w.state_zero, fun k ↦ by
    simpa only [SkewCatastropheStep.nextGenState?_atLeastTwo] using w.step_valid k⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem skewGenLayerWalkAtLeastTwoEquiv_steps {n : ℕ}
    (w : SkewGenLayerWalk {y : ℕ | 2 ≤ y} n) (k : Fin n) :
    (skewGenLayerWalkAtLeastTwoEquiv n w).steps k = w.steps k := by rfl
@[simp, grind =] theorem skewGenLayerWalkAtLeastTwoEquiv_state {n : ℕ}
    (w : SkewGenLayerWalk {y : ℕ | 2 ≤ y} n) (j : Fin (n + 1)) :
    (skewGenLayerWalkAtLeastTwoEquiv n w).state j = w.state j := by rfl
@[simp, grind =] theorem skewGenLayerWalkAtLeastTwoEquiv_endState {n : ℕ}
    (w : SkewGenLayerWalk {y : ℕ | 2 ≤ y} n) :
    (skewGenLayerWalkAtLeastTwoEquiv n w).endState = w.endState := by rfl
@[simp, grind =] theorem skewGenLayerWalkAtLeastTwoEquiv_endHeight {n : ℕ}
    (w : SkewGenLayerWalk {y : ℕ | 2 ≤ y} n) :
    (skewGenLayerWalkAtLeastTwoEquiv n w).endHeight = w.endHeight := by rfl

private theorem nextGenState?_empty_eq_nextState?_of_ne_catastrophe (st : SkewLayer × ℕ)
    {s : SkewCatastropheStep} (hs : s ≠ .catastrophe) :
    s.nextGenState? ∅ st = s.nextState? st := by
  cases s <;> first | rfl | exact absurd rfl hs

private def skewGenLayerWalkEmptyEquivLayerFree (n : ℕ) :
    SkewGenLayerWalk ∅ n ≃ { w : SkewLayerWalk n // w.IsCatastropheFree } where
  toFun w :=
    have hfree : ∀ k : Fin n, w.steps k ≠ .catastrophe := fun k hk ↦ by
      have hv := w.step_valid k
      rw [hk, SkewCatastropheStep.nextGenState?_catastrophe_of_notMem (Set.notMem_empty _)] at hv
      exact absurd hv (by simp)
    ⟨⟨w.steps, w.state, w.state_zero, fun k ↦ by
      rw [← nextGenState?_empty_eq_nextState?_of_ne_catastrophe _ (hfree k)]
      exact w.step_valid k⟩, hfree⟩
  invFun w := ⟨w.1.steps, w.1.state, w.1.state_zero, fun k ↦ by
    rw [nextGenState?_empty_eq_nextState?_of_ne_catastrophe _ (w.2 k)]; exact w.1.step_valid k⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Canonical equivalence between `SkewGenLayerWalk ∅ n` and catastrophe-free decorated skew Dyck
walks of length `n`. -/
def skewGenLayerWalkEmptyEquivCatastropheFree (n : ℕ) :
    SkewGenLayerWalk ∅ n ≃ { w : SkewCatastropheWalk n // w.IsCatastropheFree } :=
  (skewGenLayerWalkEmptyEquivLayerFree n).trans
    (Equiv.subtypeEquiv (skewCatastropheWalkEquivLayerWalk n).symm fun _ ↦
      (skewCatastropheWalkEquivLayerWalk_symm_isCatastropheFree _).symm)

@[simp, grind =] theorem skewGenLayerWalkEmptyEquivCatastropheFree_steps {n : ℕ}
    (w : SkewGenLayerWalk ∅ n) (k : Fin n) :
    (skewGenLayerWalkEmptyEquivCatastropheFree n w).1.steps k = w.steps k := by rfl
@[simp, grind =] theorem skewGenLayerWalkEmptyEquivCatastropheFree_height {n : ℕ}
    (w : SkewGenLayerWalk ∅ n) (j : Fin (n + 1)) :
    (skewGenLayerWalkEmptyEquivCatastropheFree n w).1.height j = (w.state j).2 := by rfl

/-! ### 4. Counting Functions and Combinatorial Last-Step Recurrences -/

/-- Number of three-layer skew Dyck walks of length `n` ending in `(.upLayer, j)`. -/
def skewFCount (n j : ℕ) : ℕ := Fintype.card (SkewLayerWalkAt .upLayer n j)
/-- Unfolding equation for `skewFCount`. -/
theorem skewFCount_def (n j : ℕ) :
    skewFCount n j = Fintype.card (SkewLayerWalkAt .upLayer n j) := by rfl

/-- Number of three-layer skew Dyck walks of length `n` ending in `(.downBlackLayer, j)`. -/
def skewGCount (n j : ℕ) : ℕ := Fintype.card (SkewLayerWalkAt .downBlackLayer n j)
/-- Unfolding equation for `skewGCount`. -/
theorem skewGCount_def (n j : ℕ) :
    skewGCount n j = Fintype.card (SkewLayerWalkAt .downBlackLayer n j) := by rfl

/-- Number of three-layer skew Dyck walks of length `n` ending in `(.downRedLayer, j)`. -/
def skewHCount (n j : ℕ) : ℕ := Fintype.card (SkewLayerWalkAt .downRedLayer n j)
/-- Unfolding equation for `skewHCount`. -/
theorem skewHCount_def (n j : ℕ) :
    skewHCount n j = Fintype.card (SkewLayerWalkAt .downRedLayer n j) := by rfl

/-- Number of decorated skew Dyck excursions with catastrophes of length `n`. -/
def skewExcursionCount (n : ℕ) : ℕ := Fintype.card (SkewCatastropheExcursion n)
/-- Unfolding equation for `skewExcursionCount`. -/
theorem skewExcursionCount_def (n : ℕ) :
    skewExcursionCount n = Fintype.card (SkewCatastropheExcursion n) := by rfl

/-- Total number of open-ended decorated skew Dyck walks with catastrophes of length `n`. -/
def skewOpenCount (n : ℕ) : ℕ := Fintype.card (SkewCatastropheWalk n)
/-- Unfolding equation for `skewOpenCount`. -/
theorem skewOpenCount_def (n : ℕ) : skewOpenCount n = Fintype.card (SkewCatastropheWalk n) := by rfl

/-- Number of generalized three-layer walks of length `n` with catastrophe set `C` at
`(.upLayer, j)`. -/
noncomputable def skewGenFCount (C : Set ℕ) (n j : ℕ) : ℕ :=
  Fintype.card (SkewGenLayerWalkAt C .upLayer n j)
/-- Unfolding equation for `skewGenFCount`. -/
theorem skewGenFCount_def (C : Set ℕ) (n j : ℕ) :
    skewGenFCount C n j = Fintype.card (SkewGenLayerWalkAt C .upLayer n j) := by rfl

/-- Number of generalized three-layer walks of length `n` with catastrophe set `C` at
`(.downBlackLayer, j)`. -/
noncomputable def skewGenGCount (C : Set ℕ) (n j : ℕ) : ℕ :=
  Fintype.card (SkewGenLayerWalkAt C .downBlackLayer n j)
/-- Unfolding equation for `skewGenGCount`. -/
theorem skewGenGCount_def (C : Set ℕ) (n j : ℕ) :
    skewGenGCount C n j = Fintype.card (SkewGenLayerWalkAt C .downBlackLayer n j) := by rfl

/-- Number of generalized three-layer walks of length `n` with catastrophe set `C` at
`(.downRedLayer, j)`. -/
noncomputable def skewGenHCount (C : Set ℕ) (n j : ℕ) : ℕ :=
  Fintype.card (SkewGenLayerWalkAt C .downRedLayer n j)
/-- Unfolding equation for `skewGenHCount`. -/
theorem skewGenHCount_def (C : Set ℕ) (n j : ℕ) :
    skewGenHCount C n j = Fintype.card (SkewGenLayerWalkAt C .downRedLayer n j) := by rfl

/-- Number of generalized three-layer excursions of length `n` with catastrophe set `C`. -/
noncomputable def skewGenExcursionCount (C : Set ℕ) (n : ℕ) : ℕ :=
  Fintype.card { w : SkewGenLayerWalk C n // w.endHeight = 0 }
/-- Unfolding equation for `skewGenExcursionCount`. -/
theorem skewGenExcursionCount_def (C : Set ℕ) (n : ℕ) :
    skewGenExcursionCount C n = Fintype.card { w : SkewGenLayerWalk C n // w.endHeight = 0 } := by
  rfl

/-- Total number of open-ended generalized three-layer walks of length `n` with catastrophe set
`C`. -/
noncomputable def skewGenOpenCount (C : Set ℕ) (n : ℕ) : ℕ := Fintype.card (SkewGenLayerWalk C n)
/-- Unfolding equation for `skewGenOpenCount`. -/
theorem skewGenOpenCount_def (C : Set ℕ) (n : ℕ) :
    skewGenOpenCount C n = Fintype.card (SkewGenLayerWalk C n) := by rfl

private def skewGenLayerWalkAtAtLeastTwoEquiv (L : SkewLayer) (n j : ℕ) :
    SkewGenLayerWalkAt {y : ℕ | 2 ≤ y} L n j ≃ SkewLayerWalkAt L n j :=
  Equiv.subtypeEquiv (skewGenLayerWalkAtLeastTwoEquiv n) fun _ ↦ Iff.rfl

@[simp, grind =] theorem skewGenFCount_atLeastTwo (n j : ℕ) :
    skewGenFCount {y : ℕ | 2 ≤ y} n j = skewFCount n j :=
  Fintype.card_congr (skewGenLayerWalkAtAtLeastTwoEquiv .upLayer n j)
@[simp, grind =] theorem skewGenGCount_atLeastTwo (n j : ℕ) :
    skewGenGCount {y : ℕ | 2 ≤ y} n j = skewGCount n j :=
  Fintype.card_congr (skewGenLayerWalkAtAtLeastTwoEquiv .downBlackLayer n j)
@[simp, grind =] theorem skewGenHCount_atLeastTwo (n j : ℕ) :
    skewGenHCount {y : ℕ | 2 ≤ y} n j = skewHCount n j :=
  Fintype.card_congr (skewGenLayerWalkAtAtLeastTwoEquiv .downRedLayer n j)

@[simp, grind =] theorem skewGenExcursionCount_atLeastTwo (n : ℕ) :
    skewGenExcursionCount {y : ℕ | 2 ≤ y} n = skewExcursionCount n := by
  have e₁ : { w : SkewGenLayerWalk {y : ℕ | 2 ≤ y} n // w.endHeight = 0 } ≃
      { w : SkewLayerWalk n // w.endHeight = 0 } :=
    Equiv.subtypeEquiv (skewGenLayerWalkAtLeastTwoEquiv n) fun _ ↦ Iff.rfl
  have e₂ : { w : SkewLayerWalk n // w.endHeight = 0 } ≃ SkewCatastropheExcursion n :=
    Equiv.subtypeEquiv (skewCatastropheWalkEquivLayerWalk n).symm fun _ ↦ Iff.rfl
  exact Fintype.card_congr (e₁.trans e₂)

@[simp, grind =] theorem skewGenOpenCount_atLeastTwo (n : ℕ) :
    skewGenOpenCount {y : ℕ | 2 ≤ y} n = skewOpenCount n :=
  Fintype.card_congr <|
    (skewGenLayerWalkAtLeastTwoEquiv n).trans (skewCatastropheWalkEquivLayerWalk n).symm

@[simp, grind =] theorem skewGenFCount_zero (C : Set ℕ) (j : ℕ) :
    skewGenFCount C 0 j = if j = 0 then 1 else 0 := by
  rw [skewGenFCount_def]; split_ifs with hj
  · subst hj
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨.nil C, SkewGenLayerWalk.endState_nil C⟩,
        fun w ↦ Subtype.ext (Subsingleton.elim w.1 (.nil C))⟩
  · refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦ hj ?_⟩
    rw [Subsingleton.elim w (.nil C), SkewGenLayerWalk.endState_nil] at hw
    exact (Prod.mk.inj hw).2.symm

private theorem card_skewGenLayerWalkAt_zero_of_ne (C : Set ℕ) {L : SkewLayer} (hL : L ≠ .upLayer)
    (j : ℕ) : Fintype.card (SkewGenLayerWalkAt C L 0 j) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨w, hw⟩ ↦ hL ?_⟩
  rw [Subsingleton.elim w (.nil C), SkewGenLayerWalk.endState_nil] at hw
  exact (Prod.mk.inj hw).1.symm

@[simp, grind =] theorem skewGenGCount_zero (C : Set ℕ) (j : ℕ) : skewGenGCount C 0 j = 0 :=
  card_skewGenLayerWalkAt_zero_of_ne C (by decide) j
@[simp, grind =] theorem skewGenHCount_zero (C : Set ℕ) (j : ℕ) : skewGenHCount C 0 j = 0 :=
  card_skewGenLayerWalkAt_zero_of_ne C (by decide) j
@[simp, grind =] theorem skewFCount_zero (j : ℕ) : skewFCount 0 j = if j = 0 then 1 else 0 := by
  rw [← skewGenFCount_atLeastTwo, skewGenFCount_zero]
@[simp, grind =] theorem skewGCount_zero (j : ℕ) : skewGCount 0 j = 0 := by
  rw [← skewGenGCount_atLeastTwo, skewGenGCount_zero]
@[simp, grind =] theorem skewHCount_zero (j : ℕ) : skewHCount 0 j = 0 := by
  rw [← skewGenHCount_atLeastTwo, skewGenHCount_zero]

private theorem card_skewGenLayerWalkAt_eq_zero_of_lt {C : Set ℕ} {L : SkewLayer} {n j : ℕ}
    (h : n < j) : Fintype.card (SkewGenLayerWalkAt C L n j) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
  have hj : w.endHeight = j := congrArg Prod.snd hw
  exact Nat.not_le_of_gt h (hj ▸ w.endHeight_le)

/-- No generalized walk of length `n` can end in `.upLayer` at height `j > n`. -/
theorem skewGenFCount_eq_zero_of_lt {C : Set ℕ} {n j : ℕ} (h : n < j) : skewGenFCount C n j = 0 :=
  card_skewGenLayerWalkAt_eq_zero_of_lt h
/-- No generalized walk of length `n` can end in `.downBlackLayer` at height `j > n`. -/
theorem skewGenGCount_eq_zero_of_lt {C : Set ℕ} {n j : ℕ} (h : n < j) : skewGenGCount C n j = 0 :=
  card_skewGenLayerWalkAt_eq_zero_of_lt h
/-- No generalized walk of length `n` can end in `.downRedLayer` at height `j > n`. -/
theorem skewGenHCount_eq_zero_of_lt {C : Set ℕ} {n j : ℕ} (h : n < j) : skewGenHCount C n j = 0 :=
  card_skewGenLayerWalkAt_eq_zero_of_lt h
/-- No three-layer walk of length `n` can end in `.upLayer` at height `j > n`. -/
theorem skewFCount_eq_zero_of_lt {n j : ℕ} (h : n < j) : skewFCount n j = 0 := by
  rw [← skewGenFCount_atLeastTwo, skewGenFCount_eq_zero_of_lt h]
/-- No three-layer walk of length `n` can end in `.downBlackLayer` at height `j > n`. -/
theorem skewGCount_eq_zero_of_lt {n j : ℕ} (h : n < j) : skewGCount n j = 0 := by
  rw [← skewGenGCount_atLeastTwo, skewGenGCount_eq_zero_of_lt h]
/-- No three-layer walk of length `n` can end in `.downRedLayer` at height `j > n`. -/
theorem skewHCount_eq_zero_of_lt {n j : ℕ} (h : n < j) : skewHCount n j = 0 := by
  rw [← skewGenHCount_atLeastTwo, skewGenHCount_eq_zero_of_lt h]

private def genWalkEndHeightEquivSumLayers (C : Set ℕ) (n j : ℕ) :
    { w : SkewGenLayerWalk C n // w.endHeight = j } ≃
      (SkewGenLayerWalkAt C .upLayer n j ⊕ SkewGenLayerWalkAt C .downBlackLayer n j) ⊕
        SkewGenLayerWalkAt C .downRedLayer n j where
  toFun w :=
    if h1 : w.1.endState.1 = .upLayer then .inl (.inl ⟨w.1, Prod.ext h1 w.2⟩)
    else if h2 : w.1.endState.1 = .downBlackLayer then .inl (.inr ⟨w.1, Prod.ext h2 w.2⟩)
    else .inr ⟨w.1, Prod.ext (by cases hL : w.1.endState.1 <;> simp_all) w.2⟩
  invFun
    | .inl (.inl w) | .inl (.inr w) | .inr w => ⟨w.1, congrArg Prod.snd w.2⟩
  left_inv w := by rcases w with ⟨w, hw⟩; dsimp only; split_ifs <;> rfl
  right_inv
    | .inl (.inl ⟨w, hw⟩) | .inl (.inr ⟨w, hw⟩) | .inr ⟨w, hw⟩ => by
      dsimp only; split_ifs with h1 h2 <;> first | rfl | (exfalso; simp_all)

private theorem card_genWalk_endHeight_eq (C : Set ℕ) (n j : ℕ) :
    Fintype.card { w : SkewGenLayerWalk C n // w.endHeight = j } =
      skewGenFCount C n j + skewGenGCount C n j + skewGenHCount C n j := by
  rw [Fintype.card_congr (genWalkEndHeightEquivSumLayers C n j),
    Fintype.card_sum, Fintype.card_sum]; rfl

/-- Partition of generalized skew excursions of length `n` into the three layers at height `0`. -/
theorem skewGenExcursionCount_eq (C : Set ℕ) (n : ℕ) :
    skewGenExcursionCount C n =
      skewGenFCount C n 0 + skewGenGCount C n 0 + skewGenHCount C n 0 :=
  card_genWalk_endHeight_eq C n 0

/-- Partition of decorated skew Dyck excursions with catastrophes of length `n` into the three
layers at height `0` (`[z^n] (f_0 + g_0 + h_0)`). -/
theorem skewExcursionCount_eq (n : ℕ) :
    skewExcursionCount n = skewFCount n 0 + skewGCount n 0 + skewHCount n 0 := by
  rw [← skewGenExcursionCount_atLeastTwo, skewGenExcursionCount_eq,
    skewGenFCount_atLeastTwo, skewGenGCount_atLeastTwo, skewGenHCount_atLeastTwo]

private def genWalkEquivSigmaEndHeight (C : Set ℕ) (n : ℕ) :
    SkewGenLayerWalk C n ≃
      Σ j : Fin (n + 1), { w : SkewGenLayerWalk C n // w.endHeight = j.val } where
  toFun w := ⟨⟨w.endHeight, Nat.lt_succ_of_le w.endHeight_le⟩, ⟨w, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨j, hj⟩, ⟨w, hw⟩⟩; dsimp only at hw ⊢; subst hw; rfl

/-- Total number of open-ended generalized skew walks of length `n` decomposed by final height
`0 ≤ j ≤ n` and layer. -/
theorem skewGenOpenCount_eq_sum (C : Set ℕ) (n : ℕ) :
    skewGenOpenCount C n =
      ∑ j ∈ Finset.range (n + 1),
        (skewGenFCount C n j + skewGenGCount C n j + skewGenHCount C n j) := by
  rw [skewGenOpenCount_def, Fintype.card_congr (genWalkEquivSigmaEndHeight C n),
    Fintype.card_sigma, Fin.sum_univ_eq_sum_range
      (fun j ↦ Fintype.card { w : SkewGenLayerWalk C n // w.endHeight = j }) (n + 1)]
  exact Finset.sum_congr rfl fun j _ ↦ card_genWalk_endHeight_eq C n j

/-- Total number of open-ended decorated skew Dyck walks with catastrophes of length `n` decomposed
by final height `0 ≤ j ≤ n` and layer. -/
theorem skewOpenCount_eq_sum (n : ℕ) :
    skewOpenCount n =
      ∑ j ∈ Finset.range (n + 1), (skewFCount n j + skewGCount n j + skewHCount n j) := by
  rw [← skewGenOpenCount_atLeastTwo, skewGenOpenCount_eq_sum]
  simp only [skewGenFCount_atLeastTwo, skewGenGCount_atLeastTwo, skewGenHCount_atLeastTwo]

private theorem nextGenState?_eq_upLayer_zero_iff (C : Set ℕ) (st : SkewLayer × ℕ)
    (s : SkewCatastropheStep) :
    s.nextGenState? C st = some (.upLayer, 0) ↔ s = .catastrophe ∧ st.2 ∈ C := by
  rcases st with ⟨L, y⟩; cases s <;> simp [SkewCatastropheStep.nextGenState?_eq_some_iff]

private def genFSuccZeroEquiv (C : Set ℕ) (n : ℕ) :
    SkewGenLayerWalkAt C .upLayer (n + 1) 0 ≃
      Σ i : Fin (n + 1), { w : SkewGenLayerWalk C n // w.endHeight = i.val ∧ i.val ∈ C } where
  toFun w :=
    have hv := (nextGenState?_eq_upLayer_zero_iff C _ _).mp
      (by rw [w.1.lastStep_nextGenState?, w.2])
    ⟨⟨w.1.init.endHeight, Nat.lt_succ_of_le w.1.init.endHeight_le⟩, ⟨w.1.init, rfl, hv.2⟩⟩
  invFun p :=
    have hs := (nextGenState?_eq_upLayer_zero_iff C p.2.1.endState .catastrophe).mpr
      ⟨rfl, by change p.2.1.endHeight ∈ C; rw [p.2.2.1]; exact p.2.2.2⟩
    ⟨p.2.1.snoc .catastrophe (.upLayer, 0) hs, by simp⟩
  left_inv w := by
    have hv := (nextGenState?_eq_upLayer_zero_iff C _ _).mp
      (by rw [w.1.lastStep_nextGenState?, w.2])
    apply Subtype.ext; ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k
    rw [SkewGenLayerWalk.snoc_steps_last, ← hv.1, SkewGenLayerWalk.lastStep_def]
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨w₀, hw₀, hmem⟩⟩; dsimp only at hw₀ ⊢; subst hw₀; ext <;> simp

/-- Combinatorial last-step recurrence at `(.upLayer, 0)` for an arbitrary catastrophe level set
`C`: every walk in `SkewGenLayerWalkAt C .upLayer (n + 1) 0` arises by appending `.catastrophe` to
a walk of length `n` whose final height lies in `C`. -/
theorem skewGenFCount_succ_zero (C : Set ℕ) (n : ℕ) :
    skewGenFCount C (n + 1) 0 =
      ∑ i ∈ Finset.range (n + 1),
        C.indicator
          (fun i ↦ skewGenFCount C n i + skewGenGCount C n i + skewGenHCount C n i) i := by
  classical
  rw [skewGenFCount_def, Fintype.card_congr (genFSuccZeroEquiv C n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ Fintype.card { w : SkewGenLayerWalk C n // w.endHeight = i ∧ i ∈ C }) (n + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ C
  · have e : { w : SkewGenLayerWalk C n // w.endHeight = i ∧ i ∈ C } ≃
        { w : SkewGenLayerWalk C n // w.endHeight = i } :=
      Equiv.subtypeEquivRight fun _ ↦ and_iff_left hi
    rw [Fintype.card_congr e, card_genWalk_endHeight_eq, Set.indicator_of_mem hi]
  · rw [Fintype.card_eq_zero_iff.mpr ⟨fun w ↦ hi w.2.2⟩, Set.indicator_of_notMem hi]

/-- Combinatorial last-step recurrence at `(.upLayer, 0)` (`f_0` equation): walks of length `n + 1`
ending in `(.upLayer, 0)` come via `.catastrophe` from any layer at height `2 ≤ i ≤ n + 1`. -/
theorem skewFCount_succ_zero (n : ℕ) :
    skewFCount (n + 1) 0 =
      ∑ i ∈ Finset.Icc 2 (n + 1), (skewFCount n i + skewGCount n i + skewHCount n i) := by
  let C : Set ℕ := {y : ℕ | 2 ≤ y}
  let a : ℕ → ℕ := fun i ↦ skewFCount n i + skewGCount n i + skewHCount n i
  have ha_top : C.indicator a (n + 1) = 0 := Set.indicator_apply_eq_zero.mpr fun _ ↦ by
    simp [a, skewFCount_eq_zero_of_lt (Nat.lt_succ_self n),
      skewGCount_eq_zero_of_lt (Nat.lt_succ_self n),
      skewHCount_eq_zero_of_lt (Nat.lt_succ_self n)]
  rw [← skewGenFCount_atLeastTwo, skewGenFCount_succ_zero]
  simp only [skewGenFCount_atLeastTwo, skewGenGCount_atLeastTwo, skewGenHCount_atLeastTwo]
  change ∑ i ∈ Finset.range (n + 1), C.indicator a i = ∑ i ∈ Finset.Icc 2 (n + 1), a i
  have hadd : ∑ i ∈ Finset.range (n + 1), C.indicator a i =
      ∑ i ∈ Finset.range (n + 2), C.indicator a i := by
    rw [Finset.sum_range_succ (C.indicator a) (n + 1), ha_top, add_zero]
  rw [hadd, ← Finset.sum_subset (s₁ := Finset.Icc 2 (n + 1)) (s₂ := Finset.range (n + 2))]
  · exact Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_Icc.mp hi).1 a
  · exact fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hni
    have hlt : i ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact Set.indicator_of_notMem (fun h2 ↦ hni (Finset.mem_Icc.mpr ⟨h2, hlt⟩)) a

private def genTwoLayerPredEquiv (C : Set ℕ) (n : ℕ) (L' L₁ L₂ : SkewLayer) (j' j₀ : ℕ)
    (s₀ : SkewCatastropheStep) (hne : L₁ ≠ L₂)
    (hiff : ∀ (st : SkewLayer × ℕ) (s : SkewCatastropheStep),
      s.nextGenState? C st = some (L', j') ↔ s = s₀ ∧ (st = (L₁, j₀) ∨ st = (L₂, j₀))) :
    SkewGenLayerWalkAt C L' (n + 1) j' ≃
      SkewGenLayerWalkAt C L₁ n j₀ ⊕ SkewGenLayerWalkAt C L₂ n j₀ where
  toFun w :=
    have hv := (hiff w.1.init.endState w.1.lastStep).mp (by rw [w.1.lastStep_nextGenState?, w.2])
    if h1 : w.1.init.endState = (L₁, j₀) then .inl ⟨w.1.init, h1⟩
    else .inr ⟨w.1.init, hv.2.resolve_left h1⟩
  invFun
    | .inl w₀ => ⟨w₀.1.snoc s₀ (L', j') ((hiff _ _).mpr ⟨rfl, .inl w₀.2⟩), by simp⟩
    | .inr w₀ => ⟨w₀.1.snoc s₀ (L', j') ((hiff _ _).mpr ⟨rfl, .inr w₀.2⟩), by simp⟩
  left_inv w := by
    have hv := (hiff w.1.init.endState w.1.lastStep).mp (by rw [w.1.lastStep_nextGenState?, w.2])
    dsimp only; split_ifs <;>
    · apply Subtype.ext; ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k
      rw [SkewGenLayerWalk.snoc_steps_last, ← hv.1, SkewGenLayerWalk.lastStep_def]
  right_inv
    | .inl ⟨w₀, hw₀⟩ => by dsimp only; split_ifs <;> simp_all
    | .inr ⟨w₀, hw₀⟩ => by
      dsimp only; split_ifs with h1
      · simp only [SkewGenLayerWalk.snoc_init, hw₀, Prod.mk.injEq, and_true] at h1
        exact absurd h1.symm hne
      · simp

/-- Combinatorial last-step recurrence at `(.upLayer, i + 1)` for arbitrary `C : Set ℕ`: walks come
via `.up` from `(.upLayer, i)` or `(.downBlackLayer, i)`. -/
theorem skewGenFCount_succ_succ (C : Set ℕ) (n i : ℕ) :
    skewGenFCount C (n + 1) (i + 1) = skewGenFCount C n i + skewGenGCount C n i := by
  have hiff (st : SkewLayer × ℕ) (s : SkewCatastropheStep) :
      s.nextGenState? C st = some (.upLayer, i + 1) ↔
        s = .up ∧ (st = (.upLayer, i) ∨ st = (.downBlackLayer, i)) := by
    rcases st with ⟨L, y⟩; cases s <;> cases L <;>
      simp [SkewCatastropheStep.nextGenState?_eq_some_iff]
  rw [skewGenFCount_def, Fintype.card_congr
    (genTwoLayerPredEquiv C n .upLayer .upLayer .downBlackLayer (i + 1) i .up (by decide) hiff),
    Fintype.card_sum]; rfl

/-- Combinatorial last-step recurrence at `(.upLayer, i + 1)` (`f_{i+1} = z f_i + z g_i`). -/
theorem skewFCount_succ_succ (n i : ℕ) :
    skewFCount (n + 1) (i + 1) = skewFCount n i + skewGCount n i := by
  rw [← skewGenFCount_atLeastTwo, skewGenFCount_succ_succ,
    skewGenFCount_atLeastTwo, skewGenGCount_atLeastTwo]

private theorem nextGenState?_eq_downBlackLayer_iff (C : Set ℕ) (st : SkewLayer × ℕ)
    (s : SkewCatastropheStep) (i : ℕ) :
    s.nextGenState? C st = some (.downBlackLayer, i) ↔ s = .downBlack ∧ st.2 = i + 1 := by
  rcases st with ⟨L, y⟩; cases s <;> cases y <;>
    simp [SkewCatastropheStep.nextGenState?_eq_some_iff]

private def genGSuccEquiv (C : Set ℕ) (n i : ℕ) :
    SkewGenLayerWalkAt C .downBlackLayer (n + 1) i ≃
      { w : SkewGenLayerWalk C n // w.endHeight = i + 1 } where
  toFun w := ⟨w.1.init, ((nextGenState?_eq_downBlackLayer_iff C _ _ i).mp
    (by rw [w.1.lastStep_nextGenState?, w.2])).2⟩
  invFun w₀ := ⟨w₀.1.snoc .downBlack (.downBlackLayer, i)
    ((nextGenState?_eq_downBlackLayer_iff C _ _ i).mpr ⟨rfl, w₀.2⟩), by simp⟩
  left_inv w := by
    have hv := (nextGenState?_eq_downBlackLayer_iff C _ _ i).mp
      (by rw [w.1.lastStep_nextGenState?, w.2])
    apply Subtype.ext; ext k; refine Fin.lastCases ?_ (fun _ ↦ by simp) k
    rw [SkewGenLayerWalk.snoc_steps_last, ← hv.1, SkewGenLayerWalk.lastStep_def]
  right_inv w₀ := by rcases w₀ with ⟨w₀, hw₀⟩; simp

/-- Combinatorial last-step recurrence at `(.downBlackLayer, i)` for arbitrary `C : Set ℕ`: walks
come via `.downBlack` from any of the three layers at height `i + 1`. -/
theorem skewGenGCount_succ (C : Set ℕ) (n i : ℕ) :
    skewGenGCount C (n + 1) i =
      skewGenFCount C n (i + 1) + skewGenGCount C n (i + 1) + skewGenHCount C n (i + 1) := by
  rw [skewGenGCount_def, Fintype.card_congr (genGSuccEquiv C n i), card_genWalk_endHeight_eq]

/-- Combinatorial last-step recurrence at `(.downBlackLayer, i)`
(`g_i = z f_{i+1} + z g_{i+1} + z h_{i+1}`). -/
theorem skewGCount_succ (n i : ℕ) :
    skewGCount (n + 1) i = skewFCount n (i + 1) + skewGCount n (i + 1) + skewHCount n (i + 1) := by
  rw [← skewGenGCount_atLeastTwo, skewGenGCount_succ,
    skewGenFCount_atLeastTwo, skewGenGCount_atLeastTwo, skewGenHCount_atLeastTwo]

/-- Combinatorial last-step recurrence at `(.downRedLayer, i)` for arbitrary `C : Set ℕ`: walks
come via `.downRed` from `(.downRedLayer, i + 1)` or `(.downBlackLayer, i + 1)`. -/
theorem skewGenHCount_succ (C : Set ℕ) (n i : ℕ) :
    skewGenHCount C (n + 1) i = skewGenHCount C n (i + 1) + skewGenGCount C n (i + 1) := by
  have hiff (st : SkewLayer × ℕ) (s : SkewCatastropheStep) :
      s.nextGenState? C st = some (.downRedLayer, i) ↔
        s = .downRed ∧ (st = (.downRedLayer, i + 1) ∨ st = (.downBlackLayer, i + 1)) := by
    rcases st with ⟨L, y⟩; cases s <;> cases L <;> cases y <;>
      simp [SkewCatastropheStep.nextGenState?_eq_some_iff]
  rw [skewGenHCount_def, Fintype.card_congr
    (genTwoLayerPredEquiv C n .downRedLayer .downRedLayer .downBlackLayer i (i + 1) .downRed
      (by decide) hiff), Fintype.card_sum]; rfl

/-- Combinatorial last-step recurrence at `(.downRedLayer, i)` (`h_i = z h_{i+1} + z g_{i+1}`). -/
theorem skewHCount_succ (n i : ℕ) :
    skewHCount (n + 1) i = skewHCount n (i + 1) + skewGCount n (i + 1) := by
  rw [← skewGenHCount_atLeastTwo, skewGenHCount_succ,
    skewGenHCount_atLeastTwo, skewGenGCount_atLeastTwo]

/-! ### 5. Fast Dynamic Programming and Explicit Initial Count Sequences -/

private abbrev SkewLayerTriple : Type := ℕ × ℕ × ℕ

private def skewRowGet (row : List SkewLayerTriple) (j : ℕ) : SkewLayerTriple :=
  (row[j]?).getD (0, 0, 0)

private def skewNextTriple (n : ℕ) (row : List SkewLayerTriple) : ℕ → SkewLayerTriple
  | 0 =>
    let f0 := (List.range n).foldl (fun acc k ↦
      let t := skewRowGet row (k + 2); acc + (t.1 + t.2.1 + t.2.2)) 0
    let t1 := skewRowGet row 1
    (f0, t1.1 + t1.2.1 + t1.2.2, t1.2.2 + t1.2.1)
  | i + 1 =>
    let ti := skewRowGet row i
    let ti2 := skewRowGet row (i + 2)
    (ti.1 + ti.2.1, ti2.1 + ti2.2.1 + ti2.2.2, ti2.2.2 + ti2.2.1)

private def skewDPRow : ℕ → List SkewLayerTriple
  | 0 => [(1, 0, 0)]
  | n + 1 => let row := skewDPRow n; (List.range (n + 2)).map (skewNextTriple n row)

private theorem skewFoldl_range_add (f : ℕ → ℕ) :
    ∀ m : ℕ, (List.range m).foldl (fun acc k ↦ acc + f k) 0 = ∑ k ∈ Finset.range m, f k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, skewFoldl_range_add f m]

private theorem sum_Icc_two_succ_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 (n + 1), f i = ∑ k ∈ Finset.range n, f (k + 2) := by
  have heq : Finset.Icc 2 (n + 1) = (Finset.range n).map ⟨(· + 2), add_left_injective 2⟩ := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun h ↦ ⟨i - 2, by omega, by dsimp; omega⟩, fun ⟨k, hk, hi⟩ ↦ by dsimp at hi; omega⟩
  rw [heq, Finset.sum_map]; rfl

private theorem skewRowGet_skewDPRow :
    ∀ (n j : ℕ), skewRowGet (skewDPRow n) j = (skewFCount n j, skewGCount n j, skewHCount n j)
  | 0, 0 | 0, _ + 1 => by simp [skewRowGet, skewDPRow]
  | n + 1, j => by
    rw [skewRowGet, skewDPRow]
    by_cases hj : j < n + 2
    · rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      cases j with
      | zero =>
        simp only [skewNextTriple, skewFoldl_range_add]
        have hf0 : ∑ k ∈ Finset.range n,
            ((skewRowGet (skewDPRow n) (k + 2)).1 + (skewRowGet (skewDPRow n) (k + 2)).2.1 +
              (skewRowGet (skewDPRow n) (k + 2)).2.2) = skewFCount (n + 1) 0 := by
          rw [skewFCount_succ_zero, sum_Icc_two_succ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [skewRowGet_skewDPRow n (k + 2)]
        rw [hf0, skewRowGet_skewDPRow n 1, ← skewGCount_succ, ← skewHCount_succ]
      | succ i =>
        rw [skewNextTriple, skewRowGet_skewDPRow n i, skewRowGet_skewDPRow n (i + 2)]
        dsimp only; rw [← skewGCount_succ, ← skewFCount_succ_succ, ← skewHCount_succ]
    · have hgt : n + 1 < j := by omega
      have hlen : ((List.range (n + 2)).map (skewNextTriple n (skewDPRow n))).length ≤ j := by
        simp; omega
      rw [List.getElem?_eq_none hlen, Option.getD_none,
        skewFCount_eq_zero_of_lt hgt, skewGCount_eq_zero_of_lt hgt, skewHCount_eq_zero_of_lt hgt]

private def skewFZeroDP (n : ℕ) : ℕ := (skewRowGet (skewDPRow n) 0).1
private theorem skewFCount_zero_eq_dp (n : ℕ) : skewFCount n 0 = skewFZeroDP n := by
  simp [skewFZeroDP, skewRowGet_skewDPRow]

private def skewExcursionDP (n : ℕ) : ℕ :=
  let t := skewRowGet (skewDPRow n) 0; t.1 + t.2.1 + t.2.2
private theorem skewExcursionCount_eq_dp (n : ℕ) : skewExcursionCount n = skewExcursionDP n := by
  rw [skewExcursionCount_eq]; simp [skewExcursionDP, skewRowGet_skewDPRow]

private def skewOpenDP (n : ℕ) : ℕ :=
  let row := skewDPRow n
  (List.range (n + 1)).foldl (fun acc j ↦ let t := skewRowGet row j; acc + (t.1 + t.2.1 + t.2.2)) 0
private theorem skewOpenCount_eq_dp (n : ℕ) : skewOpenCount n = skewOpenDP n := by
  rw [skewOpenCount_eq_sum, skewOpenDP, skewFoldl_range_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [skewRowGet_skewDPRow n j]

/-- Explicit values of `skewFCount n 0` (`[z^n] f_0(z)`) for `0 ≤ n ≤ 13`. -/
theorem map_skewFCount_zero_range :
    (List.range 14).map (fun n ↦ skewFCount n 0) =
      [1, 0, 0, 1, 1, 4, 6, 18, 31, 85, 157, 410, 792, 2004] := by
  rw [List.map_congr_left fun n _ ↦ skewFCount_zero_eq_dp n]; rfl

/-- Explicit values of `skewExcursionCount n` (`[z^n] (f_0(z) + g_0(z) + h_0(z))`) for
`0 ≤ n ≤ 12`. -/
theorem map_skewExcursionCount_range :
    (List.range 13).map skewExcursionCount =
      [1, 0, 1, 1, 4, 5, 17, 25, 76, 125, 353, 625, 1681] := by
  rw [List.map_congr_left fun n _ ↦ skewExcursionCount_eq_dp n]; rfl

/-- Explicit values of `skewOpenCount n` for `0 ≤ n ≤ 11`. -/
theorem map_skewOpenCount_range :
    (List.range 12).map skewOpenCount =
      [1, 1, 2, 4, 9, 18, 41, 85, 193, 410, 929, 2004] := by
  rw [List.map_congr_left fun n _ ↦ skewOpenCount_eq_dp n]; rfl

end Papers.arxiv_2201_02518
