module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v1),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Skew Dyck Paths with Air Pockets: Combinatorial Model and Level Recursions

Combinatorial model, maximal black-down-run compression bijection, three-layer partition,
generating series, and level recursions for partial skew Dyck paths with air pockets
(`arXiv:2202.10205v1`, Section 4).

## Main declarations

- **Ordinary & air-pocket skew Dyck paths**: `SkewDyckStep`, `SkewDyckStep.nextHeight?`,
  `SkewDyckStep.evalHeight`, `SkewDyckStep.ValidAdj`, `SkewDyckPath`, `SkewAirPocketStep`,
  `SkewAirPocketStep.isDownBlack`, `SkewAirPocketStep.nextHeight?`, `SkewAirPocketStep.evalHeight`,
  `SkewAirPocketStep.ValidAdj`, `SkewAirPocketDyckPath`, `le_length_of_skewAirPocketDyckPath`,
  `isEmpty_skewAirPocketDyckPath_of_gt`, `skewDyckCompressEquiv`.
- **Three-layer partition, generating series, and recursions**:
  `SkewAirPocketDyckPath.InSkewTopLayer`, `SkewAirPocketDyckPath.InSkewMidLayer`,
  `SkewAirPocketDyckPath.InSkewBotLayer`, `skewLayerPartitionEquiv`, `skewTopCount`,
  `skewMidCount`, `skewBotCount`, `skewAirPocketCount`, `skewTopSeries`, `skewMidSeries`,
  `skewBotSeries`, `skewAirPocketSeries`, `skewTopSeries_add_mid_add_bot`, `skewTopSeries_zero`,
  `skewTopSeries_succ`, `coeff_zero_skewMidSeries`, `coeff_succ_skewMidSeries`,
  `skewBotSeries_eq`, `card_skewAirPocketDyckPath_five_zero`,
  `coeff_five_skewAirPocketSeries_zero`.

## Source correspondence

- Section 4, Figure 3: `SkewDyckStep`, `SkewDyckStep.ValidAdj`,
  `SkewDyckPath`.
- Section 4, Figure 4: `SkewAirPocketStep`, `SkewAirPocketStep.ValidAdj`,
  `SkewAirPocketDyckPath`, `skewDyckCompressEquiv`.
- Section 4 generating functions $a_k(z), b_k(z), c_k(z)$ and level recursions: `skewTopSeries`,
  `skewMidSeries`, `skewBotSeries`, `skewAirPocketSeries`, `skewTopSeries_zero`,
  `skewTopSeries_succ`, `coeff_zero_skewMidSeries`, `coeff_succ_skewMidSeries`, `skewBotSeries_eq`.

## Formalization Notes

In `arXiv:2202.10205v1`, Section 4 (final displayed expansion at $k = 0$), the printed series
begins $1 + z^2 + z^3 + 3z^4 + 7z^5 + 17z^6 + \cdots$; under the Section 4 model and level
recursions, the exact counts at $k = 0$ for $n = 0, \dots, 6$ are $1, 0, 1, 1, 3, 5, 13$
(`card_skewAirPocketDyckPath_five_zero`, `coeff_five_skewAirPocketSeries_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries

/-! ### 1. Ordinary skew Dyck paths -/

/-- Elementary steps of an ordinary skew Dyck path: up, black down, or red down. -/
inductive SkewDyckStep : Type
  /-- North-east up-step increasing height by `1`. -/
  | up : SkewDyckStep
  /-- South-east black down-step decreasing height by `1`. -/
  | downBlack : SkewDyckStep
  /-- South-west red down-step decreasing height by `1`. -/
  | downRed : SkewDyckStep
  deriving DecidableEq, Repr

/-- Finite enumeration of `SkewDyckStep`. -/
instance SkewDyckStep.instFintype : Fintype SkewDyckStep :=
  ⟨{.up, .downBlack, .downRed}, by rintro (_ | _ | _) <;> simp⟩

/-- Partial height transition of a single `SkewDyckStep` from nonnegative height `y`. -/
def SkewDyckStep.nextHeight? (y : ℕ) : SkewDyckStep → Option ℕ
  | .up => some (y + 1) | .downBlack | .downRed => if 1 ≤ y then some (y - 1) else none
theorem SkewDyckStep.nextHeight?_def (y : ℕ) (s : SkewDyckStep) : s.nextHeight? y = match s with
    | .up => some (y + 1) | .downBlack | .downRed => if 1 ≤ y then some (y - 1) else none := by
  cases s <;> rfl
@[simp, grind =] theorem SkewDyckStep.nextHeight?_up (y : ℕ) :
    SkewDyckStep.up.nextHeight? y = some (y + 1) := rfl
@[simp, grind =] theorem SkewDyckStep.nextHeight?_downBlack (y : ℕ) :
    SkewDyckStep.downBlack.nextHeight? y = if 1 ≤ y then some (y - 1) else none := rfl
@[simp, grind =] theorem SkewDyckStep.nextHeight?_downRed (y : ℕ) :
    SkewDyckStep.downRed.nextHeight? y = if 1 ≤ y then some (y - 1) else none := rfl

/-- Iterated partial height evaluation along a list of `SkewDyckStep`s from height `y`. -/
def SkewDyckStep.evalHeight (y : ℕ) : List SkewDyckStep → Option ℕ
  | [] => some y | s :: l => (s.nextHeight? y).bind fun y' ↦ SkewDyckStep.evalHeight y' l
theorem SkewDyckStep.evalHeight_def (y : ℕ) (l : List SkewDyckStep) :
    SkewDyckStep.evalHeight y l = match l with
      | [] => some y
      | s :: l' => (s.nextHeight? y).bind fun y' ↦ SkewDyckStep.evalHeight y' l' := by
  cases l <;> rfl
@[simp, grind =] theorem SkewDyckStep.evalHeight_nil (y : ℕ) :
    SkewDyckStep.evalHeight y [] = some y := rfl
@[simp, grind =] theorem SkewDyckStep.evalHeight_cons (y : ℕ) (s : SkewDyckStep)
    (l : List SkewDyckStep) : SkewDyckStep.evalHeight y (s :: l) =
      (s.nextHeight? y).bind fun y' ↦ SkewDyckStep.evalHeight y' l := rfl
@[simp, grind =] theorem SkewDyckStep.evalHeight_append (y : ℕ) (l₁ l₂ : List SkewDyckStep) :
    SkewDyckStep.evalHeight y (l₁ ++ l₂) =
      (SkewDyckStep.evalHeight y l₁).bind fun y' ↦ SkewDyckStep.evalHeight y' l₂ := by
  induction l₁ generalizing y with
  | nil => simp
  | cons s l₁ ih =>
    simp only [List.cons_append, SkewDyckStep.evalHeight_cons]; cases s.nextHeight? y <;> simp [ih]

/-- Adjacency relation on `SkewDyckStep` forbidding `(up, downRed)` and `(downRed, up)`. -/
def SkewDyckStep.ValidAdj (s₁ s₂ : SkewDyckStep) : Prop :=
  (s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧ (s₁ ≠ .downRed ∨ s₂ ≠ .up)
theorem SkewDyckStep.validAdj_def (s₁ s₂ : SkewDyckStep) :
    SkewDyckStep.ValidAdj s₁ s₂ = ((s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧ (s₁ ≠ .downRed ∨ s₂ ≠ .up)) := rfl
@[simp, grind =] theorem SkewDyckStep.validAdj_iff (s₁ s₂ : SkewDyckStep) :
    SkewDyckStep.ValidAdj s₁ s₂ ↔ (s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧ (s₁ ≠ .downRed ∨ s₂ ≠ .up) := Iff.rfl

/-- Decidability of `SkewDyckStep.ValidAdj`. -/
instance SkewDyckStep.instDecidableRelValidAdj : DecidableRel SkewDyckStep.ValidAdj :=
  fun s₁ s₂ ↦ inferInstanceAs (Decidable ((s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧ (s₁ ≠ .downRed ∨ s₂ ≠ .up)))

/-- A partial ordinary skew Dyck path of `p` steps from height `0` to height `k`. -/
@[ext] structure SkewDyckPath (p k : ℕ) : Type where
  /-- Underlying list of `p` elementary skew Dyck steps. -/
  steps : List SkewDyckStep
  /-- The step list has length `p`. -/
  length_steps : steps.length = p
  /-- Height evaluation from `0` stays nonnegative and terminates at `k`. -/
  evalHeight_steps : SkewDyckStep.evalHeight 0 steps = some k
  /-- Every adjacent pair of steps satisfies `SkewDyckStep.ValidAdj`. -/
  valid_adj : steps.IsChain SkewDyckStep.ValidAdj

/-- Decidable equality on `SkewDyckPath p k` induced by comparing underlying step lists. -/
instance SkewDyckPath.instDecidableEq (p k : ℕ) : DecidableEq (SkewDyckPath p k) :=
  fun a b ↦ decidable_of_iff (a.steps = b.steps) SkewDyckPath.ext_iff.symm

/-- Finite enumeration of `SkewDyckPath p k` via functions `Fin p → SkewDyckStep`. -/
instance SkewDyckPath.instFintype (p k : ℕ) : Fintype (SkewDyckPath p k) :=
  Fintype.ofEquiv { f : Fin p → SkewDyckStep // SkewDyckStep.evalHeight 0 (List.ofFn f) = some k ∧
      (List.ofFn f).IsChain SkewDyckStep.ValidAdj }
    { toFun := fun ⟨f, heval, hadj⟩ ↦ ⟨List.ofFn f, List.length_ofFn, heval, hadj⟩
      invFun := fun P ↦ ⟨fun i ↦ P.steps[i.1]'(by rw [P.length_steps]; exact i.2), by
        have hfn : (List.ofFn fun i : Fin p ↦ P.steps[i.1]'(by rw [P.length_steps]; exact i.2)) =
            P.steps := List.ext_getElem (by simp [P.length_steps]) fun _ _ _ ↦ by simp
        rw [hfn]; exact ⟨P.evalHeight_steps, P.valid_adj⟩⟩
      left_inv := fun ⟨f, _, _⟩ ↦ by ext i; simp
      right_inv := fun P ↦ SkewDyckPath.ext <|
        List.ext_getElem (by simp [P.length_steps]) fun _ _ _ ↦ by simp }

/-! ### 2. Skew Dyck paths with air pockets -/

/-- Steps of a skew Dyck path with air pockets: up, condensed black down of size `m : ℕ+`, or unit
red down. -/
inductive SkewAirPocketStep : Type
  /-- North-east up-step increasing height by `1`. -/
  | up : SkewAirPocketStep
  /-- Condensed giant black down-step decreasing height by `m ≥ 1`. -/
  | downBlack (m : ℕ+) : SkewAirPocketStep
  /-- South-west red down-step decreasing height by `1`. -/
  | downRed : SkewAirPocketStep
  deriving DecidableEq, Repr

/-- Boolean test recognizing whether a `SkewAirPocketStep` is a condensed black down-step. -/
def SkewAirPocketStep.isDownBlack : SkewAirPocketStep → Bool
  | .downBlack _ => true | _ => false

theorem SkewAirPocketStep.isDownBlack_def (s : SkewAirPocketStep) :
    s.isDownBlack = match s with | .downBlack _ => true | _ => false := rfl
@[simp, grind =] theorem SkewAirPocketStep.isDownBlack_up :
    SkewAirPocketStep.up.isDownBlack = false := rfl
@[simp, grind =] theorem SkewAirPocketStep.isDownBlack_downBlack (m : ℕ+) :
    (SkewAirPocketStep.downBlack m).isDownBlack = true := rfl
@[simp, grind =] theorem SkewAirPocketStep.isDownBlack_downRed :
    SkewAirPocketStep.downRed.isDownBlack = false := rfl

/-- Partial height transition of a single `SkewAirPocketStep` from nonnegative height `y`. -/
def SkewAirPocketStep.nextHeight? (y : ℕ) : SkewAirPocketStep → Option ℕ
  | .up => some (y + 1) | .downBlack m => if (m : ℕ) ≤ y then some (y - m) else none
  | .downRed => if 1 ≤ y then some (y - 1) else none
theorem SkewAirPocketStep.nextHeight?_def (y : ℕ) (s : SkewAirPocketStep) :
    s.nextHeight? y = match s with
      | .up => some (y + 1) | .downBlack m => if (m : ℕ) ≤ y then some (y - m) else none
      | .downRed => if 1 ≤ y then some (y - 1) else none := rfl
@[simp, grind =] theorem SkewAirPocketStep.nextHeight?_up (y : ℕ) :
    SkewAirPocketStep.up.nextHeight? y = some (y + 1) := rfl
@[simp, grind =] theorem SkewAirPocketStep.nextHeight?_downBlack (y : ℕ) (m : ℕ+) :
    (SkewAirPocketStep.downBlack m).nextHeight? y =
      if (m : ℕ) ≤ y then some (y - m) else none := rfl
@[simp, grind =] theorem SkewAirPocketStep.nextHeight?_downRed (y : ℕ) :
    SkewAirPocketStep.downRed.nextHeight? y = if 1 ≤ y then some (y - 1) else none := rfl

/-- Iterated partial height evaluation along a list of `SkewAirPocketStep`s from height `y`. -/
def SkewAirPocketStep.evalHeight (y : ℕ) : List SkewAirPocketStep → Option ℕ
  | [] => some y | s :: l => (s.nextHeight? y).bind fun y' ↦ SkewAirPocketStep.evalHeight y' l
theorem SkewAirPocketStep.evalHeight_def (y : ℕ) (l : List SkewAirPocketStep) :
    SkewAirPocketStep.evalHeight y l = match l with
      | [] => some y
      | s :: l' => (s.nextHeight? y).bind fun y' ↦ SkewAirPocketStep.evalHeight y' l' := by
  cases l <;> rfl
@[simp, grind =] theorem SkewAirPocketStep.evalHeight_nil (y : ℕ) :
    SkewAirPocketStep.evalHeight y [] = some y := rfl
@[simp, grind =] theorem SkewAirPocketStep.evalHeight_cons (y : ℕ) (s : SkewAirPocketStep)
    (l : List SkewAirPocketStep) : SkewAirPocketStep.evalHeight y (s :: l) =
      (s.nextHeight? y).bind fun y' ↦ SkewAirPocketStep.evalHeight y' l := rfl
@[simp, grind =] theorem SkewAirPocketStep.evalHeight_append (y : ℕ)
    (l₁ l₂ : List SkewAirPocketStep) : SkewAirPocketStep.evalHeight y (l₁ ++ l₂) =
      (SkewAirPocketStep.evalHeight y l₁).bind fun y' ↦ SkewAirPocketStep.evalHeight y' l₂ := by
  induction l₁ generalizing y with
  | nil => simp
  | cons s l₁ ih =>
    simp only [List.cons_append, SkewAirPocketStep.evalHeight_cons]
    cases s.nextHeight? y <;> simp [ih]

/-- Adjacency relation on `SkewAirPocketStep` forbidding `(up, downRed)`, `(downRed, up)`, and
consecutive black down-steps `(downBlack m₁, downBlack m₂)`. -/
def SkewAirPocketStep.ValidAdj (s₁ s₂ : SkewAirPocketStep) : Prop :=
  (s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧ (s₁ ≠ .downRed ∨ s₂ ≠ .up) ∧
    ¬ (s₁.isDownBlack = true ∧ s₂.isDownBlack = true)
theorem SkewAirPocketStep.validAdj_def (s₁ s₂ : SkewAirPocketStep) :
    SkewAirPocketStep.ValidAdj s₁ s₂ = ((s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧
      (s₁ ≠ .downRed ∨ s₂ ≠ .up) ∧ ¬ (s₁.isDownBlack = true ∧ s₂.isDownBlack = true)) := rfl
@[simp, grind =] theorem SkewAirPocketStep.validAdj_iff (s₁ s₂ : SkewAirPocketStep) :
    SkewAirPocketStep.ValidAdj s₁ s₂ ↔ (s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧
      (s₁ ≠ .downRed ∨ s₂ ≠ .up) ∧ ¬ (s₁.isDownBlack = true ∧ s₂.isDownBlack = true) := Iff.rfl

/-- Decidability of `SkewAirPocketStep.ValidAdj`. -/
instance SkewAirPocketStep.instDecidableRelValidAdj : DecidableRel SkewAirPocketStep.ValidAdj :=
  fun s₁ s₂ ↦ inferInstanceAs (Decidable ((s₁ ≠ .up ∨ s₂ ≠ .downRed) ∧
    (s₁ ≠ .downRed ∨ s₂ ≠ .up) ∧ ¬ (s₁.isDownBlack = true ∧ s₂.isDownBlack = true)))

/-- A partial skew Dyck path with air pockets of `n` steps from height `0` to height `k`. -/
@[ext] structure SkewAirPocketDyckPath (n k : ℕ) : Type where
  /-- Underlying list of `n` air-pocket skew Dyck steps. -/
  steps : List SkewAirPocketStep
  /-- The step list has length `n`. -/
  length_steps : steps.length = n
  /-- Height evaluation from `0` stays nonnegative and terminates at `k`. -/
  evalHeight_steps : SkewAirPocketStep.evalHeight 0 steps = some k
  /-- Every adjacent pair of steps satisfies `SkewAirPocketStep.ValidAdj`. -/
  valid_adj : steps.IsChain SkewAirPocketStep.ValidAdj

private theorem evalHeight_bounds {y k : ℕ} {l : List SkewAirPocketStep}
    (h : SkewAirPocketStep.evalHeight y l = some k) :
    k ≤ y + l.length ∧ ∀ m : ℕ+, .downBlack m ∈ l → (m : ℕ) ≤ y + l.length := by
  induction l generalizing y with
  | nil => simp only [SkewAirPocketStep.evalHeight_nil, Option.some.injEq] at h; simp [h]
  | cons s l ih =>
    obtain ⟨y', hy', hl⟩ := Option.bind_eq_some_iff.mp h
    have hstep : y' ≤ y + 1 := by
      cases s <;> simp only [SkewAirPocketStep.nextHeight?_up,
        SkewAirPocketStep.nextHeight?_downBlack, SkewAirPocketStep.nextHeight?_downRed] at hy'
      · simp only [Option.some.injEq] at hy'; omega
      all_goals split_ifs at hy'; simp only [Option.some.injEq] at hy'; omega
    obtain ⟨hk, hdrop⟩ := ih hl
    refine ⟨by simp only [List.length_cons]; omega, fun m hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [SkewAirPocketStep.nextHeight?_downBlack] at hy'
      split_ifs at hy'; simp only [List.length_cons]; omega
    · have := hdrop m hm'; simp only [List.length_cons]; omega

/-- The final height `k` of a skew Dyck path with air pockets of `n` steps is at most `n`. -/
theorem le_length_of_skewAirPocketDyckPath {n k : ℕ} (p : SkewAirPocketDyckPath n k) : k ≤ n := by
  have h := (evalHeight_bounds p.evalHeight_steps).1; rwa [p.length_steps, zero_add] at h

/-- No skew Dyck path with air pockets of `n` steps can end at height `k > n`. -/
theorem isEmpty_skewAirPocketDyckPath_of_gt {n k : ℕ} (h : n < k) :
    IsEmpty (SkewAirPocketDyckPath n k) :=
  ⟨fun p ↦ Nat.not_le_of_gt h (le_length_of_skewAirPocketDyckPath p)⟩

/-- Decidable equality on `SkewAirPocketDyckPath n k` induced by comparing step lists. -/
instance SkewAirPocketDyckPath.instDecidableEq (n k : ℕ) :
    DecidableEq (SkewAirPocketDyckPath n k) :=
  fun a b ↦ decidable_of_iff (a.steps = b.steps) SkewAirPocketDyckPath.ext_iff.symm

/-- Every condensed black down-step `.downBlack m` occurring in an `n`-step path has `m ≤ n`. -/
theorem SkewAirPocketDyckPath.drop_le_length {n k : ℕ} (p : SkewAirPocketDyckPath n k)
    {m : ℕ+} (hm : SkewAirPocketStep.downBlack m ∈ p.steps) : (m : ℕ) ≤ n := by
  have h := (evalHeight_bounds p.evalHeight_steps).2 m hm; rwa [p.length_steps, zero_add] at h

/-- Decode an element of `Option (Option (Fin B))` into a `SkewAirPocketStep` of drop `≤ B`. -/
def SkewAirPocketStep.ofBoundedOption (B : ℕ) : Option (Option (Fin B)) → SkewAirPocketStep
  | none => .up | some none => .downRed | some (some i) => .downBlack ⟨i.1 + 1, Nat.succ_pos _⟩

/-- Encode a `SkewAirPocketStep` of drop at most `B` into `Option (Option (Fin B))`. -/
def SkewAirPocketStep.toBoundedOption (B : ℕ) :
    (s : SkewAirPocketStep) → (∀ m : ℕ+, s = .downBlack m → (m : ℕ) ≤ B) → Option (Option (Fin B))
  | .up, _ => none | .downRed, _ => some none
  | .downBlack m, hs =>
      some (some ⟨(m : ℕ) - 1, by have hm1 : 1 ≤ (m : ℕ) := m.2; have := hs m rfl; omega⟩)

@[simp] theorem SkewAirPocketStep.toBoundedOption_ofBoundedOption (B : ℕ)
    (x : Option (Option (Fin B)))
    (hx : ∀ m : ℕ+, SkewAirPocketStep.ofBoundedOption B x = .downBlack m → (m : ℕ) ≤ B) :
    (SkewAirPocketStep.ofBoundedOption B x).toBoundedOption B hx = x := by
  rcases x with _ | (_ | j) <;> simp [ofBoundedOption, toBoundedOption]

@[simp] theorem SkewAirPocketStep.ofBoundedOption_toBoundedOption (B : ℕ)
    (s : SkewAirPocketStep) (hs : ∀ m : ℕ+, s = .downBlack m → (m : ℕ) ≤ B) :
    SkewAirPocketStep.ofBoundedOption B (s.toBoundedOption B hs) = s := by
  cases s with
  | up | downRed => rfl
  | downBlack m =>
    refine congrArg SkewAirPocketStep.downBlack (PNat.eq ?_)
    have hm1 : 1 ≤ (m : ℕ) := m.2; change (m : ℕ) - 1 + 1 = (m : ℕ); omega

/-- Finite enumeration of `SkewAirPocketDyckPath n k` by bounding black down-step sizes by `n`. -/
instance SkewAirPocketDyckPath.instFintype (n k : ℕ) : Fintype (SkewAirPocketDyckPath n k) :=
  Fintype.ofEquiv
    { f : Fin n → Option (Option (Fin n)) //
        SkewAirPocketStep.evalHeight 0
            (List.ofFn fun i ↦ SkewAirPocketStep.ofBoundedOption n (f i)) = some k ∧
          (List.ofFn fun i ↦ SkewAirPocketStep.ofBoundedOption n (f i)).IsChain
            SkewAirPocketStep.ValidAdj }
    { toFun := fun ⟨f, heval, hadj⟩ ↦
        ⟨List.ofFn fun i ↦ SkewAirPocketStep.ofBoundedOption n (f i), List.length_ofFn, heval, hadj⟩
      invFun := fun P ↦ ⟨fun i ↦ (P.steps[i.1]'(by rw [P.length_steps]; exact i.2)).toBoundedOption
          n (fun m hm ↦ P.drop_le_length (hm ▸ List.getElem_mem _)), by
        have hfn : (List.ofFn fun i : Fin n ↦ SkewAirPocketStep.ofBoundedOption n
            ((P.steps[i.1]'(by rw [P.length_steps]; exact i.2)).toBoundedOption n
              (fun m hm ↦ P.drop_le_length (hm ▸ List.getElem_mem _)))) = P.steps :=
          List.ext_getElem (by simp [P.length_steps]) fun _ _ _ ↦ by simp
        rw [hfn]; exact ⟨P.evalHeight_steps, P.valid_adj⟩⟩
      left_inv := fun ⟨f, _, _⟩ ↦ by ext i; simp
      right_inv := fun P ↦ SkewAirPocketDyckPath.ext <|
        List.ext_getElem (by simp [P.length_steps]) fun _ _ _ ↦ by simp }

/-! ### 3. Maximal black-down-run compression equivalence -/

/-- Prepend one `SkewDyckStep` onto a compressed `SkewAirPocketStep` list, merging black runs. -/
def skewCompressCons : SkewDyckStep → List SkewAirPocketStep → List SkewAirPocketStep
  | .up, cs => .up :: cs | .downRed, cs => .downRed :: cs
  | .downBlack, .downBlack m :: cs => .downBlack (m + 1) :: cs
  | .downBlack, cs => .downBlack 1 :: cs

/-- Compress a list of ordinary `SkewDyckStep`s by condensing maximal `.downBlack` runs. -/
def compressSkewSteps : List SkewDyckStep → List SkewAirPocketStep
  | [] => [] | s :: l => skewCompressCons s (compressSkewSteps l)

theorem compressSkewSteps_def (l : List SkewDyckStep) : compressSkewSteps l =
    match l with | [] => [] | s :: l' => skewCompressCons s (compressSkewSteps l') := by
  cases l <;> rfl
@[simp, grind =] theorem compressSkewSteps_nil : compressSkewSteps [] = [] := rfl
@[simp, grind =] theorem compressSkewSteps_cons (s : SkewDyckStep) (l : List SkewDyckStep) :
    compressSkewSteps (s :: l) = skewCompressCons s (compressSkewSteps l) := rfl

/-- Expand a single `SkewAirPocketStep` into a non-empty list of ordinary `SkewDyckStep`s. -/
def expandSkewStep : SkewAirPocketStep → List SkewDyckStep
  | .up => [.up] | .downBlack m => List.replicate (m : ℕ) .downBlack | .downRed => [.downRed]

theorem expandSkewStep_def (s : SkewAirPocketStep) : expandSkewStep s = match s with
    | .up => [.up] | .downBlack m => List.replicate (m : ℕ) .downBlack | .downRed => [.downRed] :=
  rfl
@[simp, grind =] theorem expandSkewStep_up : expandSkewStep .up = [.up] := rfl
@[simp, grind =] theorem expandSkewStep_downBlack (m : ℕ+) :
    expandSkewStep (.downBlack m) = List.replicate (m : ℕ) .downBlack := rfl
@[simp, grind =] theorem expandSkewStep_downRed : expandSkewStep .downRed = [.downRed] := rfl

/-- Expand a list of `SkewAirPocketStep`s into ordinary `SkewDyckStep`s. -/
def expandSkewSteps (cs : List SkewAirPocketStep) : List SkewDyckStep := cs.flatMap expandSkewStep

theorem expandSkewSteps_def (cs : List SkewAirPocketStep) :
    expandSkewSteps cs = cs.flatMap expandSkewStep := rfl
@[simp, grind =] theorem expandSkewSteps_nil : expandSkewSteps [] = [] := rfl
@[simp, grind =] theorem expandSkewSteps_cons (s : SkewAirPocketStep)
    (cs : List SkewAirPocketStep) :
    expandSkewSteps (s :: cs) = expandSkewStep s ++ expandSkewSteps cs := rfl

private theorem expandSkewSteps_skewCompressCons (s : SkewDyckStep) (cs : List SkewAirPocketStep) :
    expandSkewSteps (skewCompressCons s cs) = s :: expandSkewSteps cs := by
  cases s with
  | up | downRed => rfl
  | downBlack =>
    cases cs with
    | nil => rfl
    | cons c _ => cases c <;> simp [skewCompressCons, PNat.add_coe, List.replicate_succ]

/-- Expanding the black-down-run compression of any step list recovers the original step list. -/
@[simp, grind =] theorem expandSkewSteps_compressSkewSteps (l : List SkewDyckStep) :
    expandSkewSteps (compressSkewSteps l) = l := by
  induction l with | nil => rfl | cons s l ih => simp [expandSkewSteps_skewCompressCons, ih]

private theorem compress_replicate_downBlack_append (k : ℕ) (l : List SkewDyckStep)
    (h : ∀ c ∈ (compressSkewSteps l).head?, c.isDownBlack = false) :
    compressSkewSteps (List.replicate (k + 1) .downBlack ++ l) =
      .downBlack ⟨k + 1, Nat.succ_pos k⟩ :: compressSkewSteps l := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.singleton_append, compressSkewSteps_cons]
    rcases hcs : compressSkewSteps l with _ | ⟨c, _⟩; · rfl
    rw [hcs] at h; cases c <;> simp_all [skewCompressCons]
  | succ k ih => rw [List.replicate_succ, List.cons_append, compressSkewSteps_cons, ih]; rfl

/-- Compressing the expansion of a valid air-pocket step list recovers the original list. -/
theorem compressSkewSteps_expandSkewSteps {cs : List SkewAirPocketStep}
    (h : cs.IsChain SkewAirPocketStep.ValidAdj) : compressSkewSteps (expandSkewSteps cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs' ih =>
    have htail := List.IsChain.tail h
    cases c with
    | up | downRed => simp [skewCompressCons, ih htail]
    | downBlack m =>
      have hm1 : 1 ≤ (m : ℕ) := m.2; have hm : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
      have hhead : ∀ c₂ ∈ (compressSkewSteps (expandSkewSteps cs')).head?,
          c₂.isDownBlack = false := by
        rw [ih htail]; rcases cs' with _ | ⟨c₂, _⟩; · simp
        have hadj := (List.isChain_cons_cons.mp h).1
        intro x hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx; cases c₂ with | up | downRed => rfl | downBlack _ => simp at hadj
      simp only [expandSkewSteps_cons, expandSkewStep_downBlack]
      rw [hm, compress_replicate_downBlack_append _ _ hhead, ih htail]
      exact congrArg (· :: cs') (congrArg SkewAirPocketStep.downBlack (PNat.eq hm.symm))

private theorem evalHeight_replicate_downBlack (y k : ℕ) :
    SkewDyckStep.evalHeight y (List.replicate (k + 1) .downBlack) =
      if k + 1 ≤ y then some (y - (k + 1)) else none := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, SkewDyckStep.evalHeight_cons, SkewDyckStep.nextHeight?_downBlack]
    split_ifs with h1 h2
    · have hk : k + 1 ≤ y - 1 := by omega
      simp only [Option.bind_some, ih, hk, ↓reduceIte, Option.some.injEq]; omega
    · have hk : ¬ (k + 1 ≤ y - 1) := by omega
      simp only [Option.bind_some, ih, hk, ↓reduceIte]
    · omega
    · rfl

/-- Evaluating heights on the expanded ordinary step list agrees with the air-pocket step list. -/
@[simp, grind =] theorem evalHeight_expandSkewSteps (y : ℕ) (cs : List SkewAirPocketStep) :
    SkewDyckStep.evalHeight y (expandSkewSteps cs) = SkewAirPocketStep.evalHeight y cs := by
  induction cs generalizing y with
  | nil => rfl
  | cons c cs ih =>
    rw [expandSkewSteps_cons, SkewDyckStep.evalHeight_append, SkewAirPocketStep.evalHeight_cons]
    cases c with
    | up => simp [ih]
    | downRed =>
      simp only [expandSkewStep_downRed, SkewDyckStep.evalHeight_cons, SkewDyckStep.evalHeight_nil,
        SkewDyckStep.nextHeight?_downRed, SkewAirPocketStep.nextHeight?_downRed]
      split_ifs <;> simp [ih]
    | downBlack m =>
      have hm1 : 1 ≤ (m : ℕ) := m.2; have hm : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
      simp only [expandSkewStep_downBlack, SkewAirPocketStep.nextHeight?_downBlack]
      rw [hm, evalHeight_replicate_downBlack, ← hm]; split_ifs <;> simp [ih]

/-- Evaluating heights on the compressed step list agrees with the ordinary step list. -/
@[simp, grind =] theorem evalHeight_compressSkewSteps (y : ℕ) (l : List SkewDyckStep) :
    SkewAirPocketStep.evalHeight y (compressSkewSteps l) = SkewDyckStep.evalHeight y l := by
  rw [← evalHeight_expandSkewSteps, expandSkewSteps_compressSkewSteps]

private def toUnitSkewStep : SkewAirPocketStep → SkewDyckStep
  | .up => .up | .downBlack _ => .downBlack | .downRed => .downRed
private theorem head?_skewCompressCons_map (s : SkewDyckStep) (cs : List SkewAirPocketStep) :
    ((skewCompressCons s cs).head?).map toUnitSkewStep = some s := by
  cases s with
  | up | downRed => rfl
  | downBlack => cases cs with | nil => rfl | cons c _ => cases c <;> rfl
private theorem validAdj_iff_toUnitSkewStep (c₁ c₂ : SkewAirPocketStep) :
    SkewAirPocketStep.ValidAdj c₁ c₂ ↔
      SkewDyckStep.ValidAdj (toUnitSkewStep c₁) (toUnitSkewStep c₂) ∧
        ¬ (c₁.isDownBlack = true ∧ c₂.isDownBlack = true) := by
  cases c₁ <;> cases c₂ <;> simp [toUnitSkewStep]

/-- Compressing a valid ordinary skew Dyck step list yields a valid air-pocket step list. -/
theorem isChain_compressSkewSteps {l : List SkewDyckStep} (h : l.IsChain SkewDyckStep.ValidAdj) :
    (compressSkewSteps l).IsChain SkewAirPocketStep.ValidAdj := by
  induction l with
  | nil => simp
  | cons s l ih =>
    cases l with
    | nil => cases s <;> simp [skewCompressCons]
    | cons s₂ l' =>
      obtain ⟨hs, htail⟩ := List.isChain_cons_cons.mp h
      have ih' := ih htail
      have hhead := head?_skewCompressCons_map s₂ (compressSkewSteps l')
      rw [← compressSkewSteps_cons] at hhead
      cases hcs : compressSkewSteps (s₂ :: l') with
      | nil => simp [hcs] at hhead
      | cons c₂ cs' =>
        rw [hcs] at hhead ih'
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
        subst hhead; rw [compressSkewSteps_cons, hcs]
        cases c₂ with
        | up | downRed => cases s <;> simp_all [skewCompressCons, toUnitSkewStep]
        | downBlack m =>
          cases s with
          | up | downRed => exact List.isChain_cons_cons.mpr ⟨by simp, ih'⟩
          | downBlack =>
            cases cs' with
            | nil => simp [skewCompressCons]
            | cons c₃ _ =>
              obtain ⟨hc₂₃, hcs''⟩ := List.isChain_cons_cons.mp ih'
              exact List.isChain_cons_cons.mpr ⟨by simpa using hc₂₃, hcs''⟩

private theorem head?_expandSkewSteps (cs : List SkewAirPocketStep) :
    (expandSkewSteps cs).head? = cs.head?.map toUnitSkewStep := by
  rcases cs with _ | ⟨_ | m | _, _⟩ <;> try rfl
  have hm1 : 1 ≤ (m : ℕ) := m.2
  have hm : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
  rw [expandSkewSteps_cons, expandSkewStep_downBlack, hm]; rfl

private theorem isChain_cons_of_head? {s₀ : SkewDyckStep} {l : List SkewDyckStep}
    (hl : l.IsChain SkewDyckStep.ValidAdj) (hhead : ∀ s ∈ l.head?, SkewDyckStep.ValidAdj s₀ s) :
    (s₀ :: l).IsChain SkewDyckStep.ValidAdj := by
  cases l with | nil => simp | cons s _ => exact List.isChain_cons_cons.mpr ⟨hhead s rfl, hl⟩

private theorem isChain_replicate_downBlack_append (k : ℕ) (l : List SkewDyckStep)
    (hl : l.IsChain SkewDyckStep.ValidAdj)
    (hhead : ∀ s ∈ l.head?, SkewDyckStep.ValidAdj .downBlack s) :
    (List.replicate (k + 1) SkewDyckStep.downBlack ++ l).IsChain SkewDyckStep.ValidAdj := by
  induction k with
  | zero => exact isChain_cons_of_head? hl hhead
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    rw [List.replicate_succ, List.cons_append] at ih
    exact List.isChain_cons_cons.mpr ⟨by simp, ih⟩

/-- Expanding a valid air-pocket step list yields a valid ordinary skew Dyck step list. -/
theorem isChain_expandSkewSteps {cs : List SkewAirPocketStep}
    (h : cs.IsChain SkewAirPocketStep.ValidAdj) :
    (expandSkewSteps cs).IsChain SkewDyckStep.ValidAdj := by
  induction cs with
  | nil => simp
  | cons c cs' ih =>
    have ih' := ih (List.IsChain.tail h)
    have hhead : ∀ s ∈ (expandSkewSteps cs').head?, SkewDyckStep.ValidAdj (toUnitSkewStep c) s := by
      rw [head?_expandSkewSteps]; cases cs' with
      | nil => simp
      | cons c₂ _ =>
        simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
        exact ((validAdj_iff_toUnitSkewStep c c₂).mp (List.isChain_cons_cons.mp h).1).1
    cases c with
    | up | downRed => exact isChain_cons_of_head? ih' hhead
    | downBlack m =>
      have hm1 : 1 ≤ (m : ℕ) := m.2
      have hm : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
      simp only [expandSkewSteps_cons, expandSkewStep_downBlack]
      rw [hm]; exact isChain_replicate_downBlack_append _ _ ih' hhead

/-- Two length-indexed `SkewDyckPath` pairs are equal whenever their step lists are equal. -/
theorem SkewDyckPath.sigma_ext {k : ℕ} {x y : (p : ℕ) × SkewDyckPath p k}
    (h : x.2.steps = y.2.steps) : x = y := by
  rcases x with ⟨p₁, P₁⟩; rcases y with ⟨p₂, P₂⟩
  have hp : p₁ = p₂ := by rw [← P₁.length_steps, h, P₂.length_steps]
  subst hp; exact congrArg (Sigma.mk p₁) (SkewDyckPath.ext h)

/-- Two length-indexed `SkewAirPocketDyckPath` pairs are equal whenever their step lists agree. -/
theorem SkewAirPocketDyckPath.sigma_ext {k : ℕ}
    {x y : (n : ℕ) × SkewAirPocketDyckPath n k} (h : x.2.steps = y.2.steps) : x = y := by
  rcases x with ⟨n₁, Q₁⟩; rcases y with ⟨n₂, Q₂⟩
  have hn : n₁ = n₂ := by rw [← Q₁.length_steps, h, Q₂.length_steps]
  subst hn; exact congrArg (Sigma.mk n₁) (SkewAirPocketDyckPath.ext h)

/-- Explicit bijection between partial ordinary skew Dyck paths ending at height `k` and partial
skew Dyck paths with air pockets ending at height `k`, condensing maximal `.downBlack` runs. -/
def skewDyckCompressEquiv (k : ℕ) :
    ((p : ℕ) × SkewDyckPath p k) ≃ ((n : ℕ) × SkewAirPocketDyckPath n k) where
  toFun := fun ⟨_, P⟩ ↦ ⟨(compressSkewSteps P.steps).length, ⟨compressSkewSteps P.steps, rfl,
    by rw [evalHeight_compressSkewSteps, P.evalHeight_steps],
    isChain_compressSkewSteps P.valid_adj⟩⟩
  invFun := fun ⟨_, Q⟩ ↦ ⟨(expandSkewSteps Q.steps).length, ⟨expandSkewSteps Q.steps, rfl,
    by rw [evalHeight_expandSkewSteps, Q.evalHeight_steps], isChain_expandSkewSteps Q.valid_adj⟩⟩
  left_inv := fun ⟨_, P⟩ ↦ SkewDyckPath.sigma_ext (expandSkewSteps_compressSkewSteps P.steps)
  right_inv := fun ⟨_, Q⟩ ↦
    SkewAirPocketDyckPath.sigma_ext (compressSkewSteps_expandSkewSteps Q.valid_adj)

@[simp, grind =] theorem steps_skewDyckCompressEquiv_apply {k p : ℕ} (P : SkewDyckPath p k) :
    (skewDyckCompressEquiv k ⟨p, P⟩).2.steps = compressSkewSteps P.steps := rfl
@[simp, grind =] theorem steps_skewDyckCompressEquiv_symm_apply {k n : ℕ}
    (Q : SkewAirPocketDyckPath n k) :
    ((skewDyckCompressEquiv k).symm ⟨n, Q⟩).2.steps = expandSkewSteps Q.steps := rfl

/-! ### 4. Three-layer partition, generating series, level recursions, and exact counts -/

/-- Top-layer predicate on `SkewAirPocketDyckPath n k`: empty or ending with `.up`. -/
def SkewAirPocketDyckPath.InSkewTopLayer {n k : ℕ} (p : SkewAirPocketDyckPath n k) : Prop :=
  p.steps = [] ∨ p.steps.getLast? = some .up
theorem SkewAirPocketDyckPath.inSkewTopLayer_def {n k : ℕ} (p : SkewAirPocketDyckPath n k) :
    p.InSkewTopLayer = (p.steps = [] ∨ p.steps.getLast? = some .up) := rfl
@[simp, grind =] theorem SkewAirPocketDyckPath.inSkewTopLayer_iff {n k : ℕ}
    (p : SkewAirPocketDyckPath n k) :
    p.InSkewTopLayer ↔ p.steps = [] ∨ p.steps.getLast? = some .up := Iff.rfl

/-- Middle-layer predicate on `SkewAirPocketDyckPath n k`: ending with `.downBlack m`. -/
def SkewAirPocketDyckPath.InSkewMidLayer {n k : ℕ} (p : SkewAirPocketDyckPath n k) : Prop :=
  ∃ m : ℕ+, p.steps.getLast? = some (.downBlack m)
theorem SkewAirPocketDyckPath.inSkewMidLayer_def {n k : ℕ} (p : SkewAirPocketDyckPath n k) :
    p.InSkewMidLayer = ∃ m : ℕ+, p.steps.getLast? = some (.downBlack m) := rfl
@[simp, grind =] theorem SkewAirPocketDyckPath.inSkewMidLayer_iff {n k : ℕ}
    (p : SkewAirPocketDyckPath n k) :
    p.InSkewMidLayer ↔ ∃ m : ℕ+, p.steps.getLast? = some (.downBlack m) := Iff.rfl

/-- Bottom-layer predicate on `SkewAirPocketDyckPath n k`: ending with `.downRed`. -/
def SkewAirPocketDyckPath.InSkewBotLayer {n k : ℕ} (p : SkewAirPocketDyckPath n k) : Prop :=
  p.steps.getLast? = some .downRed
theorem SkewAirPocketDyckPath.inSkewBotLayer_def {n k : ℕ} (p : SkewAirPocketDyckPath n k) :
    p.InSkewBotLayer = (p.steps.getLast? = some .downRed) := rfl
@[simp, grind =] theorem SkewAirPocketDyckPath.inSkewBotLayer_iff {n k : ℕ}
    (p : SkewAirPocketDyckPath n k) : p.InSkewBotLayer ↔ p.steps.getLast? = some .downRed := Iff.rfl

/-- Decidability of `SkewAirPocketDyckPath.InSkewTopLayer`. -/
instance SkewAirPocketDyckPath.instDecidablePredInSkewTopLayer (n k : ℕ) :
    DecidablePred (@SkewAirPocketDyckPath.InSkewTopLayer n k) :=
  fun p ↦ inferInstanceAs (Decidable (p.steps = [] ∨ p.steps.getLast? = some .up))
/-- Decidability of `SkewAirPocketDyckPath.InSkewMidLayer`. -/
instance SkewAirPocketDyckPath.instDecidablePredInSkewMidLayer (n k : ℕ) :
    DecidablePred (@SkewAirPocketDyckPath.InSkewMidLayer n k) :=
  fun p ↦ decidable_of_iff (p.steps.getLast?.map SkewAirPocketStep.isDownBlack = some true) <| by
    rw [SkewAirPocketDyckPath.inSkewMidLayer_iff]
    cases p.steps.getLast? with | none => simp | some s => cases s <;> simp
/-- Decidability of `SkewAirPocketDyckPath.InSkewBotLayer`. -/
instance SkewAirPocketDyckPath.instDecidablePredInSkewBotLayer (n k : ℕ) :
    DecidablePred (@SkewAirPocketDyckPath.InSkewBotLayer n k) :=
  fun p ↦ inferInstanceAs (Decidable (p.steps.getLast? = some .downRed))

/-- Classify a path into its top, middle, or bottom layer witness from a `getLast?` equation. -/
def SkewAirPocketDyckPath.classifyByLast {n k : ℕ} (p : SkewAirPocketDyckPath n k) :
    (s : Option SkewAirPocketStep) → p.steps.getLast? = s →
      {p : SkewAirPocketDyckPath n k // p.InSkewTopLayer} ⊕
        {p : SkewAirPocketDyckPath n k // p.InSkewMidLayer} ⊕
        {p : SkewAirPocketDyckPath n k // p.InSkewBotLayer}
  | none, h => .inl ⟨p, Or.inl (List.getLast?_eq_none_iff.mp h)⟩
  | some .up, h => .inl ⟨p, Or.inr h⟩
  | some (.downBlack m), h => .inr (.inl ⟨p, ⟨m, h⟩⟩)
  | some .downRed, h => .inr (.inr ⟨p, h⟩)

/-- Three-way partition equivalence decomposing `SkewAirPocketDyckPath n k` by its final step. -/
def skewLayerPartitionEquiv (n k : ℕ) :
    {p : SkewAirPocketDyckPath n k // p.InSkewTopLayer} ⊕
      {p : SkewAirPocketDyckPath n k // p.InSkewMidLayer} ⊕
      {p : SkewAirPocketDyckPath n k // p.InSkewBotLayer} ≃ SkewAirPocketDyckPath n k where
  toFun | .inl ⟨p, _⟩ => p | .inr (.inl ⟨p, _⟩) => p | .inr (.inr ⟨p, _⟩) => p
  invFun p := p.classifyByLast p.steps.getLast? rfl
  left_inv x := by
    rcases x with ⟨p, hnil | hup⟩ | ⟨p, m, hm⟩ | ⟨p, hp⟩
    · suffices ∀ (s : Option SkewAirPocketStep) (hs : p.steps.getLast? = s),
          p.classifyByLast s hs = .inl ⟨p, Or.inl hnil⟩ from this _ rfl
      rintro (_ | (_ | _ | _)) hs <;> first | rfl | simp [hnil] at hs
    · suffices ∀ (s : Option SkewAirPocketStep) (hs : p.steps.getLast? = s),
          p.classifyByLast s hs = .inl ⟨p, Or.inr hup⟩ from this _ rfl
      rintro (_ | (_ | _ | _)) hs <;> first | rfl | simp [hup] at hs
    · suffices ∀ (s : Option SkewAirPocketStep) (hs : p.steps.getLast? = s),
          p.classifyByLast s hs = .inr (.inl ⟨p, ⟨m, hm⟩⟩) from this _ rfl
      rintro (_ | (_ | _ | _)) hs <;> first | rfl | simp [hm] at hs
    · suffices ∀ (s : Option SkewAirPocketStep) (hs : p.steps.getLast? = s),
          p.classifyByLast s hs = .inr (.inr ⟨p, hp⟩) from this _ rfl
      rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hp
      rintro (_ | (_ | _ | _)) hs <;> first | rfl | simp [hp] at hs
  right_inv p := by
    suffices ∀ (s : Option SkewAirPocketStep) (hs : p.steps.getLast? = s),
        (match p.classifyByLast s hs with
        | .inl ⟨q, _⟩ => q | .inr (.inl ⟨q, _⟩) => q | .inr (.inr ⟨q, _⟩) => q) = p from this _ rfl
    rintro (_ | (_ | _ | _)) _ <;> rfl

/-- Number of `n`-step skew Dyck paths with air pockets ending at height `k` in the top layer. -/
def skewTopCount (n k : ℕ) : ℕ := Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewTopLayer}
theorem skewTopCount_def (n k : ℕ) :
    skewTopCount n k = Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewTopLayer} := rfl
/-- Number of `n`-step skew Dyck paths with air pockets ending at height `k` in the mid layer. -/
def skewMidCount (n k : ℕ) : ℕ := Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewMidLayer}
theorem skewMidCount_def (n k : ℕ) :
    skewMidCount n k = Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewMidLayer} := rfl
/-- Number of `n`-step skew Dyck paths with air pockets ending at height `k` in the bot layer. -/
def skewBotCount (n k : ℕ) : ℕ := Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewBotLayer}
theorem skewBotCount_def (n k : ℕ) :
    skewBotCount n k = Fintype.card {p : SkewAirPocketDyckPath n k // p.InSkewBotLayer} := rfl
/-- Total number of `n`-step skew Dyck paths with air pockets ending at height `k`. -/
def skewAirPocketCount (n k : ℕ) : ℕ := Fintype.card (SkewAirPocketDyckPath n k)
theorem skewAirPocketCount_def (n k : ℕ) :
    skewAirPocketCount n k = Fintype.card (SkewAirPocketDyckPath n k) := rfl

/-- Summing the top, middle, and bottom layer counts gives the total path count at `(n, k)`. -/
theorem skewTopCount_add_mid_add_bot (n k : ℕ) :
    skewTopCount n k + skewMidCount n k + skewBotCount n k = skewAirPocketCount n k := by
  rw [skewAirPocketCount, ← Fintype.card_congr (skewLayerPartitionEquiv n k),
    Fintype.card_sum, Fintype.card_sum, skewTopCount, skewMidCount, skewBotCount, Nat.add_assoc]

/-- Generating series $a_k(z) = \sum_{n \ge 0} \mathrm{skewTopCount}(n, k) z^n$ in `R⟦X⟧`. -/
def skewTopSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewTopCount n k : R)
theorem skewTopSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    skewTopSeries R k = PowerSeries.mk fun n ↦ (skewTopCount n k : R) := rfl
@[simp, grind =] theorem coeff_skewTopSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (skewTopSeries R k) = (skewTopCount n k : R) := PowerSeries.coeff_mk n _
/-- Generating series $b_k(z) = \sum_{n \ge 0} \mathrm{skewMidCount}(n, k) z^n$ in `R⟦X⟧`. -/
def skewMidSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewMidCount n k : R)
theorem skewMidSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    skewMidSeries R k = PowerSeries.mk fun n ↦ (skewMidCount n k : R) := rfl
@[simp, grind =] theorem coeff_skewMidSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (skewMidSeries R k) = (skewMidCount n k : R) := PowerSeries.coeff_mk n _
/-- Generating series $c_k(z) = \sum_{n \ge 0} \mathrm{skewBotCount}(n, k) z^n$ in `R⟦X⟧`. -/
def skewBotSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewBotCount n k : R)
theorem skewBotSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    skewBotSeries R k = PowerSeries.mk fun n ↦ (skewBotCount n k : R) := rfl
@[simp, grind =] theorem coeff_skewBotSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (skewBotSeries R k) = (skewBotCount n k : R) := PowerSeries.coeff_mk n _
/-- Total generating series $\sum_{n \ge 0} \mathrm{skewAirPocketCount}(n, k) z^n$ in `R⟦X⟧`. -/
def skewAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewAirPocketCount n k : R)
theorem skewAirPocketSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    skewAirPocketSeries R k = PowerSeries.mk fun n ↦ (skewAirPocketCount n k : R) := rfl
@[simp, grind =] theorem coeff_skewAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (skewAirPocketSeries R k) = (skewAirPocketCount n k : R) :=
  PowerSeries.coeff_mk n _

/-- The sum of the top, middle, and bottom layer generating series equals `skewAirPocketSeries`. -/
theorem skewTopSeries_add_mid_add_bot (R : Type*) [Semiring R] (k : ℕ) :
    skewTopSeries R k + skewMidSeries R k + skewBotSeries R k = skewAirPocketSeries R k := by
  ext n; simp [← Nat.cast_add, skewTopCount_add_mid_add_bot]

/-! #### Last-step decomposition helpers and count recurrences -/

private theorem isChain_append_singleton {α : Type*} {r : α → α → Prop} (l : List α) (s : α) :
    (l ++ [s]).IsChain r ↔ l.IsChain r ∧ ∀ a ∈ l.getLast?, r a s := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases l with _ | ⟨y, l'⟩; · simp
    simp only [List.cons_append] at ih ⊢
    rw [List.isChain_cons_cons, ih, List.isChain_cons_cons, List.getLast?_cons_cons, and_assoc]
private def snocPath {n j k : ℕ} (q : SkewAirPocketDyckPath n j) (s : SkewAirPocketStep)
    (heval : s.nextHeight? j = some k)
    (hadj : ∀ a ∈ q.steps.getLast?, SkewAirPocketStep.ValidAdj a s) :
    SkewAirPocketDyckPath (n + 1) k :=
  ⟨q.steps ++ [s], by simp [q.length_steps], by simp [q.evalHeight_steps, heval],
    (isChain_append_singleton q.steps s).mpr ⟨q.valid_adj, hadj⟩⟩
private theorem snocPath_steps_eq {n j₁ j₂ k : ℕ} {q₁ : SkewAirPocketDyckPath n j₁}
    {q₂ : SkewAirPocketDyckPath n j₂} {s₁ s₂ : SkewAirPocketStep}
    {he₁ : s₁.nextHeight? j₁ = some k} {he₂ : s₂.nextHeight? j₂ = some k} {ha₁ ha₂}
    (h : snocPath q₁ s₁ he₁ ha₁ = snocPath q₂ s₂ he₂ ha₂) : q₁.steps = q₂.steps := by
  simpa [snocPath] using congrArg (fun p ↦ p.steps.dropLast) h

private theorem exists_init_of_getLast? {n k : ℕ} (p : SkewAirPocketDyckPath (n + 1) k)
    {s : SkewAirPocketStep} (hs : p.steps.getLast? = some s) :
    ∃ (j : ℕ) (q : SkewAirPocketDyckPath n j), q.steps ++ [s] = p.steps ∧
      s.nextHeight? j = some k ∧ ∀ a ∈ q.steps.getLast?, SkewAirPocketStep.ValidAdj a s := by
  have hne : p.steps ≠ [] := by intro h; have := p.length_steps; simp [h] at this
  have hcat : p.steps.dropLast ++ [s] = p.steps :=
    (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hs)) ▸
      List.dropLast_append_getLast hne
  have heval := p.evalHeight_steps; rw [← hcat, SkewAirPocketStep.evalHeight_append] at heval
  cases hh : SkewAirPocketStep.evalHeight 0 p.steps.dropLast with
  | none => simp [hh] at heval
  | some j =>
    simp only [hh, Option.bind_some, SkewAirPocketStep.evalHeight_cons,
      SkewAirPocketStep.evalHeight_nil, Option.bind_eq_some_iff, Option.some.injEq,
      exists_eq_right] at heval
    have hlen : p.steps.dropLast.length = n := by
      have := p.length_steps; rw [← hcat, List.length_append, List.length_singleton] at this; omega
    have hchain := p.valid_adj; rw [← hcat, isChain_append_singleton] at hchain
    exact ⟨j, ⟨p.steps.dropLast, hlen, hh, hchain.1⟩, hcat, heval, hchain.2⟩

private theorem not_top_and_mid {n k : ℕ} (q : SkewAirPocketDyckPath n k) :
    ¬ (q.InSkewTopLayer ∧ q.InSkewMidLayer) := by rintro ⟨hnil | hup, m, hm⟩ <;> simp_all
private theorem not_top_and_bot {n k : ℕ} (q : SkewAirPocketDyckPath n k) :
    ¬ (q.InSkewTopLayer ∧ q.InSkewBotLayer) := by
  rintro ⟨hnil | hup, hbot⟩ <;> (rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hbot; simp_all)
private theorem not_mid_and_bot {n k : ℕ} (q : SkewAirPocketDyckPath n k) :
    ¬ (q.InSkewMidLayer ∧ q.InSkewBotLayer) := by
  rintro ⟨⟨m, hm⟩, hbot⟩; rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hbot; simp_all

private theorem validAdj_of_inTop {n k : ℕ} {q : SkewAirPocketDyckPath n k}
    (hq : q.InSkewTopLayer) {s : SkewAirPocketStep} (hs : SkewAirPocketStep.ValidAdj .up s) :
    ∀ a ∈ q.steps.getLast?, SkewAirPocketStep.ValidAdj a s := by
  intro a ha; rcases hq with hnil | hup
  · simp [hnil] at ha
  · rw [Option.mem_def, hup, Option.some.injEq] at ha; exact ha ▸ hs
private theorem validAdj_of_inMid {n k : ℕ} {q : SkewAirPocketDyckPath n k}
    (hq : q.InSkewMidLayer) {s : SkewAirPocketStep}
    (hs : ∀ m : ℕ+, SkewAirPocketStep.ValidAdj (.downBlack m) s) :
    ∀ a ∈ q.steps.getLast?, SkewAirPocketStep.ValidAdj a s := by
  intro a ha; rcases hq with ⟨m, hm⟩
  rw [Option.mem_def, hm, Option.some.injEq] at ha; exact ha ▸ hs m
private theorem validAdj_of_inBot {n k : ℕ} {q : SkewAirPocketDyckPath n k}
    (hq : q.InSkewBotLayer) {s : SkewAirPocketStep} (hs : SkewAirPocketStep.ValidAdj .downRed s) :
    ∀ a ∈ q.steps.getLast?, SkewAirPocketStep.ValidAdj a s := by
  intro a ha; rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hq
  rw [Option.mem_def, hq, Option.some.injEq] at ha; exact ha ▸ hs
private theorem sum_path_eq {n k : ℕ} {P Q : SkewAirPocketDyckPath n k → Prop}
    (hdisj : ∀ q, ¬ (P q ∧ Q q))
    (x y : {q : SkewAirPocketDyckPath n k // P q} ⊕ {q : SkewAirPocketDyckPath n k // Q q})
    (hs : (x.elim Subtype.val Subtype.val).steps = (y.elim Subtype.val Subtype.val).steps) :
    x = y := by
  rcases x with ⟨q₁, hq₁⟩ | ⟨q₁, hq₁⟩ <;> rcases y with ⟨q₂, hq₂⟩ | ⟨q₂, hq₂⟩ <;> dsimp at hs
  · exact congrArg Sum.inl (Subtype.ext (SkewAirPocketDyckPath.ext hs))
  · exact False.elim (hdisj q₁ ⟨hq₁, SkewAirPocketDyckPath.ext hs ▸ hq₂⟩)
  · exact False.elim (hdisj q₂ ⟨hq₂, SkewAirPocketDyckPath.ext hs.symm ▸ hq₁⟩)
  · exact congrArg Sum.inr (Subtype.ext (SkewAirPocketDyckPath.ext hs))

private theorem skewTopCount_zero_zero : skewTopCount 0 0 = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨[], rfl, rfl, by simp⟩, Or.inl rfl⟩, fun ⟨p, _⟩ ↦ ?_⟩
  exact Subtype.ext (SkewAirPocketDyckPath.ext (List.eq_nil_of_length_eq_zero p.length_steps))
private theorem skewTopCount_succ_zero (n : ℕ) : skewTopCount (n + 1) 0 = 0 := by
  rw [skewTopCount, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  rcases hp with hnil | hup
  · have := p.length_steps; simp [hnil] at this
  · obtain ⟨_, _, _, heval, _⟩ := exists_init_of_getLast? p hup; simp at heval
private theorem skewTopCount_zero_succ (k : ℕ) : skewTopCount 0 (k + 1) = 0 := by
  rw [skewTopCount, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨p, _⟩ ↦ ?_⟩
  have := p.evalHeight_steps; simp [List.eq_nil_of_length_eq_zero p.length_steps] at this
private theorem skewTopCount_succ_succ (n k : ℕ) :
    skewTopCount (n + 1) (k + 1) = skewTopCount n k + skewMidCount n k := by
  let f : {q : SkewAirPocketDyckPath n k // q.InSkewTopLayer} ⊕
      {q : SkewAirPocketDyckPath n k // q.InSkewMidLayer} →
      {p : SkewAirPocketDyckPath (n + 1) (k + 1) // p.InSkewTopLayer}
    | .inl ⟨q, hq⟩ => ⟨snocPath q .up (SkewAirPocketStep.nextHeight?_up k)
        (validAdj_of_inTop hq (by simp)), Or.inr List.getLast?_concat⟩
    | .inr ⟨q, hq⟩ => ⟨snocPath q .up (SkewAirPocketStep.nextHeight?_up k)
        (validAdj_of_inMid hq fun _ ↦ by simp), Or.inr List.getLast?_concat⟩
  have hf : Function.Bijective f := ⟨by
    rintro x y h; refine sum_path_eq not_top_and_mid x y ?_
    rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact snocPath_steps_eq (Subtype.mk.inj h), by
    rintro ⟨p, hnil | hup⟩
    · exfalso; have := p.length_steps; simp [hnil] at this
    · obtain ⟨j, q, hcat, heval, hadj⟩ := exists_init_of_getLast? p hup
      simp only [SkewAirPocketStep.nextHeight?_up, Option.some.injEq,
        Nat.add_right_cancel_iff] at heval; subst heval
      rcases hlast : q.steps.getLast? with _ | (_ | m' | _)
      · exact ⟨.inl ⟨q, Or.inl (List.getLast?_eq_none_iff.mp hlast)⟩,
          Subtype.ext (SkewAirPocketDyckPath.ext hcat)⟩
      · exact ⟨.inl ⟨q, Or.inr hlast⟩, Subtype.ext (SkewAirPocketDyckPath.ext hcat)⟩
      · exact ⟨.inr ⟨q, ⟨m', hlast⟩⟩, Subtype.ext (SkewAirPocketDyckPath.ext hcat)⟩
      · exact False.elim (by have := hadj .downRed hlast; simp at this)⟩
  rw [skewTopCount, ← Fintype.card_of_bijective hf, Fintype.card_sum, skewTopCount, skewMidCount]

/-- At level `0`, the top-layer generating series is `skewTopSeries R 0 = 1`. -/
theorem skewTopSeries_zero (R : Type*) [Semiring R] : skewTopSeries R 0 = 1 := by
  ext (_ | n) <;> simp [skewTopCount_zero_zero, skewTopCount_succ_zero]

/-- Top-layer level recursion $a_{k+1}(z) = z a_k(z) + z b_k(z)$ in `R⟦X⟧`. -/
theorem skewTopSeries_succ (R : Type*) [Semiring R] (k : ℕ) : skewTopSeries R (k + 1) =
    PowerSeries.X * skewTopSeries R k + PowerSeries.X * skewMidSeries R k := by
  ext (_ | n) <;> simp [skewTopCount_zero_succ, skewTopCount_succ_succ]

private theorem skewMidCount_zero (k : ℕ) : skewMidCount 0 k = 0 := by
  rw [skewMidCount, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨p, _, hm⟩ ↦ ?_⟩
  simp [List.eq_nil_of_length_eq_zero p.length_steps] at hm

/-- The constant term of `skewMidSeries R k` vanishes. -/
theorem coeff_zero_skewMidSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff 0 (skewMidSeries R k) = 0 := by simp [skewMidCount_zero]

private theorem skewMidCount_succ (n k : ℕ) :
    skewMidCount (n + 1) k = ∑ j ∈ Finset.Icc (k + 1) n, (skewTopCount n j + skewBotCount n j) := by
  let f : (j : ↥(Finset.Icc (k + 1) n)) ×
      ({q : SkewAirPocketDyckPath n j.1 // q.InSkewTopLayer} ⊕
        {q : SkewAirPocketDyckPath n j.1 // q.InSkewBotLayer}) →
      {p : SkewAirPocketDyckPath (n + 1) k // p.InSkewMidLayer} := fun ⟨⟨j, hj⟩, s⟩ ↦
    let m : ℕ+ := ⟨j - k, by have := (Finset.mem_Icc.mp hj).1; omega⟩
    have heval : (SkewAirPocketStep.downBlack m).nextHeight? j = some k := by
      have hj' := Finset.mem_Icc.mp hj; have hmj : (m : ℕ) ≤ j := by change j - k ≤ j; omega
      simp only [SkewAirPocketStep.nextHeight?_downBlack, hmj, ↓reduceIte, Option.some.injEq]
      change j - (j - k) = k; omega
    match s with
    | .inl ⟨q, hq⟩ => ⟨snocPath q (.downBlack m) heval (validAdj_of_inTop hq (by simp)),
        ⟨m, List.getLast?_concat⟩⟩
    | .inr ⟨q, hq⟩ => ⟨snocPath q (.downBlack m) heval (validAdj_of_inBot hq (by simp)),
        ⟨m, List.getLast?_concat⟩⟩
  have hf : Function.Bijective f := ⟨by
    rintro ⟨⟨j₁, hj₁⟩, s₁⟩ ⟨⟨j₂, hj₂⟩, s₂⟩ h
    have hs : (s₁.elim Subtype.val Subtype.val).steps =
        (s₂.elim Subtype.val Subtype.val).steps := by
      rcases s₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases s₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact snocPath_steps_eq (Subtype.mk.inj h)
    have hj : j₁ = j₂ := Option.some.inj <|
      (s₁.elim Subtype.val Subtype.val).evalHeight_steps.symm.trans
        (hs ▸ (s₂.elim Subtype.val Subtype.val).evalHeight_steps)
    subst hj; exact Sigma.ext rfl (heq_of_eq (sum_path_eq not_top_and_bot s₁ s₂ hs)), by
    rintro ⟨p, m, hm⟩
    obtain ⟨j, q, hcat, heval, hadj⟩ := exists_init_of_getLast? p hm
    simp only [SkewAirPocketStep.nextHeight?_downBlack] at heval; split_ifs at heval
    simp only [Option.some.injEq] at heval; have hm1 : 1 ≤ (m : ℕ) := m.2
    have hj_mem : j ∈ Finset.Icc (k + 1) n :=
      Finset.mem_Icc.mpr ⟨by omega, le_length_of_skewAirPocketDyckPath q⟩
    have hm_eq : (⟨j - k, by omega⟩ : ℕ+) = m := PNat.eq (by change j - k = (m : ℕ); omega)
    rcases hlast : q.steps.getLast? with _ | (_ | m' | _)
    · exact ⟨⟨⟨j, hj_mem⟩, .inl ⟨q, Or.inl (List.getLast?_eq_none_iff.mp hlast)⟩⟩,
        Subtype.ext (SkewAirPocketDyckPath.ext (by simp [f, snocPath, hm_eq, hcat]))⟩
    · exact ⟨⟨⟨j, hj_mem⟩, .inl ⟨q, Or.inr hlast⟩⟩,
        Subtype.ext (SkewAirPocketDyckPath.ext (by simp [f, snocPath, hm_eq, hcat]))⟩
    · exact False.elim (by have := hadj (.downBlack m') hlast; simp at this)
    · exact ⟨⟨⟨j, hj_mem⟩, .inr ⟨q, hlast⟩⟩,
        Subtype.ext (SkewAirPocketDyckPath.ext (by simp [f, snocPath, hm_eq, hcat]))⟩⟩
  rw [skewMidCount, ← Fintype.card_of_bijective hf, Fintype.card_sigma]
  simp only [Fintype.card_sum, skewTopCount, skewBotCount]
  exact Finset.sum_coe_sort (Finset.Icc (k + 1) n) (fun j ↦ skewTopCount n j + skewBotCount n j)

/-- Middle-layer coefficient recursion corresponding to
$b_k(z) = z \sum_{j > k} a_j(z) + z \sum_{j > k} c_j(z)$ truncated at `n`. -/
theorem coeff_succ_skewMidSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff (n + 1) (skewMidSeries R k) = ∑ j ∈ Finset.Icc (k + 1) n,
      (PowerSeries.coeff n (skewTopSeries R j) + PowerSeries.coeff n (skewBotSeries R j)) := by
  simp [skewMidCount_succ, Nat.cast_sum, Nat.cast_add]

private theorem skewBotCount_zero (k : ℕ) : skewBotCount 0 k = 0 := by
  rw [skewBotCount, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hp
  simp [List.eq_nil_of_length_eq_zero p.length_steps] at hp

private theorem skewBotCount_succ (n k : ℕ) :
    skewBotCount (n + 1) k = skewMidCount n (k + 1) + skewBotCount n (k + 1) := by
  let f : {q : SkewAirPocketDyckPath n (k + 1) // q.InSkewMidLayer} ⊕
      {q : SkewAirPocketDyckPath n (k + 1) // q.InSkewBotLayer} →
      {p : SkewAirPocketDyckPath (n + 1) k // p.InSkewBotLayer}
    | .inl ⟨q, hq⟩ => ⟨snocPath q .downRed (by simp) (validAdj_of_inMid hq fun _ ↦ by simp),
        List.getLast?_concat⟩
    | .inr ⟨q, hq⟩ => ⟨snocPath q .downRed (by simp) (validAdj_of_inBot hq (by simp)),
        List.getLast?_concat⟩
  have hf : Function.Bijective f := ⟨by
    rintro x y h; refine sum_path_eq not_mid_and_bot x y ?_
    rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact snocPath_steps_eq (Subtype.mk.inj h), by
    rintro ⟨p, hp⟩
    rw [SkewAirPocketDyckPath.inSkewBotLayer_iff] at hp
    obtain ⟨j, q, hcat, heval, hadj⟩ := exists_init_of_getLast? p hp
    simp only [SkewAirPocketStep.nextHeight?_downRed] at heval; split_ifs at heval
    simp only [Option.some.injEq] at heval; have hjk : j = k + 1 := by omega
    subst hjk; rcases hlast : q.steps.getLast? with _ | (_ | m' | _)
    · exfalso; have := q.evalHeight_steps; simp [List.getLast?_eq_none_iff.mp hlast] at this
    · exact False.elim (by have := hadj .up hlast; simp at this)
    · exact ⟨.inl ⟨q, ⟨m', hlast⟩⟩, Subtype.ext (SkewAirPocketDyckPath.ext hcat)⟩
    · exact ⟨.inr ⟨q, hlast⟩, Subtype.ext (SkewAirPocketDyckPath.ext hcat)⟩⟩
  rw [skewBotCount, ← Fintype.card_of_bijective hf, Fintype.card_sum, skewMidCount, skewBotCount]

/-- Bottom-layer level recursion $c_k(z) = z b_{k+1}(z) + z c_{k+1}(z)$ in `R⟦X⟧`. -/
theorem skewBotSeries_eq (R : Type*) [Semiring R] (k : ℕ) : skewBotSeries R k =
    PowerSeries.X * skewMidSeries R (k + 1) + PowerSeries.X * skewBotSeries R (k + 1) := by
  ext (_ | n) <;> simp [skewBotCount_zero, skewBotCount_succ]

/-! #### Concrete exact counts via the layer recurrences -/

private def skewLayerCounts : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, 0 => (1, 0, 0) | 0, _ + 1 => (0, 0, 0)
  | n + 1, k =>
      (match k with | 0 => 0 | k' + 1 => (skewLayerCounts n k').1 + (skewLayerCounts n k').2.1,
       ∑ j ∈ Finset.Icc (k + 1) n, ((skewLayerCounts n j).1 + (skewLayerCounts n j).2.2),
       (skewLayerCounts n (k + 1)).2.1 + (skewLayerCounts n (k + 1)).2.2)

private theorem skewLayerCounts_eq (n k : ℕ) :
    skewLayerCounts n k = (skewTopCount n k, skewMidCount n k, skewBotCount n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [skewLayerCounts, skewTopCount_zero_zero, skewTopCount_zero_succ,
      skewMidCount_zero, skewBotCount_zero]
  | succ n ih =>
    ext
    · cases k <;> simp [skewLayerCounts, skewTopCount_succ_zero, skewTopCount_succ_succ, ih]
    · simp only [skewLayerCounts, skewMidCount_succ]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [ih]
    · simp [skewLayerCounts, skewBotCount_succ, ih]

private theorem skewCountEq {n k m : ℕ}
    (h : (skewLayerCounts n k).1 + (skewLayerCounts n k).2.1 + (skewLayerCounts n k).2.2 = m) :
    skewAirPocketCount n k = m := by rw [← h, skewLayerCounts_eq, skewTopCount_add_mid_add_bot]

/-- Exact count `skewAirPocketCount 0 0 = 1`. -/
theorem skewAirPocketCount_zero_zero : skewAirPocketCount 0 0 = 1 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 1 0 = 0`. -/
theorem skewAirPocketCount_one_zero : skewAirPocketCount 1 0 = 0 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 2 0 = 1`. -/
theorem skewAirPocketCount_two_zero : skewAirPocketCount 2 0 = 1 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 3 0 = 1`. -/
theorem skewAirPocketCount_three_zero : skewAirPocketCount 3 0 = 1 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 4 0 = 3`. -/
theorem skewAirPocketCount_four_zero : skewAirPocketCount 4 0 = 3 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 5 0 = 5`. -/
theorem skewAirPocketCount_five_zero : skewAirPocketCount 5 0 = 5 := skewCountEq (by decide)
/-- Exact count `skewAirPocketCount 6 0 = 13`. -/
theorem skewAirPocketCount_six_zero : skewAirPocketCount 6 0 = 13 := skewCountEq (by decide)

/-- Exact cardinality `Fintype.card (SkewAirPocketDyckPath 5 0) = 5`. -/
theorem card_skewAirPocketDyckPath_five_zero :
    Fintype.card (SkewAirPocketDyckPath 5 0) = 5 := skewAirPocketCount_five_zero

/-- The coefficient of $z^5$ in `skewAirPocketSeries R 0` over any semiring `R` is `5`. -/
theorem coeff_five_skewAirPocketSeries_zero (R : Type*) [Semiring R] :
    PowerSeries.coeff 5 (skewAirPocketSeries R 0) = 5 := by
  rw [coeff_skewAirPocketSeries, skewAirPocketCount_five_zero]; exact Nat.cast_ofNat

end Papers.arxiv_2202_10205
