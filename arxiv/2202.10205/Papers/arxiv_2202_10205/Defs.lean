module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v2),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Partial Dyck Paths with Air Pockets: Combinatorial Models and Generating Series Recursions

Combinatorial models, maximal down-run compression, state-layer decompositions, and formal power
series recursions for left-to-right and right-to-left partial Dyck paths with air pockets following
Helmut Prodinger, *Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`).

## Main declarations

- `AirPocketStep`, `AirPocketDyckPath`: left-to-right steps `(1, 1)` and `(1, -m)` (`m : ℕ+`),
  height transitions, and partial paths of `n` steps from `0` to `k`.
- `dyckPathCompressEquiv`: explicit bijection condensing maximal contiguous runs of down-steps in
  an ordinary partial `Combinatorics.DyckPath` into giant down-steps.
- `AirPocketDyckPath.InUpperLayer`, `AirPocketDyckPath.InLowerLayer`, `upperAirPocketSeries`,
  `lowerAirPocketSeries`, `partialAirPocketSeries`, `totalAirPocketSeries`: state layers, series in
  `R⟦X⟧`, recursions, and `X ^ 2 * totalAirPocketSeries R = lowerAirPocketSeries R 0`.
- `RtlAirPocketStep`, `RtlAirPocketDyckPath`, `rtlReverseEquivZero`: right-to-left partial
  air-pocket paths, height bounds, reversal bijection at `k = 0`, and divergence at `k > 0`.
- `RtlAirPocketDyckPath.InTopLayer`, `rtlTopSeries`, `rtlBottomSeries`,
  `rtlPartialAirPocketSeries`: right-to-left series, step recursions, and reachability in `1` or
  `2` steps.

## Source correspondence

- `main.tex`, Section 1 (Figure 1): `AirPocketStep`,
  `AirPocketDyckPath`, `dyckPathCompressEquiv`, `AirPocketDyckPath.InUpperLayer`,
  `AirPocketDyckPath.InLowerLayer`.
- `main.tex`, Section 2: `upperAirPocketSeries_zero`,
  `upperAirPocketSeries_succ`, `upperAirPocketSeries_of_pos`, `coeff_zero_lowerAirPocketSeries`,
  `coeff_succ_lowerAirPocketSeries`, `totalAirPocketEquivLowerZero`,
  `X_sq_mul_totalAirPocketSeries`.
- `main.tex`, Section 3 (Figure 2): `RtlAirPocketStep`,
  `RtlAirPocketDyckPath`, `rtlReverseEquivZero`, `rtlPartialAirPocketSeries_zero`,
  `rtlPartialAirPocketSeries_of_pos`, `rtlTopSeries_eq`, `rtlBottomSeries_eq`,
  `coeff_one_rtlBottomSeries_of_pos`, `coeff_two_rtlBottomSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_10205

open Combinatorics
open scoped PowerSeries

/-! ### Left-to-right partial Dyck paths with air pockets -/

/-- Elementary step of a left-to-right Dyck path with air pockets: up `(1, 1)` or down `(1, -m)`. -/
inductive AirPocketStep : Type
  | up : AirPocketStep
  | down (m : ℕ+) : AirPocketStep
  deriving DecidableEq, Repr

namespace AirPocketStep

/-- Boolean indicator testing whether an `AirPocketStep` is a condensed down-step. -/
def isDown : AirPocketStep → Bool | .up => false | .down _ => true
theorem isDown_def (s : AirPocketStep) :
    s.isDown = match s with | .up => false | .down _ => true := rfl
@[simp, grind =] theorem isDown_up : isDown .up = false := rfl
@[simp, grind =] theorem isDown_down (m : ℕ+) : isDown (.down m) = true := rfl
@[simp, grind =] theorem isDown_eq_true_iff {s : AirPocketStep} :
    s.isDown = true ↔ ∃ m : ℕ+, s = .down m := by cases s <;> simp
@[simp, grind =] theorem isDown_eq_false_iff {s : AirPocketStep} :
    s.isDown = false ↔ s = .up := by cases s <;> simp

/-- Height transition from `y` along an `AirPocketStep`, returning `none` if dropping below `0`. -/
def nextHeight? (y : ℕ) : AirPocketStep → Option ℕ
  | .up => some (y + 1)
  | .down m => if (m : ℕ) ≤ y then some (y - m) else none
theorem nextHeight?_def (y : ℕ) (s : AirPocketStep) : s.nextHeight? y =
    match s with | .up => some (y + 1) | .down m => if (m : ℕ) ≤ y then some (y - m) else none :=
  rfl
@[simp, grind =] theorem nextHeight?_up (y : ℕ) : nextHeight? y .up = some (y + 1) := rfl
@[simp, grind =] theorem nextHeight?_down (y : ℕ) (m : ℕ+) :
    nextHeight? y (.down m) = if (m : ℕ) ≤ y then some (y - m) else none := rfl

theorem le_succ_of_nextHeight?_eq_some {y y' : ℕ} {s : AirPocketStep}
    (h : s.nextHeight? y = some y') : y' ≤ y + 1 := by
  cases s with
  | up => simp only [nextHeight?_up, Option.some.injEq] at h; omega
  | down m =>
    simp only [nextHeight?_down] at h; split_ifs at h; simp only [Option.some.injEq] at h; omega

/-- Iterated height evaluation along a list of `AirPocketStep`s starting from height `y`. -/
def evalHeight (y : ℕ) : List AirPocketStep → Option ℕ
  | [] => some y
  | s :: l => (s.nextHeight? y).bind (fun y' ↦ evalHeight y' l)
theorem evalHeight_def (y : ℕ) (l : List AirPocketStep) : evalHeight y l =
    match l with | [] => some y | s :: l' => (s.nextHeight? y).bind (evalHeight · l') := by
  cases l <;> rfl
@[simp, grind =] theorem evalHeight_nil (y : ℕ) : evalHeight y [] = some y := rfl
@[simp, grind =] theorem evalHeight_cons (y : ℕ) (s : AirPocketStep) (l : List AirPocketStep) :
    evalHeight y (s :: l) = (s.nextHeight? y).bind (fun y' ↦ evalHeight y' l) := rfl
/-- Evaluation of `AirPocketStep.evalHeight` on a single-step list. -/
@[grind =] theorem evalHeight_singleton (y : ℕ) (s : AirPocketStep) :
    evalHeight y [s] = s.nextHeight? y := by simp

/-- Concatenation law for `AirPocketStep.evalHeight` along list append. -/
@[simp, grind =] theorem evalHeight_append (y : ℕ) (l₁ l₂ : List AirPocketStep) :
    evalHeight y (l₁ ++ l₂) = (evalHeight y l₁).bind (fun y' ↦ evalHeight y' l₂) := by
  induction l₁ generalizing y with
  | nil => simp
  | cons s l₁ ih =>
    simp only [List.cons_append, evalHeight_cons]; cases s.nextHeight? y <;> simp [ih]

/-- Starting at height `y`, the ending height after `l.length` steps is at most `y + l.length`. -/
theorem le_add_length_of_evalHeight_eq_some {y z : ℕ} {l : List AirPocketStep}
    (h : evalHeight y l = some z) : z ≤ y + l.length := by
  induction l generalizing y with
  | nil => simp only [evalHeight_nil, Option.some.injEq, List.length_nil] at h ⊢; omega
  | cons s l ih =>
    simp only [evalHeight_cons, Option.bind_eq_some_iff] at h; rcases h with ⟨y', hy', hl⟩
    have := le_succ_of_nextHeight?_eq_some hy'; have := ih hl; simp only [List.length_cons]; omega

/-- Every `.down m` step in a valid path from `y` satisfies `(m : ℕ) ≤ y + l.length`. -/
theorem down_le_add_length_of_evalHeight_eq_some {y z : ℕ} {l : List AirPocketStep}
    (h : evalHeight y l = some z) {m : ℕ+} (hm : AirPocketStep.down m ∈ l) :
    (m : ℕ) ≤ y + l.length := by
  induction l generalizing y with
  | nil => cases hm
  | cons s l ih =>
    simp only [evalHeight_cons, Option.bind_eq_some_iff] at h; rcases h with ⟨y', hy', hl⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [nextHeight?_down] at hy'; split_ifs at hy'; simp only [List.length_cons]; omega
    · have := le_succ_of_nextHeight?_eq_some hy'; have := ih hl hm'
      simp only [List.length_cons]; omega

private lemma evalHeight_snoc_inv {y z : ℕ} {init : List AirPocketStep} {s : AirPocketStep}
    (h : evalHeight y (init ++ [s]) = some z) :
    evalHeight y init = some ((evalHeight y init).getD 0) ∧
      s.nextHeight? ((evalHeight y init).getD 0) = some z := by
  rw [evalHeight_append, Option.bind_eq_some_iff] at h; rcases h with ⟨y', hy', hs⟩
  simp only [hy', Option.getD_some, evalHeight_singleton] at hs ⊢; exact ⟨trivial, hs⟩

/-- Expansion of `AirPocketStep`s into elementary `MotzkinStep`s. -/
def expandMotzkin : List AirPocketStep → List MotzkinStep
  | [] => [] | .up :: l => .up :: expandMotzkin l
  | .down m :: l => List.replicate (m : ℕ) .down ++ expandMotzkin l
@[simp, grind =] theorem expandMotzkin_nil : expandMotzkin [] = [] := rfl
@[simp, grind =] theorem expandMotzkin_up (l : List AirPocketStep) :
    expandMotzkin (.up :: l) = .up :: expandMotzkin l := rfl
@[simp, grind =] theorem expandMotzkin_down (m : ℕ+) (l : List AirPocketStep) :
    expandMotzkin (.down m :: l) = List.replicate (m : ℕ) .down ++ expandMotzkin l := rfl

/-- Maximal down-run compression of `MotzkinStep`s into `AirPocketStep`s. -/
def compressMotzkin : List MotzkinStep → List AirPocketStep
  | [] => [] | .up :: ms => .up :: compressMotzkin ms | .level :: ms => compressMotzkin ms
  | .down :: ms =>
    match compressMotzkin ms with
    | .down m :: rest => .down (m + 1) :: rest | rest => .down 1 :: rest
@[simp, grind =] theorem compressMotzkin_nil : compressMotzkin [] = [] := rfl
@[simp, grind =] theorem compressMotzkin_up (ms : List MotzkinStep) :
    compressMotzkin (.up :: ms) = .up :: compressMotzkin ms := rfl

end AirPocketStep

/-- A left-to-right **partial Dyck path with air pockets** of `n` steps from height `0` to `k`. -/
@[ext]
structure AirPocketDyckPath (n k : ℕ) : Type where
  /-- Sequence of `n` left-to-right air-pocket steps. -/
  steps : List AirPocketStep
  /-- The path consists of `n` steps. -/
  length_steps : steps.length = n
  /-- Starting at height `0`, the path stays non-negative and ends at height `k`. -/
  evalHeight_steps : AirPocketStep.evalHeight 0 steps = some k
  /-- No two condensed down-steps occur consecutively. -/
  no_adj_down : steps.IsChain fun s₁ s₂ ↦ ¬ (s₁.isDown = true ∧ s₂.isDown = true)

private lemma sigma_airPocket_ext {n : ℕ} {x y : (k : ℕ) × AirPocketDyckPath n k}
    (hk : x.1 = y.1) (hs : x.2.steps = y.2.steps) : x = y := by
  rcases x with ⟨k₁, p₁⟩; rcases y with ⟨k₂, p₂⟩; dsimp only at hk hs; subst hk
  exact congrArg _ (AirPocketDyckPath.ext hs)
private lemma sigma_len_ext {k : ℕ} {x y : (n : ℕ) × AirPocketDyckPath n k}
    (hs : x.2.steps = y.2.steps) : x = y := by
  rcases x with ⟨n₁, p₁⟩; rcases y with ⟨n₂, p₂⟩; dsimp only at hs
  have hn := p₁.length_steps.symm.trans ((congrArg List.length hs).trans p₂.length_steps)
  subst hn; exact congrArg _ (AirPocketDyckPath.ext hs)

/-- Decidable equality on `AirPocketDyckPath n k` induced by step-list equality. -/
instance instDecidableEqAirPocketDyckPath {n k : ℕ} : DecidableEq (AirPocketDyckPath n k) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.steps = p₂.steps) AirPocketDyckPath.ext_iff.symm

/-- The ending height `k` of a left-to-right `AirPocketDyckPath n k` satisfies `k ≤ n`. -/
theorem le_length_of_airPocketDyckPath {n k : ℕ} (p : AirPocketDyckPath n k) : k ≤ n := by
  have h := AirPocketStep.le_add_length_of_evalHeight_eq_some p.evalHeight_steps
  rwa [zero_add, p.length_steps] at h

/-- No left-to-right `AirPocketDyckPath n k` exists when `n < k`. -/
theorem isEmpty_airPocketDyckPath_of_gt {n k : ℕ} (h : n < k) : IsEmpty (AirPocketDyckPath n k) :=
  ⟨fun p ↦ Nat.not_le_of_gt h (le_length_of_airPocketDyckPath p)⟩

private def encodeBoundedStep (N : ℕ) : AirPocketStep → Option (Fin N)
  | .up => none | .down m => if h : (m : ℕ) - 1 < N then some ⟨(m : ℕ) - 1, h⟩ else none
private lemma decode_encodeBoundedStep {N : ℕ} {s : AirPocketStep}
    (hs : ∀ m : ℕ+, s = .down m → (m : ℕ) ≤ N) :
    (match encodeBoundedStep N s with
      | none => AirPocketStep.up
      | some j => AirPocketStep.down ⟨j.val + 1, j.val.succ_pos⟩) = s := by
  cases s with
  | up => rfl
  | down m =>
    have hlt : (m : ℕ) - 1 < N := by have := hs m rfl; have := m.pos; omega
    simp only [encodeBoundedStep, hlt, ↓reduceDIte]
    refine congrArg AirPocketStep.down (Subtype.ext ?_); change (m : ℕ) - 1 + 1 = m
    have := m.pos; omega

/-- Finite enumeration of `AirPocketDyckPath n k` via step sizes bounded by `n`. -/
instance instFintypeAirPocketDyckPath {n k : ℕ} : Fintype (AirPocketDyckPath n k) where
  elems :=
    let imgs := Finset.univ.image fun v : Fin n → Option (Fin n) ↦ List.ofFn fun i ↦
      match v i with | none => AirPocketStep.up | some j => .down ⟨j.val + 1, j.val.succ_pos⟩
    (imgs.subtype fun l ↦ l.length = n ∧ AirPocketStep.evalHeight 0 l = some k ∧
      l.IsChain fun s₁ s₂ ↦ ¬ (s₁.isDown = true ∧ s₂.isDown = true)).map
      ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg AirPocketDyckPath.steps h)⟩
  complete p := by
    simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨p.steps, p.length_steps, p.evalHeight_steps, p.no_adj_down⟩, ⟨fun i ↦
      encodeBoundedStep n (p.steps[i.val]'(by rw [p.length_steps]; exact i.isLt)), ?_⟩, rfl⟩
    refine List.ext_getElem (by simp [p.length_steps]) fun i _ hi₂ ↦ ?_
    rw [List.getElem_ofFn]; dsimp only
    exact decode_encodeBoundedStep fun m hm ↦ by
      simpa [p.length_steps] using AirPocketStep.down_le_add_length_of_evalHeight_eq_some
        p.evalHeight_steps (hm ▸ List.getElem_mem hi₂)

/-- There is a unique `AirPocketDyckPath` of `0` steps ending at height `0` (the empty path). -/
instance instUniqueAirPocketDyckPathZero : Unique (AirPocketDyckPath 0 0) where
  default := ⟨[], rfl, rfl, .nil⟩
  uniq p := AirPocketDyckPath.ext (List.eq_nil_of_length_eq_zero p.length_steps)

/-- No left-to-right `AirPocketDyckPath` of `1` step returns to height `0`. -/
instance instIsEmptyAirPocketDyckPathOneZero : IsEmpty (AirPocketDyckPath 1 0) := ⟨fun p ↦ by
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp p.length_steps
  have hev := p.evalHeight_steps; rw [hs, AirPocketStep.evalHeight_singleton] at hev
  cases s with
  | up => simp at hev
  | down m =>
    simp only [AirPocketStep.nextHeight?_down, Nat.le_zero] at hev
    split_ifs at hev with hm; exact m.ne_zero hm⟩

/-! ### Maximal down-run compression equivalence -/

/-- Evaluation of height along a list of `MotzkinStep`s starting from height `y`. -/
def motzkinEvalHeight (y : ℕ) : List MotzkinStep → Option ℕ
  | [] => some y | s :: ms => (s.nextHeight? y).bind (fun y' ↦ motzkinEvalHeight y' ms)

/-- Underlying list of `MotzkinStep`s of a `MotzkinPath`. -/
def motzkinPathToList {p j l : ℕ} : MotzkinPath p j l → List MotzkinStep
  | .nil _ => [] | .cons s _ tail => s :: motzkinPathToList tail

private lemma motzkinToList_spec {p y k : ℕ} (ω : MotzkinPath p y k) (hω : ω.IsDyck) :
    motzkinEvalHeight y (motzkinPathToList ω) = some k ∧
      ∀ s ∈ motzkinPathToList ω, s ≠ .level := by
  induction ω with
  | nil _ => exact ⟨rfl, by simp [motzkinPathToList]⟩
  | cons s hs tail ih =>
    rcases (MotzkinPath.isDyck_cons _ _ _).mp hω with ⟨hs_ne, htail⟩
    rcases ih htail with ⟨hev, hmem⟩
    exact ⟨by simp [motzkinPathToList, motzkinEvalHeight, hs, Option.bind, hev],
      List.forall_mem_cons.mpr ⟨hs_ne, hmem⟩⟩

/-- Reconstruct a `DyckPath` from a level-free list of `MotzkinStep`s ending at height `k`. -/
def dyckPathOfList (k : ℕ) : ∀ (y : ℕ) (ms : List MotzkinStep),
    motzkinEvalHeight y ms = some k → (∀ s ∈ ms, s ≠ .level) → (p : ℕ) × DyckPath p y k
  | y, [], hbs, _ => (Option.some.inj hbs).symm ▸
      (⟨0, ⟨.nil k, MotzkinPath.isDyck_nil k⟩⟩ : (p : ℕ) × DyckPath p k k)
  | y, .up :: ms, hbs, hnl =>
    let ⟨p, ω⟩ := dyckPathOfList k (y + 1) ms hbs fun s hs ↦
      hnl s (List.mem_cons_of_mem _ hs)
    ⟨p + 1, ⟨.cons .up (MotzkinStep.nextHeight?_up y) ω.1,
      (MotzkinPath.isDyck_cons _ _ _).mpr ⟨by decide, ω.2⟩⟩⟩
  | _, .level :: _, _, hnl => False.elim (hnl .level List.mem_cons_self rfl)
  | 0, .down :: _, hbs, _ => False.elim (by simp [motzkinEvalHeight] at hbs)
  | y' + 1, .down :: ms, hbs, hnl =>
    let ⟨p, ω⟩ := dyckPathOfList k y' ms hbs fun s hs ↦ hnl s (List.mem_cons_of_mem _ hs)
    ⟨p + 1, ⟨.cons .down (MotzkinStep.nextHeight?_down_succ y') ω.1,
      (MotzkinPath.isDyck_cons _ _ _).mpr ⟨by decide, ω.2⟩⟩⟩

private lemma toList_ofDyckList (k y : ℕ) (ms : List MotzkinStep)
    (hbs : motzkinEvalHeight y ms = some k) (hnl : ∀ s ∈ ms, s ≠ .level) :
    motzkinPathToList (dyckPathOfList k y ms hbs hnl).2.1 = ms := by
  induction ms generalizing y with
  | nil => obtain rfl : y = k := Option.some.inj hbs; rfl
  | cons s ms ih =>
    cases s with
    | up => exact congrArg (.up :: ·) (ih (y + 1) hbs _)
    | level => exact False.elim (hnl .level List.mem_cons_self rfl)
    | down =>
      cases y with
      | zero => simp [motzkinEvalHeight] at hbs
      | succ y' => exact congrArg (.down :: ·) (ih y' hbs _)

private lemma ofDyckList_toList {p y k : ℕ} (ω : MotzkinPath p y k) (hω : ω.IsDyck) :
    dyckPathOfList k y (motzkinPathToList ω) (motzkinToList_spec ω hω).1
        (motzkinToList_spec ω hω).2 = ⟨p, ⟨ω, hω⟩⟩ := by
  induction ω with
  | nil _ => rfl
  | @cons _ j m _ s hs tail ih =>
    rcases (MotzkinPath.isDyck_cons _ _ _).mp hω with ⟨hs_ne, htail⟩
    cases s with
    | up =>
      obtain rfl : j + 1 = m := Option.some.inj hs
      dsimp only [motzkinPathToList, dyckPathOfList]; rw [ih htail]
    | level => exact absurd rfl hs_ne
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = m := Option.some.inj hs
        dsimp only [motzkinPathToList, dyckPathOfList]; rw [ih htail]

/-- `AirPocketStep.compressMotzkin` never produces two consecutive down-steps. -/
theorem AirPocketStep.isChain_compressMotzkin (ms : List MotzkinStep) :
    (AirPocketStep.compressMotzkin ms).IsChain
      fun s₁ s₂ ↦ ¬ (s₁.isDown = true ∧ s₂.isDown = true) := by
  induction ms with
  | nil => exact .nil
  | cons s ms ih =>
    cases s with
    | up => exact List.isChain_cons.mpr ⟨fun _ _ ↦ by simp, ih⟩
    | level => exact ih
    | down =>
      dsimp only [AirPocketStep.compressMotzkin]
      cases h : AirPocketStep.compressMotzkin ms with
      | nil => exact .singleton _
      | cons t rest =>
        rw [h] at ih
        cases t with
        | up => exact ih.cons_cons (by simp)
        | down m =>
          rw [List.isChain_cons] at ih ⊢; exact ⟨fun y hy ↦ by simpa using ih.1 y hy, ih.2⟩

private lemma expandMotzkin_compressMotzkin {ms : List MotzkinStep}
    (hnl : ∀ s ∈ ms, s ≠ .level) :
    AirPocketStep.expandMotzkin (AirPocketStep.compressMotzkin ms) = ms := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    have hnl' : ∀ t ∈ ms, t ≠ .level := fun t ht ↦ hnl t (List.mem_cons_of_mem _ ht)
    cases s with
    | up => simp [ih hnl']
    | level => exact False.elim (hnl .level List.mem_cons_self rfl)
    | down =>
      dsimp only [AirPocketStep.compressMotzkin]
      cases h : AirPocketStep.compressMotzkin ms with
      | nil =>
        have hms : ms = [] := by rw [← ih hnl', h]; rfl
        subst hms; rfl
      | cons t rest =>
        cases t with
        | up =>
          change .down :: AirPocketStep.expandMotzkin (.up :: rest) = .down :: ms; rw [← h, ih hnl']
        | down m =>
          have hcoe : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := rfl
          simp only [AirPocketStep.expandMotzkin_down, hcoe, List.replicate_succ, List.cons_append]
          change .down :: AirPocketStep.expandMotzkin (.down m :: rest) = .down :: ms
          rw [← h, ih hnl']

private lemma compressMotzkin_replicate_down (d : ℕ) {ms : List MotzkinStep}
    (h : ∀ (m : ℕ+) (rest : List AirPocketStep),
      AirPocketStep.compressMotzkin ms ≠ .down m :: rest) :
    AirPocketStep.compressMotzkin (List.replicate (d + 1) .down ++ ms) =
      .down ⟨d + 1, d.succ_pos⟩ :: AirPocketStep.compressMotzkin ms := by
  induction d with
  | zero =>
    rw [List.replicate_one, List.singleton_append, AirPocketStep.compressMotzkin]
    cases hc : AirPocketStep.compressMotzkin ms with
    | nil => rfl
    | cons s rest => cases s with | up => rfl | down m => exact False.elim (h m rest hc)
  | succ d ih => rw [List.replicate_succ, List.cons_append, AirPocketStep.compressMotzkin, ih]; rfl

private lemma compressMotzkin_expandMotzkin {l : List AirPocketStep}
    (hl : l.IsChain fun s₁ s₂ ↦ ¬ (s₁.isDown = true ∧ s₂.isDown = true)) :
    AirPocketStep.compressMotzkin (AirPocketStep.expandMotzkin l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have htail := hl.tail
    cases s with
    | up => simp [ih htail]
    | down m =>
      simp only [AirPocketStep.expandMotzkin_down]
      have hno : ∀ (m' : ℕ+) (rest : List AirPocketStep),
          AirPocketStep.compressMotzkin (AirPocketStep.expandMotzkin l) ≠ .down m' :: rest := by
        rw [ih htail]; rintro m' rest rfl; have := List.rel_of_isChain_cons_cons hl; simp at this
      have hm : (m : ℕ) = (m : ℕ) - 1 + 1 := by have := m.pos; omega
      rw [hm, compressMotzkin_replicate_down ((m : ℕ) - 1) hno, ih htail]
      refine congrArg (· :: l) (congrArg AirPocketStep.down (Subtype.ext ?_))
      change (m : ℕ) - 1 + 1 = (m : ℕ); exact hm.symm

/-- `AirPocketStep.expandMotzkin` contains no `.level` steps. -/
theorem AirPocketStep.expandMotzkin_ne_level (l : List AirPocketStep) :
    ∀ s ∈ AirPocketStep.expandMotzkin l, s ≠ .level := by
  induction l with
  | nil => simp
  | cons t l ih =>
    cases t with
    | up => exact List.forall_mem_cons.mpr ⟨by decide, ih⟩
    | down m =>
      intro s hs
      simp only [AirPocketStep.expandMotzkin_down, List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_, rfl⟩ | hs; · decide
      exact ih s hs

private lemma evalHeight_replicate_down (d y : ℕ) (ms : List MotzkinStep) :
    motzkinEvalHeight y (List.replicate d .down ++ ms) =
      (if d ≤ y then some (y - d) else none).bind (fun y' ↦ motzkinEvalHeight y' ms) := by
  induction d generalizing y with
  | zero => simp [Option.bind]
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append]
    cases y with
    | zero => simp [motzkinEvalHeight]
    | succ y' =>
      simp only [motzkinEvalHeight, MotzkinStep.nextHeight?_down_succ, Option.bind,
        Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]; exact ih y'

private lemma evalHeight_expandMotzkin (y : ℕ) (l : List AirPocketStep) :
    motzkinEvalHeight y (AirPocketStep.expandMotzkin l) = AirPocketStep.evalHeight y l := by
  induction l generalizing y with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | up => exact ih (y + 1)
    | down m =>
      simp only [AirPocketStep.expandMotzkin_down, evalHeight_replicate_down,
        AirPocketStep.evalHeight_cons, AirPocketStep.nextHeight?_down]
      cases (if (m : ℕ) ≤ y then some (y - (m : ℕ)) else none) <;> simp [Option.bind, ih]

/-- Explicit bijection condensing each maximal contiguous run of `.down` steps in an ordinary
partial `Combinatorics.DyckPath p 0 k` into a single `AirPocketStep.down m` step of an
`AirPocketDyckPath n k` (and inverse expanding `.down m` into `m` consecutive `.down` steps). -/
def dyckPathCompressEquiv (k : ℕ) :
    ((p : ℕ) × Combinatorics.DyckPath p 0 k) ≃ ((n : ℕ) × AirPocketDyckPath n k) where
  toFun := fun ⟨_, ω⟩ ↦
    let cs := AirPocketStep.compressMotzkin (motzkinPathToList ω.1)
    ⟨cs.length, ⟨cs, rfl, by
      rcases motzkinToList_spec ω.1 ω.2 with ⟨hev, hnl⟩
      rw [← evalHeight_expandMotzkin, expandMotzkin_compressMotzkin hnl, hev],
      AirPocketStep.isChain_compressMotzkin (motzkinPathToList ω.1)⟩⟩
  invFun := fun ⟨_, p⟩ ↦
    dyckPathOfList k 0 (AirPocketStep.expandMotzkin p.steps)
      (by rw [evalHeight_expandMotzkin, p.evalHeight_steps])
      (AirPocketStep.expandMotzkin_ne_level p.steps)
  left_inv := fun ⟨_, ω⟩ ↦ by
    dsimp only; rcases motzkinToList_spec ω.1 ω.2 with ⟨_, hnl⟩
    have hexp := expandMotzkin_compressMotzkin hnl
    generalize_proofs h1 h2; revert h1 h2; rw [hexp]; intro _ _; exact ofDyckList_toList ω.1 ω.2
  right_inv := fun ⟨_, p⟩ ↦ by
    apply sigma_len_ext; dsimp only
    rw [toList_ofDyckList, compressMotzkin_expandMotzkin p.no_adj_down]

@[simp, grind =] theorem dyckPathCompressEquiv_steps {k p : ℕ} (ω : Combinatorics.DyckPath p 0 k) :
    (dyckPathCompressEquiv k ⟨p, ω⟩).2.steps =
      AirPocketStep.compressMotzkin (motzkinPathToList ω.1) := rfl

/-! ### Upper and lower state layers, generating series, and recursions -/

namespace AirPocketDyckPath

/-- A left-to-right `AirPocketDyckPath` lands in the **upper layer** if not ending in `.down m`. -/
def InUpperLayer {n k : ℕ} (p : AirPocketDyckPath n k) : Prop :=
  ∀ m : ℕ+, p.steps.getLast? ≠ some (.down m)
theorem inUpperLayer_def {n k : ℕ} (p : AirPocketDyckPath n k) :
    p.InUpperLayer = ∀ m : ℕ+, p.steps.getLast? ≠ some (.down m) := rfl
@[grind =] theorem inUpperLayer_iff {n k : ℕ} (p : AirPocketDyckPath n k) :
    p.InUpperLayer ↔ ∀ m : ℕ+, p.steps.getLast? ≠ some (.down m) := Iff.rfl

/-- A left-to-right `AirPocketDyckPath` lands in the **lower layer** if ending in `.down m`. -/
def InLowerLayer {n k : ℕ} (p : AirPocketDyckPath n k) : Prop :=
  ∃ m : ℕ+, p.steps.getLast? = some (.down m)
theorem inLowerLayer_def {n k : ℕ} (p : AirPocketDyckPath n k) :
    p.InLowerLayer = ∃ m : ℕ+, p.steps.getLast? = some (.down m) := rfl
@[grind =] theorem inLowerLayer_iff {n k : ℕ} (p : AirPocketDyckPath n k) :
    p.InLowerLayer ↔ ∃ m : ℕ+, p.steps.getLast? = some (.down m) := Iff.rfl

/-- Computable `DecidablePred` instance for `AirPocketDyckPath.InUpperLayer`. -/
instance instDecidablePredInUpperLayer {n k : ℕ} : DecidablePred (@InUpperLayer n k) := fun p ↦
  match h : p.steps.getLast? with
  | none => isTrue (by simp [InUpperLayer, h]) | some .up => isTrue (by simp [InUpperLayer, h])
  | some (.down m) => isFalse (fun hp ↦ hp m h)

/-- Computable `DecidablePred` instance for `AirPocketDyckPath.InLowerLayer`. -/
instance instDecidablePredInLowerLayer {n k : ℕ} : DecidablePred (@InLowerLayer n k) := fun p ↦
  match h : p.steps.getLast? with
  | none => isFalse (by simp [InLowerLayer, h]) | some .up => isFalse (by simp [InLowerLayer, h])
  | some (.down m) => isTrue ⟨m, h⟩

/-- Every left-to-right `AirPocketDyckPath` lands in the lower layer iff not in the upper layer. -/
theorem inLowerLayer_iff_not_inUpperLayer {n k : ℕ} (p : AirPocketDyckPath n k) :
    p.InLowerLayer ↔ ¬ p.InUpperLayer := by simp [InLowerLayer, InUpperLayer]

/-- Partition equivalence decomposing `AirPocketDyckPath n k` into upper and lower layers. -/
def layerEquiv (n k : ℕ) :
    {p : AirPocketDyckPath n k // p.InUpperLayer} ⊕
      {p : AirPocketDyckPath n k // p.InLowerLayer} ≃ AirPocketDyckPath n k where
  toFun | .inl p => p.1 | .inr p => p.1
  invFun p :=
    if h : p.InUpperLayer then .inl ⟨p, h⟩ else .inr ⟨p, p.inLowerLayer_iff_not_inUpperLayer.mpr h⟩
  left_inv
    | .inl ⟨p, hp⟩ => by simp [hp]
    | .inr ⟨p, hp⟩ => by simp [p.inLowerLayer_iff_not_inUpperLayer.mp hp]
  right_inv p := by by_cases h : p.InUpperLayer <;> simp [h]
@[simp, grind =] theorem layerEquiv_inl {n k : ℕ}
    (p : {p : AirPocketDyckPath n k // p.InUpperLayer}) : layerEquiv n k (.inl p) = p.1 := rfl
@[simp, grind =] theorem layerEquiv_inr {n k : ℕ}
    (p : {p : AirPocketDyckPath n k // p.InLowerLayer}) : layerEquiv n k (.inr p) = p.1 := rfl

private def prevHeight {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) : ℕ :=
  (AirPocketStep.evalHeight 0 q.steps.dropLast).getD 0
private def lastStep {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) : AirPocketStep :=
  q.steps.getLast (List.ne_nil_of_length_pos (by simp [q.length_steps]))
private lemma steps_eq_snoc {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) :
    q.steps = q.steps.dropLast ++ [q.lastStep] := (List.dropLast_append_getLast _).symm
private lemma getLast?_eq_lastStep {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) :
    q.steps.getLast? = some q.lastStep := List.getLast?_eq_some_getLast _
private def initPath {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) :
    AirPocketDyckPath n q.prevHeight :=
  ⟨q.steps.dropLast, by simp [q.length_steps],
    (AirPocketStep.evalHeight_snoc_inv (by rw [← q.steps_eq_snoc]; exact q.evalHeight_steps)).1,
    q.no_adj_down.dropLast⟩
private lemma nextHeight?_lastStep {n k : ℕ} (q : AirPocketDyckPath (n + 1) k) :
    q.lastStep.nextHeight? q.prevHeight = some k :=
  (AirPocketStep.evalHeight_snoc_inv (by rw [← q.steps_eq_snoc]; exact q.evalHeight_steps)).2
private lemma inUpperLayer_initPath {n k : ℕ} (q : AirPocketDyckPath (n + 1) k)
    (hd : q.lastStep.isDown = true) : q.initPath.InUpperLayer := by
  intro m hm; have hch := q.no_adj_down; rw [q.steps_eq_snoc, List.isChain_append] at hch
  exact hch.2.2 (.down m) hm q.lastStep (by simp) ⟨rfl, hd⟩
private def snoc {n j k : ℕ} (p : AirPocketDyckPath n j) (s : AirPocketStep)
    (hs : s.nextHeight? j = some k) (hd : s.isDown = true → p.InUpperLayer) :
    AirPocketDyckPath (n + 1) k :=
  ⟨p.steps ++ [s], by simp [p.length_steps], by
    rw [AirPocketStep.evalHeight_append, p.evalHeight_steps]; simpa using hs,
    List.isChain_append.mpr ⟨p.no_adj_down, .singleton _, fun x hx y hy ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      rintro ⟨hxd, hyd⟩; rcases AirPocketStep.isDown_eq_true_iff.mp hxd with ⟨m', rfl⟩
      exact hd hyd m' hx⟩⟩

end AirPocketDyckPath

export AirPocketDyckPath (inLowerLayer_iff_not_inUpperLayer)

/-- Number of length-`n` left-to-right upper-layer air-pocket paths ending at height `k`. -/
def upperAirPocketCount (n k : ℕ) : ℕ := Fintype.card {p : AirPocketDyckPath n k // p.InUpperLayer}
theorem upperAirPocketCount_def (n k : ℕ) :
    upperAirPocketCount n k = Fintype.card {p : AirPocketDyckPath n k // p.InUpperLayer} := rfl

/-- Number of length-`n` left-to-right lower-layer air-pocket paths ending at height `k`. -/
def lowerAirPocketCount (n k : ℕ) : ℕ := Fintype.card {p : AirPocketDyckPath n k // p.InLowerLayer}
theorem lowerAirPocketCount_def (n k : ℕ) :
    lowerAirPocketCount n k = Fintype.card {p : AirPocketDyckPath n k // p.InLowerLayer} := rfl

/-- Number of length-`n` left-to-right partial air-pocket paths ending at height `k`. -/
def partialAirPocketCount (n k : ℕ) : ℕ := Fintype.card (AirPocketDyckPath n k)
theorem partialAirPocketCount_def (n k : ℕ) :
    partialAirPocketCount n k = Fintype.card (AirPocketDyckPath n k) := rfl

/-- Upper-layer and lower-layer path counts sum to `partialAirPocketCount n k`. -/
theorem upperAirPocketCount_add_lowerAirPocketCount (n k : ℕ) :
    upperAirPocketCount n k + lowerAirPocketCount n k = partialAirPocketCount n k := by
  rw [upperAirPocketCount_def, lowerAirPocketCount_def, partialAirPocketCount_def,
    ← Fintype.card_sum]; exact Fintype.card_congr (AirPocketDyckPath.layerEquiv n k)

/-- Finite enumeration of length-`n` left-to-right partial air-pocket paths at any height `k`. -/
instance instFintypeSigmaAirPocketDyckPath (n : ℕ) : Fintype ((k : ℕ) × AirPocketDyckPath n k) :=
  Fintype.ofEquiv ((k : Fin (n + 1)) × AirPocketDyckPath n k.val)
    ⟨fun x ↦ ⟨x.1.val, x.2⟩,
      fun x ↦ ⟨⟨x.1, Nat.lt_succ_of_le (le_length_of_airPocketDyckPath x.2)⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Total number of length-`n` left-to-right partial air-pocket paths ending at any height. -/
def totalAirPocketCount (n : ℕ) : ℕ := Fintype.card ((k : ℕ) × AirPocketDyckPath n k)
theorem totalAirPocketCount_def (n : ℕ) :
    totalAirPocketCount n = Fintype.card ((k : ℕ) × AirPocketDyckPath n k) := rfl

/-- Decomposition of `totalAirPocketCount n` as the finite sum over `0 ≤ k ≤ n`. -/
theorem totalAirPocketCount_eq_sum (n : ℕ) :
    totalAirPocketCount n = ∑ k ∈ Finset.range (n + 1), partialAirPocketCount n k := by
  have e : ((k : ℕ) × AirPocketDyckPath n k) ≃ ((k : Fin (n + 1)) × AirPocketDyckPath n k.val) :=
    ⟨fun x ↦ ⟨⟨x.1, Nat.lt_succ_of_le (le_length_of_airPocketDyckPath x.2)⟩, x.2⟩,
      fun x ↦ ⟨x.1.val, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [totalAirPocketCount_def, Fintype.card_congr e, Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]; rfl

/-- Generating power series $f_k(z)$ over `R` for left-to-right upper-layer paths at height `k`. -/
noncomputable def upperAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (upperAirPocketCount n k : R)
theorem upperAirPocketSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    upperAirPocketSeries R k = PowerSeries.mk fun n ↦ (upperAirPocketCount n k : R) := rfl
@[simp, grind =] theorem coeff_upperAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (upperAirPocketSeries R k) = (upperAirPocketCount n k : R) :=
  PowerSeries.coeff_mk n _

/-- Generating power series $g_k(z)$ over `R` for left-to-right lower-layer paths at height `k`. -/
noncomputable def lowerAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (lowerAirPocketCount n k : R)
theorem lowerAirPocketSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    lowerAirPocketSeries R k = PowerSeries.mk fun n ↦ (lowerAirPocketCount n k : R) := rfl
@[simp, grind =] theorem coeff_lowerAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (lowerAirPocketSeries R k) = (lowerAirPocketCount n k : R) :=
  PowerSeries.coeff_mk n _

/-- Generating power series $f_k(z) + g_k(z)$ over `R` for left-to-right partial paths at `k`. -/
noncomputable def partialAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partialAirPocketCount n k : R)
theorem partialAirPocketSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    partialAirPocketSeries R k = PowerSeries.mk fun n ↦ (partialAirPocketCount n k : R) := rfl
@[simp, grind =] theorem coeff_partialAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (partialAirPocketSeries R k) = (partialAirPocketCount n k : R) :=
  PowerSeries.coeff_mk n _

/-- Generating power series $\mathrm{TOTAL}(z)$ over `R` for left-to-right partial paths. -/
noncomputable def totalAirPocketSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalAirPocketCount n : R)
theorem totalAirPocketSeries_def (R : Type*) [Semiring R] :
    totalAirPocketSeries R = PowerSeries.mk fun n ↦ (totalAirPocketCount n : R) := rfl
@[simp, grind =] theorem coeff_totalAirPocketSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (totalAirPocketSeries R) = (totalAirPocketCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Layer decomposition `upperAirPocketSeries R k + lowerAirPocketSeries R k =
partialAirPocketSeries R k`. -/
theorem upperAirPocketSeries_add_lowerAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) :
    upperAirPocketSeries R k + lowerAirPocketSeries R k = partialAirPocketSeries R k := by
  ext n; simp [← Nat.cast_add, upperAirPocketCount_add_lowerAirPocketCount]

private lemma upperAirPocketCount_succ_zero (n : ℕ) : upperAirPocketCount (n + 1) 0 = 0 := by
  rw [upperAirPocketCount_def]
  have : IsEmpty {p : AirPocketDyckPath (n + 1) 0 // p.InUpperLayer} := ⟨fun ⟨q, hq⟩ ↦ by
    cases hs : q.lastStep with
    | down m => exact hq m (q.getLast?_eq_lastStep.trans (congrArg some hs))
    | up => have h := q.nextHeight?_lastStep; simp [hs] at h⟩
  exact Fintype.card_eq_zero

/-- Boundary identity $f_0(z) = 1$: the only upper-layer path ending at height `0` is empty. -/
theorem upperAirPocketSeries_zero (R : Type*) [Semiring R] : upperAirPocketSeries R 0 = 1 := by
  have h0 : upperAirPocketCount 0 0 = 1 := by
    rw [upperAirPocketCount_def]
    have hp0 : (default : AirPocketDyckPath 0 0).InUpperLayer := by
      change ∀ m : ℕ+, ([] : List AirPocketStep).getLast? ≠ some (.down m); simp
    have : Unique {p : AirPocketDyckPath 0 0 // p.InUpperLayer} :=
      ⟨⟨⟨default, hp0⟩⟩, fun ⟨p, _⟩ ↦ Subtype.ext (Subsingleton.elim p default)⟩
    exact Fintype.card_unique
  ext n; cases n <;> simp [h0, upperAirPocketCount_succ_zero]

private def upperSuccEquiv (n k : ℕ) :
    {p : AirPocketDyckPath (n + 1) (k + 1) // p.InUpperLayer} ≃ AirPocketDyckPath n k where
  toFun := fun ⟨q, hq⟩ ↦ ⟨q.steps.dropLast, by simp [q.length_steps], by
    have hup : q.lastStep = .up := by
      cases hs : q.lastStep with
      | up => rfl
      | down m => exact False.elim (hq m (q.getLast?_eq_lastStep.trans (congrArg some hs)))
    have hpv : q.prevHeight = k := by
      have h := q.nextHeight?_lastStep; rw [hup] at h; exact Nat.succ.inj (Option.some.inj h)
    exact q.initPath.evalHeight_steps.trans (congrArg some hpv), q.no_adj_down.dropLast⟩
  invFun p := ⟨p.snoc .up rfl (by simp),
    by simp [AirPocketDyckPath.InUpperLayer, AirPocketDyckPath.snoc]⟩
  left_inv := fun ⟨q, hq⟩ ↦ by
    have hup : q.lastStep = .up := by
      cases hs : q.lastStep with
      | up => rfl
      | down m => exact False.elim (hq m (q.getLast?_eq_lastStep.trans (congrArg some hs)))
    apply Subtype.ext; ext1; dsimp only [AirPocketDyckPath.snoc]; rw [← hup, ← q.steps_eq_snoc]
  right_inv _ := AirPocketDyckPath.ext List.dropLast_concat

private lemma upperAirPocketCount_succ_succ (n k : ℕ) :
    upperAirPocketCount (n + 1) (k + 1) = partialAirPocketCount n k :=
  Fintype.card_congr (upperSuccEquiv n k)

/-- Step recursion $f_{k+1}(z) = z f_k(z) + z g_k(z)$ for left-to-right upper-layer series. -/
theorem upperAirPocketSeries_succ (R : Type*) [Semiring R] (k : ℕ) :
    upperAirPocketSeries R (k + 1) =
      PowerSeries.X * upperAirPocketSeries R k + PowerSeries.X * lowerAirPocketSeries R k := by
  ext n; cases n with
  | zero =>
    have : IsEmpty (AirPocketDyckPath 0 (k + 1)) := isEmpty_airPocketDyckPath_of_gt k.succ_pos
    have h0 : upperAirPocketCount 0 (k + 1) = 0 := Fintype.card_eq_zero; simp [h0]
  | succ n => simp [upperAirPocketCount_succ_succ, ← upperAirPocketCount_add_lowerAirPocketCount]

/-- Positive-height form $f_k(z) = z f_{k-1}(z) + z g_{k-1}(z)$ for `1 ≤ k`. -/
theorem upperAirPocketSeries_of_pos (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    upperAirPocketSeries R k =
      PowerSeries.X * upperAirPocketSeries R (k - 1) +
        PowerSeries.X * lowerAirPocketSeries R (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk]; exact upperAirPocketSeries_succ R (k - 1)

private lemma lowerAirPocketCount_zero (k : ℕ) : lowerAirPocketCount 0 k = 0 := by
  rw [lowerAirPocketCount_def]
  have : IsEmpty {p : AirPocketDyckPath 0 k // p.InLowerLayer} := ⟨fun ⟨p, m, hm⟩ ↦ by
    simp [List.eq_nil_of_length_eq_zero p.length_steps] at hm⟩
  exact Fintype.card_eq_zero

/-- The constant term of `lowerAirPocketSeries R k` vanishes (`[z^0] g_k(z) = 0`). -/
theorem coeff_zero_lowerAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff 0 (lowerAirPocketSeries R k) = 0 := by simp [lowerAirPocketCount_zero]

private lemma sigma_icc_ext {n k : ℕ}
    {x y : (j : Finset.Icc (k + 1) n) × {p : AirPocketDyckPath n j.val // p.InUpperLayer}}
    (hj : x.1.val = y.1.val) (hs : x.2.1.steps = y.2.1.steps) : x = y := by
  rcases x with ⟨⟨j₁, _⟩, ⟨p₁, _⟩⟩; rcases y with ⟨⟨j₂, _⟩, ⟨p₂, _⟩⟩
  dsimp only at hj hs; subst hj; cases AirPocketDyckPath.ext hs; rfl

private def lowerSuccEquiv (n k : ℕ) :
    {q : AirPocketDyckPath (n + 1) k // q.InLowerLayer} ≃
      (j : Finset.Icc (k + 1) n) × {p : AirPocketDyckPath n j.val // p.InUpperLayer} where
  toFun := fun ⟨q, hq⟩ ↦
    have hsd : ∃ m : ℕ+, q.lastStep = .down m := by
      rcases hq with ⟨m, hm⟩; exact ⟨m, Option.some.inj (q.getLast?_eq_lastStep.symm.trans hm)⟩
    have hjm : q.prevHeight ∈ Finset.Icc (k + 1) n := by
      rw [Finset.mem_Icc]; refine ⟨?_, le_length_of_airPocketDyckPath q.initPath⟩
      have hnx := q.nextHeight?_lastStep; rcases hsd with ⟨m, hm⟩
      rw [hm, AirPocketStep.nextHeight?_down] at hnx; split_ifs at hnx
      simp only [Option.some.injEq] at hnx; have := m.pos; omega
    ⟨⟨q.prevHeight, hjm⟩,
      ⟨q.initPath, q.inUpperLayer_initPath (by rcases hsd with ⟨m, h⟩; simp [h])⟩⟩
  invFun := fun ⟨⟨j, hj⟩, ⟨p, hp⟩⟩ ↦
    have hjb := Finset.mem_Icc.mp hj
    let m : ℕ+ := ⟨j - k, by omega⟩
    ⟨p.snoc (.down m) (by
        have hle : (m : ℕ) ≤ j := Nat.sub_le j k
        simp only [AirPocketStep.nextHeight?_down, hle, ↓reduceIte, Option.some.injEq]
        change j - (j - k) = k; omega) (fun _ ↦ hp), ⟨m, by simp [AirPocketDyckPath.snoc]⟩⟩
  left_inv := fun ⟨q, hq⟩ ↦ by
    apply Subtype.ext; ext1; dsimp only [AirPocketDyckPath.snoc, AirPocketDyckPath.initPath]
    rcases hq with ⟨m, hm⟩
    have hlast : q.lastStep = .down m := Option.some.inj (q.getLast?_eq_lastStep.symm.trans hm)
    have hnx := q.nextHeight?_lastStep
    rw [hlast, AirPocketStep.nextHeight?_down] at hnx; split_ifs at hnx
    simp only [Option.some.injEq] at hnx
    have hm_val : q.prevHeight - k = (m : ℕ) := by have := m.pos; omega
    have hm_eq : (⟨q.prevHeight - k, by rw [hm_val]; exact m.pos⟩ : ℕ+) = m := Subtype.ext hm_val
    rw [hm_eq, ← hlast, ← q.steps_eq_snoc]
  right_inv := fun ⟨⟨j, _⟩, ⟨p, _⟩⟩ ↦ by
    apply sigma_icc_ext <;>
      dsimp only [AirPocketDyckPath.prevHeight, AirPocketDyckPath.initPath, AirPocketDyckPath.snoc]
    · rw [List.dropLast_concat, p.evalHeight_steps]; rfl
    · exact List.dropLast_concat

private lemma lowerAirPocketCount_succ (n k : ℕ) :
    lowerAirPocketCount (n + 1) k = ∑ j ∈ Finset.Icc (k + 1) n, upperAirPocketCount n j := by
  rw [lowerAirPocketCount_def, Fintype.card_congr (lowerSuccEquiv n k), Fintype.card_sigma]
  simp only [← upperAirPocketCount_def]
  exact Finset.sum_coe_sort (Finset.Icc (k + 1) n) (fun j ↦ upperAirPocketCount n j)

/-- Coefficient recursion `[z^{n+1}] g_k(z) = ∑_{j = k + 1}^n [z^n] f_j(z)`. -/
theorem coeff_succ_lowerAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff (n + 1) (lowerAirPocketSeries R k) =
      ∑ j ∈ Finset.Icc (k + 1) n, PowerSeries.coeff n (upperAirPocketSeries R j) := by
  simp [lowerAirPocketCount_succ]

/-- Two-step bijection between length-`n` partial air-pocket paths and length-`(n + 2)` lower-layer
paths returning to height `0`, appending `.up` then `.down (k + 1)`. -/
def totalAirPocketEquivLowerZero (n : ℕ) :
    ((k : ℕ) × AirPocketDyckPath n k) ≃ {p : AirPocketDyckPath (n + 2) 0 // p.InLowerLayer} where
  toFun := fun ⟨k, p⟩ ↦
    let m : ℕ+ := ⟨k + 1, k.succ_pos⟩
    ⟨⟨p.steps ++ [AirPocketStep.up, AirPocketStep.down m], by simp [p.length_steps], by
        rw [AirPocketStep.evalHeight_append, p.evalHeight_steps]
        dsimp only [Option.bind, AirPocketStep.evalHeight, AirPocketStep.nextHeight?, m]; simp,
        List.isChain_append.mpr ⟨p.no_adj_down, by simp, by simp⟩⟩, ⟨m, by simp⟩⟩
  invFun := fun ⟨q, _⟩ ↦
    let init₀ := q.steps.dropLast.dropLast
    ⟨(AirPocketStep.evalHeight 0 init₀).getD 0, ⟨init₀, by simp [init₀, q.length_steps], by
      have hne₂ : q.steps ≠ [] := List.ne_nil_of_length_pos (by simp [q.length_steps])
      have hne₁ : q.steps.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [q.length_steps])
      have hev := q.evalHeight_steps
      rw [← List.dropLast_append_getLast hne₂] at hev
      have hev₁ := (AirPocketStep.evalHeight_snoc_inv hev).1
      rw [← List.dropLast_append_getLast hne₁] at hev₁
      exact (AirPocketStep.evalHeight_snoc_inv hev₁).1,
      q.no_adj_down.dropLast.dropLast⟩⟩
  left_inv := fun ⟨k, p⟩ ↦ by
    have hdrop :
        (p.steps ++ [AirPocketStep.up, AirPocketStep.down ⟨k + 1, k.succ_pos⟩]).dropLast.dropLast =
          p.steps := by
      have h1 : p.steps ++ [AirPocketStep.up, AirPocketStep.down ⟨k + 1, k.succ_pos⟩] =
          (p.steps ++ [AirPocketStep.up]) ++ [AirPocketStep.down ⟨k + 1, k.succ_pos⟩] := by simp
      rw [h1, List.dropLast_concat, List.dropLast_concat]
    apply sigma_airPocket_ext <;> dsimp only
    · rw [hdrop, p.evalHeight_steps]; rfl
    · exact hdrop
  right_inv := fun ⟨q, hq⟩ ↦ by
    apply Subtype.ext; ext1; dsimp only
    have hne₂ : q.steps ≠ [] := List.ne_nil_of_length_pos (by simp [q.length_steps])
    have hne₁ : q.steps.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [q.length_steps])
    have hsplit : q.steps =
        q.steps.dropLast.dropLast ++ [q.steps.dropLast.getLast hne₁, q.steps.getLast hne₂] := by
      calc q.steps = q.steps.dropLast ++ [q.steps.getLast hne₂] :=
            (List.dropLast_append_getLast hne₂).symm
        _ = (q.steps.dropLast.dropLast ++ [q.steps.dropLast.getLast hne₁]) ++
              [q.steps.getLast hne₂] := by rw [List.dropLast_append_getLast hne₁]
        _ = _ := by simp
    rcases hq with ⟨m, hm⟩
    have hs₂ : q.steps.getLast hne₂ = .down m := by
      rwa [List.getLast?_eq_some_getLast hne₂, Option.some.injEq] at hm
    have hs₁ : q.steps.dropLast.getLast hne₁ = .up := by
      have hch := q.no_adj_down; rw [hsplit, List.isChain_append] at hch
      have hpair := List.rel_of_isChain_cons_cons hch.2.1
      cases hx : q.steps.dropLast.getLast hne₁ with
      | up => rfl
      | down m₁ => simp [hx, hs₂] at hpair
    have hev := q.evalHeight_steps
    rw [hsplit, hs₁, hs₂, AirPocketStep.evalHeight_append, Option.bind_eq_some_iff] at hev
    rcases hev with ⟨k₀, hk₀, hnx⟩
    simp only [AirPocketStep.evalHeight_cons, AirPocketStep.nextHeight?_up, Option.bind,
      AirPocketStep.evalHeight_nil, AirPocketStep.nextHeight?_down] at hnx
    split_ifs at hnx with hle
    simp only [Option.some.injEq] at hnx
    have hm_val : k₀ + 1 = (m : ℕ) := by omega
    have hm_eq : (⟨k₀ + 1, k₀.succ_pos⟩ : ℕ+) = m := Subtype.ext hm_val
    simp only [hk₀, Option.getD_some, hm_eq]
    rw [← hs₁, ← hs₂, ← hsplit]

private lemma totalAirPocketCount_eq_lowerZero (n : ℕ) :
    totalAirPocketCount n = lowerAirPocketCount (n + 2) 0 :=
  Fintype.card_congr (totalAirPocketEquivLowerZero n)

/-- Two-step generating series identity $z^2 \cdot \mathrm{TOTAL}(z) = g_0(z)$. -/
theorem X_sq_mul_totalAirPocketSeries (R : Type*) [Semiring R] :
    PowerSeries.X ^ 2 * totalAirPocketSeries R = lowerAirPocketSeries R 0 := by
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]
  rw [sq, mul_assoc]; ext m; match m with
  | 0 =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hX0, zero_mul,
      coeff_lowerAirPocketSeries, lowerAirPocketCount_zero, Nat.cast_zero]
  | 1 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hX0,
      zero_mul, coeff_lowerAirPocketSeries, lowerAirPocketCount_succ,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.cast_zero]
  | n + 2 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_totalAirPocketSeries,
      coeff_lowerAirPocketSeries, totalAirPocketCount_eq_lowerZero]

private lemma partialAirPocketCount_add_two_zero (n : ℕ) :
    partialAirPocketCount (n + 2) 0 = ∑ k ∈ Finset.range (n + 1), partialAirPocketCount n k := by
  rw [← upperAirPocketCount_add_lowerAirPocketCount, upperAirPocketCount_succ_zero, zero_add,
    ← totalAirPocketCount_eq_lowerZero, totalAirPocketCount_eq_sum]

private lemma partialAirPocketCount_succ_succ_of_le {n k : ℕ} (h : n ≤ k + 1) :
    partialAirPocketCount (n + 1) (k + 1) = partialAirPocketCount n k := by
  rw [← upperAirPocketCount_add_lowerAirPocketCount, upperAirPocketCount_succ_succ,
    lowerAirPocketCount_succ, Finset.Icc_eq_empty (by omega)]; simp

/-- There is `1` left-to-right Dyck path with air pockets of `2` steps returning to height `0`. -/
theorem card_airPocketDyckPath_two_zero : Fintype.card (AirPocketDyckPath 2 0) = 1 :=
  ((partialAirPocketCount_add_two_zero 0).trans (Finset.sum_range_one _)).trans Fintype.card_unique

/-- There are `2` left-to-right Dyck paths with air pockets of `4` steps returning to height `0`. -/
theorem card_airPocketDyckPath_four_zero : Fintype.card (AirPocketDyckPath 4 0) = 2 := by
  have hsum (f : ℕ → ℕ) : ∑ k ∈ Finset.range 3, f k = f 0 + f 1 + f 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h4 := (partialAirPocketCount_add_two_zero 2).trans (hsum _)
  have h20 : partialAirPocketCount 2 0 = 1 := card_airPocketDyckPath_two_zero
  have h21 : partialAirPocketCount 2 1 = 0 := by
    rw [partialAirPocketCount_succ_succ_of_le (by omega), partialAirPocketCount_def]
    exact Fintype.card_eq_zero
  have h22 : partialAirPocketCount 2 2 = 1 :=
    (partialAirPocketCount_succ_succ_of_le (by omega)).trans
      ((partialAirPocketCount_succ_succ_of_le (by omega)).trans Fintype.card_unique)
  rw [← partialAirPocketCount_def, h4, h20, h21, h22]

/-! ### Right-to-left partial Dyck paths with air pockets -/

/-- Elementary step of a right-to-left Dyck path with air pockets: up `(1, m)` or down `(1, -1)`. -/
inductive RtlAirPocketStep : Type
  | up (m : ℕ+) : RtlAirPocketStep
  | down : RtlAirPocketStep
  deriving DecidableEq, Repr

namespace RtlAirPocketStep

/-- Boolean indicator testing whether an `RtlAirPocketStep` is a condensed up-step. -/
def isUp : RtlAirPocketStep → Bool | .up _ => true | .down => false
theorem isUp_def (s : RtlAirPocketStep) :
    s.isUp = match s with | .up _ => true | .down => false := rfl
@[simp, grind =] theorem isUp_up (m : ℕ+) : isUp (.up m) = true := rfl
@[simp, grind =] theorem isUp_down : isUp .down = false := rfl

/-- Step-direction reversal mapping an `RtlAirPocketStep` to `AirPocketStep`. -/
def toLtr : RtlAirPocketStep → AirPocketStep | .up m => .down m | .down => .up
theorem toLtr_def (s : RtlAirPocketStep) :
    s.toLtr = match s with | .up m => .down m | .down => .up := rfl
@[simp, grind =] theorem toLtr_up (m : ℕ+) : toLtr (.up m) = .down m := rfl
@[simp, grind =] theorem toLtr_down : toLtr .down = .up := rfl
@[simp, grind =] theorem isDown_toLtr (s : RtlAirPocketStep) : s.toLtr.isDown = s.isUp := by
  cases s <;> rfl

/-- Height transition from `y` along an `RtlAirPocketStep`, returning `none` below `0`. -/
def nextHeight? (y : ℕ) : RtlAirPocketStep → Option ℕ
  | .up m => some (y + m)
  | .down => if 1 ≤ y then some (y - 1) else none
theorem nextHeight?_def (y : ℕ) (s : RtlAirPocketStep) : s.nextHeight? y =
    match s with | .up m => some (y + m) | .down => if 1 ≤ y then some (y - 1) else none := rfl
@[simp, grind =] theorem nextHeight?_up (y : ℕ) (m : ℕ+) :
    nextHeight? y (.up m) = some (y + m) := rfl
@[simp, grind =] theorem nextHeight?_down (y : ℕ) :
    nextHeight? y .down = if 1 ≤ y then some (y - 1) else none := rfl

theorem nextHeight?_eq_some_iff_toLtr {y z : ℕ} {s : RtlAirPocketStep} :
    s.nextHeight? y = some z ↔ s.toLtr.nextHeight? z = some y := by
  cases s with
  | up m =>
    simp only [nextHeight?_up, toLtr_up, AirPocketStep.nextHeight?_down]
    split_ifs with hle; · simp only [Option.some.injEq]; omega
    exact iff_of_false (by simp only [Option.some.injEq]; omega) (by simp)
  | down =>
    simp only [nextHeight?_down, toLtr_down, AirPocketStep.nextHeight?_up]
    split_ifs with hle; · simp only [Option.some.injEq]; omega
    exact iff_of_false (by simp) (by simp only [Option.some.injEq]; omega)

/-- Iterated height evaluation along a list of `RtlAirPocketStep`s starting from height `y`. -/
def evalHeight (y : ℕ) : List RtlAirPocketStep → Option ℕ
  | [] => some y
  | s :: l => (s.nextHeight? y).bind (fun y' ↦ evalHeight y' l)
theorem evalHeight_def (y : ℕ) (l : List RtlAirPocketStep) : evalHeight y l =
    match l with | [] => some y | s :: l' => (s.nextHeight? y).bind (evalHeight · l') := by
  cases l <;> rfl
@[simp, grind =] theorem evalHeight_nil (y : ℕ) : evalHeight y [] = some y := rfl
@[simp, grind =] theorem evalHeight_cons (y : ℕ) (s : RtlAirPocketStep)
    (l : List RtlAirPocketStep) :
    evalHeight y (s :: l) = (s.nextHeight? y).bind (fun y' ↦ evalHeight y' l) := rfl
/-- Evaluation of `RtlAirPocketStep.evalHeight` on a single-step list. -/
@[grind =] theorem evalHeight_singleton (y : ℕ) (s : RtlAirPocketStep) :
    evalHeight y [s] = s.nextHeight? y := by simp

/-- Concatenation law for `RtlAirPocketStep.evalHeight` along list append. -/
@[simp, grind =] theorem evalHeight_append (y : ℕ) (l₁ l₂ : List RtlAirPocketStep) :
    evalHeight y (l₁ ++ l₂) = (evalHeight y l₁).bind (fun y' ↦ evalHeight y' l₂) := by
  induction l₁ generalizing y with
  | nil => simp
  | cons s l₁ ih =>
    simp only [List.cons_append, evalHeight_cons]; cases s.nextHeight? y <;> simp [ih]

/-- Path-reversal duality between `RtlAirPocketStep.evalHeight` and `AirPocketStep.evalHeight`. -/
theorem evalHeight_eq_some_iff_reverse {y z : ℕ} {l : List RtlAirPocketStep} :
    evalHeight y l = some z ↔ AirPocketStep.evalHeight z (l.reverse.map toLtr) = some y := by
  induction l generalizing y z with
  | nil => simp [eq_comm]
  | cons s l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, AirPocketStep.evalHeight_append,
      evalHeight_cons, Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    exact ⟨fun ⟨y', hs, hl⟩ ↦ ⟨y', ih.mp hl, by simpa using nextHeight?_eq_some_iff_toLtr.mp hs⟩,
      fun ⟨y', hl, hs⟩ ↦ ⟨y', nextHeight?_eq_some_iff_toLtr.mpr (by simpa using hs), ih.mpr hl⟩⟩

/-- Every valid suffix `l` starting at height `y` and ending at `k` satisfies `y ≤ k + l.length`. -/
theorem le_add_length_of_evalHeight_eq_some {y k : ℕ} {l : List RtlAirPocketStep}
    (h : evalHeight y l = some k) : y ≤ k + l.length := by
  simpa using AirPocketStep.le_add_length_of_evalHeight_eq_some
    (evalHeight_eq_some_iff_reverse.mp h)

/-- Every `.up m` step in a valid `RtlAirPocketStep` list ending at `k` has `m ≤ k + l.length`. -/
theorem up_le_add_length_of_evalHeight_eq_some {y k : ℕ} {l : List RtlAirPocketStep}
    (h : evalHeight y l = some k) {m : ℕ+} (hm : RtlAirPocketStep.up m ∈ l) :
    (m : ℕ) ≤ k + l.length := by
  have hmem : AirPocketStep.down m ∈ l.reverse.map toLtr :=
    List.mem_map.mpr ⟨.up m, List.mem_reverse.mpr hm, rfl⟩
  simpa using AirPocketStep.down_le_add_length_of_evalHeight_eq_some
    (evalHeight_eq_some_iff_reverse.mp h) hmem

private lemma evalHeight_snoc_inv {y z : ℕ} {init : List RtlAirPocketStep} {s : RtlAirPocketStep}
    (h : evalHeight y (init ++ [s]) = some z) :
    evalHeight y init = some ((evalHeight y init).getD 0) ∧
      s.nextHeight? ((evalHeight y init).getD 0) = some z := by
  rw [evalHeight_append, Option.bind_eq_some_iff] at h; rcases h with ⟨y', hy', hs⟩
  simp only [hy', Option.getD_some, evalHeight_singleton] at hs ⊢; exact ⟨trivial, hs⟩

end RtlAirPocketStep

/-- Step-direction reversal mapping an `AirPocketStep` to the dual `RtlAirPocketStep`. -/
def AirPocketStep.toRtl : AirPocketStep → RtlAirPocketStep | .up => .down | .down m => .up m
@[simp, grind =] theorem AirPocketStep.toLtr_toRtl (s : AirPocketStep) : s.toRtl.toLtr = s := by
  cases s <;> rfl
@[simp, grind =] theorem RtlAirPocketStep.toRtl_toLtr (s : RtlAirPocketStep) :
    s.toLtr.toRtl = s := by cases s <;> rfl
@[simp, grind =] theorem AirPocketStep.isUp_toRtl (s : AirPocketStep) :
    s.toRtl.isUp = s.isDown := by cases s <;> rfl

private lemma map_toLtr_toRtl (l : List AirPocketStep) :
    (l.map AirPocketStep.toRtl).map RtlAirPocketStep.toLtr = l := by
  induction l with | nil => rfl | cons s l ih => simp [ih]
private lemma map_toRtl_toLtr (l : List RtlAirPocketStep) :
    (l.map RtlAirPocketStep.toLtr).map AirPocketStep.toRtl = l := by
  induction l with | nil => rfl | cons s l ih => simp [ih]

/-- A right-to-left **partial Dyck path with air pockets** of `n` steps from height `0` to `k`. -/
@[ext]
structure RtlAirPocketDyckPath (n k : ℕ) : Type where
  /-- Sequence of `n` right-to-left air-pocket steps. -/
  steps : List RtlAirPocketStep
  /-- The path consists of `n` steps. -/
  length_steps : steps.length = n
  /-- Starting at height `0`, the path stays non-negative and ends at height `k`. -/
  evalHeight_steps : RtlAirPocketStep.evalHeight 0 steps = some k
  /-- No two condensed up-steps occur consecutively. -/
  no_adj_up : steps.IsChain fun s₁ s₂ ↦ ¬ (s₁.isUp = true ∧ s₂.isUp = true)

/-- Every intermediate height `y` reached along a prefix of `RtlAirPocketDyckPath n k` satisfies
`y ≤ k + n`. -/
theorem le_add_length_of_rtlAirPocketDyckPath_prefix {n k y : ℕ} (p : RtlAirPocketDyckPath n k)
    {l₁ l₂ : List RtlAirPocketStep} (hsplit : p.steps = l₁ ++ l₂)
    (hy : RtlAirPocketStep.evalHeight 0 l₁ = some y) : y ≤ k + n := by
  have hev := p.evalHeight_steps
  rw [hsplit, RtlAirPocketStep.evalHeight_append, hy, Option.bind] at hev
  have := RtlAirPocketStep.le_add_length_of_evalHeight_eq_some hev
  have : l₁.length + l₂.length = n := by rw [← List.length_append, ← hsplit, p.length_steps]
  omega

/-- Decidable equality on `RtlAirPocketDyckPath n k` induced by step-list equality. -/
instance instDecidableEqRtlAirPocketDyckPath {n k : ℕ} : DecidableEq (RtlAirPocketDyckPath n k) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.steps = p₂.steps) RtlAirPocketDyckPath.ext_iff.symm

/-- Finite enumeration of `RtlAirPocketDyckPath n k` via step sizes bounded by `k + n`. -/
instance instFintypeRtlAirPocketDyckPath {n k : ℕ} : Fintype (RtlAirPocketDyckPath n k) where
  elems :=
    let imgs := Finset.univ.image fun v : Fin n → Option (Fin (k + n)) ↦ List.ofFn fun i ↦
      match v i with | none => RtlAirPocketStep.down | some j => .up ⟨j.val + 1, j.val.succ_pos⟩
    (imgs.subtype fun l ↦ l.length = n ∧ RtlAirPocketStep.evalHeight 0 l = some k ∧
      l.IsChain fun s₁ s₂ ↦ ¬ (s₁.isUp = true ∧ s₂.isUp = true)).map
      ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg RtlAirPocketDyckPath.steps h)⟩
  complete p := by
    simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨p.steps, p.length_steps, p.evalHeight_steps, p.no_adj_up⟩, ⟨fun i ↦
      encodeBoundedStep (k + n)
        (p.steps[i.val]'(by rw [p.length_steps]; exact i.isLt)).toLtr, ?_⟩, rfl⟩
    refine List.ext_getElem (by simp [p.length_steps]) fun i _ hi₂ ↦ ?_
    rw [List.getElem_ofFn]; dsimp only
    have hdec := decode_encodeBoundedStep (N := k + n) (s := (p.steps[i]'hi₂).toLtr) fun m hm ↦ by
      cases hs : p.steps[i]'hi₂ with
      | down => simp [hs] at hm
      | up m' =>
        simp only [hs, RtlAirPocketStep.toLtr_up, AirPocketStep.down.injEq] at hm; subst hm
        simpa [p.length_steps] using RtlAirPocketStep.up_le_add_length_of_evalHeight_eq_some
          p.evalHeight_steps (hs ▸ List.getElem_mem hi₂)
    have hrtl := congrArg AirPocketStep.toRtl hdec
    rw [RtlAirPocketStep.toRtl_toLtr] at hrtl
    cases h : encodeBoundedStep (k + n) (p.steps[i]'hi₂).toLtr
    · rw [h] at hrtl; exact hrtl
    · rw [h] at hrtl; exact hrtl

/-! ### Path reversal at `k = 0` and partial-path divergence at `k > 0` -/

/-- Reversal bijection between right-to-left and left-to-right Dyck paths with air pockets
returning to height `0`, reversing `steps` and swapping `up m ↔ down m` and `down ↔ up`. -/
def rtlReverseEquivZero (n : ℕ) : RtlAirPocketDyckPath n 0 ≃ AirPocketDyckPath n 0 where
  toFun p := ⟨p.steps.reverse.map RtlAirPocketStep.toLtr, by simp [p.length_steps],
    RtlAirPocketStep.evalHeight_eq_some_iff_reverse.mp p.evalHeight_steps, by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.no_adj_up.imp fun _ _ h ↦ by simpa [and_comm] using h⟩
  invFun q := ⟨q.steps.reverse.map AirPocketStep.toRtl, by simp [q.length_steps],
    RtlAirPocketStep.evalHeight_eq_some_iff_reverse.mpr (by
      rw [← List.map_reverse, List.reverse_reverse, map_toLtr_toRtl]; exact q.evalHeight_steps),
    by rw [List.isChain_map, List.isChain_reverse]
       exact q.no_adj_down.imp fun _ _ h ↦ by simpa [and_comm] using h⟩
  left_inv p := by
    ext1; dsimp only; rw [← List.map_reverse, List.reverse_reverse, map_toRtl_toLtr]
  right_inv q := by
    ext1; dsimp only; rw [← List.map_reverse, List.reverse_reverse, map_toLtr_toRtl]
@[simp, grind =] theorem rtlReverseEquivZero_steps {n : ℕ} (p : RtlAirPocketDyckPath n 0) :
    (rtlReverseEquivZero n p).steps = p.steps.reverse.map RtlAirPocketStep.toLtr := rfl
@[simp, grind =] theorem rtlReverseEquivZero_symm_steps {n : ℕ} (q : AirPocketDyckPath n 0) :
    ((rtlReverseEquivZero n).symm q).steps = q.steps.reverse.map AirPocketStep.toRtl := rfl

/-- Right-to-left and left-to-right partial paths diverge for `k > 0`: `|[.up 2]| = 1`. -/
theorem card_rtlAirPocketDyckPath_one_two : Fintype.card (RtlAirPocketDyckPath 1 2) = 1 := by
  have : Unique (RtlAirPocketDyckPath 1 2) := ⟨⟨⟨[.up 2], rfl, by simp, .singleton _⟩⟩, fun p ↦ by
    ext1; obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp p.length_steps
    have hev := p.evalHeight_steps; rw [hs, RtlAirPocketStep.evalHeight_singleton] at hev
    cases s with
    | down => simp at hev
    | up m =>
      simp only [RtlAirPocketStep.nextHeight?_up, zero_add, Option.some.injEq] at hev
      have hm : m = 2 := PNat.eq hev; rw [hs, hm]; rfl⟩
  exact Fintype.card_unique

/-- By contrast with `card_rtlAirPocketDyckPath_one_two`, `AirPocketDyckPath 1 2` is empty. -/
theorem card_airPocketDyckPath_one_two : Fintype.card (AirPocketDyckPath 1 2) = 0 := by
  have : IsEmpty (AirPocketDyckPath 1 2) := isEmpty_airPocketDyckPath_of_gt (by omega)
  exact Fintype.card_eq_zero

/-! ### Right-to-left top and bottom state layers, generating series, and recursions -/

namespace RtlAirPocketDyckPath

/-- A right-to-left `RtlAirPocketDyckPath` lands in the **top layer** ($a_k$) if not ending in
`.up m`. -/
def InTopLayer {n k : ℕ} (p : RtlAirPocketDyckPath n k) : Prop :=
  ∀ m : ℕ+, p.steps.getLast? ≠ some (.up m)
theorem inTopLayer_def {n k : ℕ} (p : RtlAirPocketDyckPath n k) :
    p.InTopLayer = ∀ m : ℕ+, p.steps.getLast? ≠ some (.up m) := rfl
@[grind =] theorem inTopLayer_iff {n k : ℕ} (p : RtlAirPocketDyckPath n k) :
    p.InTopLayer ↔ ∀ m : ℕ+, p.steps.getLast? ≠ some (.up m) := Iff.rfl

/-- Computable `DecidablePred` instance for `RtlAirPocketDyckPath.InTopLayer`. -/
instance instDecidablePredInTopLayer {n k : ℕ} : DecidablePred (@InTopLayer n k) := fun p ↦
  match h : p.steps.getLast? with
  | none => isTrue (by simp [InTopLayer, h]) | some .down => isTrue (by simp [InTopLayer, h])
  | some (.up m) => isFalse (fun hp ↦ hp m h)

private def prevHeight {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) : ℕ :=
  (RtlAirPocketStep.evalHeight 0 q.steps.dropLast).getD 0
private def lastStep {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) : RtlAirPocketStep :=
  q.steps.getLast (List.ne_nil_of_length_pos (by simp [q.length_steps]))
private lemma steps_eq_snoc {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) :
    q.steps = q.steps.dropLast ++ [q.lastStep] := (List.dropLast_append_getLast _).symm
private lemma getLast?_eq_lastStep {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) :
    q.steps.getLast? = some q.lastStep := List.getLast?_eq_some_getLast _
private def initPath {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) :
    RtlAirPocketDyckPath n q.prevHeight :=
  ⟨q.steps.dropLast, by simp [q.length_steps],
    (RtlAirPocketStep.evalHeight_snoc_inv (by rw [← q.steps_eq_snoc]; exact q.evalHeight_steps)).1,
    q.no_adj_up.dropLast⟩
private lemma nextHeight?_lastStep {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k) :
    q.lastStep.nextHeight? q.prevHeight = some k :=
  (RtlAirPocketStep.evalHeight_snoc_inv (by rw [← q.steps_eq_snoc]; exact q.evalHeight_steps)).2
private lemma inTopLayer_initPath {n k : ℕ} (q : RtlAirPocketDyckPath (n + 1) k)
    (hu : q.lastStep.isUp = true) : q.initPath.InTopLayer := by
  intro m hm; have hch := q.no_adj_up; rw [q.steps_eq_snoc, List.isChain_append] at hch
  exact hch.2.2 (.up m) hm q.lastStep (by simp) ⟨rfl, hu⟩
private def snoc {n j k : ℕ} (p : RtlAirPocketDyckPath n j) (s : RtlAirPocketStep)
    (hs : s.nextHeight? j = some k) (hu : s.isUp = true → p.InTopLayer) :
    RtlAirPocketDyckPath (n + 1) k :=
  ⟨p.steps ++ [s], by simp [p.length_steps], by
    rw [RtlAirPocketStep.evalHeight_append, p.evalHeight_steps]; simpa using hs,
    List.isChain_append.mpr ⟨p.no_adj_up, .singleton _, fun x hx y hy ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      rintro ⟨hxu, hyu⟩; cases x with | down => simp at hxu | up m' => exact hu hyu m' hx⟩⟩

end RtlAirPocketDyckPath

/-- Number of length-`n` right-to-left top-layer air-pocket paths ending at height `k`. -/
def rtlTopCount (n k : ℕ) : ℕ := Fintype.card {p : RtlAirPocketDyckPath n k // p.InTopLayer}
theorem rtlTopCount_def (n k : ℕ) :
    rtlTopCount n k = Fintype.card {p : RtlAirPocketDyckPath n k // p.InTopLayer} := rfl

/-- Number of non-empty length-`n` right-to-left partial air-pocket paths ending at height `k`. -/
def rtlBottomCount (n k : ℕ) : ℕ := if n = 0 then 0 else Fintype.card (RtlAirPocketDyckPath n k)
theorem rtlBottomCount_def (n k : ℕ) :
    rtlBottomCount n k = if n = 0 then 0 else Fintype.card (RtlAirPocketDyckPath n k) := rfl
@[simp, grind =] theorem rtlBottomCount_zero (k : ℕ) : rtlBottomCount 0 k = 0 := rfl
theorem rtlBottomCount_succ (n k : ℕ) :
    rtlBottomCount (n + 1) k = Fintype.card (RtlAirPocketDyckPath (n + 1) k) := rfl

/-- Total number of length-`n` right-to-left partial air-pocket paths ending at height `k`. -/
def rtlPartialCount (n k : ℕ) : ℕ := Fintype.card (RtlAirPocketDyckPath n k)
theorem rtlPartialCount_def (n k : ℕ) :
    rtlPartialCount n k = Fintype.card (RtlAirPocketDyckPath n k) := rfl

/-- Generating power series $a_k(z)$ over `R` for right-to-left top-layer states. -/
noncomputable def rtlTopSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rtlTopCount n k : R)
theorem rtlTopSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rtlTopSeries R k = PowerSeries.mk fun n ↦ (rtlTopCount n k : R) := rfl
@[simp, grind =] theorem coeff_rtlTopSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (rtlTopSeries R k) = (rtlTopCount n k : R) := PowerSeries.coeff_mk n _

/-- Generating power series $b_k(z)$ over `R` for right-to-left bottom-layer states. -/
noncomputable def rtlBottomSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rtlBottomCount n k : R)
theorem rtlBottomSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rtlBottomSeries R k = PowerSeries.mk fun n ↦ (rtlBottomCount n k : R) := rfl
@[simp, grind =] theorem coeff_rtlBottomSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (rtlBottomSeries R k) = (rtlBottomCount n k : R) := PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_rtlBottomSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (rtlBottomSeries R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rtlBottomSeries]; simp

/-- Generating power series over `R` for all right-to-left partial paths ending at height `k`. -/
noncomputable def rtlPartialAirPocketSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rtlPartialCount n k : R)
theorem rtlPartialAirPocketSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rtlPartialAirPocketSeries R k = PowerSeries.mk fun n ↦ (rtlPartialCount n k : R) := rfl
@[simp, grind =] theorem coeff_rtlPartialAirPocketSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (rtlPartialAirPocketSeries R k) = (rtlPartialCount n k : R) :=
  PowerSeries.coeff_mk n _

private lemma rtlPartialCount_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : rtlPartialCount 0 k = 0 := by
  rw [rtlPartialCount_def]
  have : IsEmpty (RtlAirPocketDyckPath 0 k) := ⟨fun p ↦ by
    have hev := p.evalHeight_steps
    rw [List.eq_nil_of_length_eq_zero p.length_steps, RtlAirPocketStep.evalHeight_nil,
      Option.some.injEq] at hev; omega⟩
  exact Fintype.card_eq_zero

/-- At height `0`, the right-to-left partial path generating series equals `1 + b_0(z)`. -/
theorem rtlPartialAirPocketSeries_zero (R : Type*) [Semiring R] :
    rtlPartialAirPocketSeries R 0 = 1 + rtlBottomSeries R 0 := by
  ext n; cases n with
  | zero =>
    have h0 : rtlPartialCount 0 0 = 1 := by
      rw [rtlPartialCount_def, Fintype.card_congr (rtlReverseEquivZero 0)]
      exact Fintype.card_unique
    rw [coeff_rtlPartialAirPocketSeries, h0, Nat.cast_one, map_add,
      PowerSeries.coeff_zero_one, coeff_rtlBottomSeries, rtlBottomCount_zero,
      Nat.cast_zero, add_zero]
  | succ n =>
    rw [coeff_rtlPartialAirPocketSeries, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_rtlBottomSeries,
      rtlPartialCount_def, rtlBottomCount_succ]

/-- For `1 ≤ k`, `rtlPartialAirPocketSeries R k = rtlBottomSeries R k`. -/
theorem rtlPartialAirPocketSeries_of_pos (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    rtlPartialAirPocketSeries R k = rtlBottomSeries R k := by
  ext n; cases n with
  | zero =>
    rw [coeff_rtlPartialAirPocketSeries, rtlPartialCount_zero_of_pos hk,
      coeff_rtlBottomSeries, rtlBottomCount_zero]
  | succ n =>
    rw [coeff_rtlPartialAirPocketSeries, coeff_rtlBottomSeries, rtlPartialCount_def,
      rtlBottomCount_succ]

private def rtlTopSuccEquiv (n k : ℕ) :
    {p : RtlAirPocketDyckPath (n + 1) k // p.InTopLayer} ≃ RtlAirPocketDyckPath n (k + 1) where
  toFun := fun ⟨q, hq⟩ ↦ ⟨q.steps.dropLast, by simp [q.length_steps], by
    have hdn : q.lastStep = .down := by
      cases hs : q.lastStep with
      | down => rfl
      | up m => exact False.elim (hq m (q.getLast?_eq_lastStep.trans (congrArg some hs)))
    have hpv : q.prevHeight = k + 1 := by
      have h := q.nextHeight?_lastStep; rw [hdn, RtlAirPocketStep.nextHeight?_down] at h
      split_ifs at h; simp only [Option.some.injEq] at h; omega
    exact q.initPath.evalHeight_steps.trans (congrArg some hpv), q.no_adj_up.dropLast⟩
  invFun p := ⟨p.snoc .down (by simp) (by simp),
    by simp [RtlAirPocketDyckPath.InTopLayer, RtlAirPocketDyckPath.snoc]⟩
  left_inv := fun ⟨q, hq⟩ ↦ by
    have hdn : q.lastStep = .down := by
      cases hs : q.lastStep with
      | down => rfl
      | up m => exact False.elim (hq m (q.getLast?_eq_lastStep.trans (congrArg some hs)))
    apply Subtype.ext; ext1; dsimp only [RtlAirPocketDyckPath.snoc]; rw [← hdn, ← q.steps_eq_snoc]
  right_inv _ := RtlAirPocketDyckPath.ext List.dropLast_concat

private lemma rtlTopCount_zero (k : ℕ) : rtlTopCount 0 k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; rw [rtlTopCount_def]
    have : Unique {p : RtlAirPocketDyckPath 0 0 // p.InTopLayer} :=
      ⟨⟨⟨⟨[], rfl, rfl, .nil⟩, by simp [RtlAirPocketDyckPath.InTopLayer]⟩⟩, fun ⟨p, _⟩ ↦
        Subtype.ext (RtlAirPocketDyckPath.ext (List.eq_nil_of_length_eq_zero p.length_steps))⟩
    exact Fintype.card_unique
  · rw [rtlTopCount_def]
    have : IsEmpty {p : RtlAirPocketDyckPath 0 k // p.InTopLayer} := ⟨fun ⟨p, _⟩ ↦ by
      have hev := p.evalHeight_steps
      rw [List.eq_nil_of_length_eq_zero p.length_steps, RtlAirPocketStep.evalHeight_nil,
        Option.some.injEq] at hev; exact hk hev.symm⟩
    exact Fintype.card_eq_zero

private lemma rtlTopCount_succ (n k : ℕ) : rtlTopCount (n + 1) k = rtlBottomCount n (k + 1) := by
  rw [rtlTopCount_def, Fintype.card_congr (rtlTopSuccEquiv n k)]
  cases n with
  | zero => exact (rtlPartialCount_zero_of_pos k.succ_pos).trans (rtlBottomCount_zero _).symm
  | succ _ => rfl

/-- Top-layer recursion $a_k(z) = [k = 0] + z b_{k+1}(z)$ for the right-to-left model. -/
theorem rtlTopSeries_eq (R : Type*) [Semiring R] (k : ℕ) :
    rtlTopSeries R k = (if k = 0 then 1 else 0) + PowerSeries.X * rtlBottomSeries R (k + 1) := by
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]
  ext n; cases n with
  | zero =>
    rw [coeff_rtlTopSeries, rtlTopCount_zero, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.X * _), map_mul, hX0, zero_mul,
      add_zero]
    split_ifs with hk <;> simp
  | succ n =>
    rw [coeff_rtlTopSeries, rtlTopCount_succ, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_rtlBottomSeries]
    split_ifs with hk <;> simp

private lemma sigma_rtl_fin_ext {n k : ℕ}
    {x y : (j : Fin k) × {p : RtlAirPocketDyckPath n j.val // p.InTopLayer}}
    (hj : x.1.val = y.1.val) (hs : x.2.1.steps = y.2.1.steps) : x = y := by
  rcases x with ⟨⟨j₁, _⟩, ⟨p₁, _⟩⟩; rcases y with ⟨⟨j₂, _⟩, ⟨p₂, _⟩⟩
  dsimp only at hj hs; subst hj; cases RtlAirPocketDyckPath.ext hs; rfl

private def rtlNotTopSuccEquiv (n k : ℕ) :
    {q : RtlAirPocketDyckPath (n + 1) k // ¬ q.InTopLayer} ≃
      (j : Fin k) × {p : RtlAirPocketDyckPath n j.val // p.InTopLayer} where
  toFun := fun ⟨q, hnq⟩ ↦
    have hsu : ∃ m : ℕ+, q.lastStep = .up m := by
      rw [RtlAirPocketDyckPath.inTopLayer_iff, not_forall] at hnq; rcases hnq with ⟨m, hm⟩
      exact ⟨m, Option.some.inj (q.getLast?_eq_lastStep.symm.trans (not_ne_iff.mp hm))⟩
    have hj_lt : q.prevHeight < k := by
      have hnx := q.nextHeight?_lastStep; rcases hsu with ⟨m, hm⟩
      rw [hm, RtlAirPocketStep.nextHeight?_up, Option.some.injEq] at hnx; have := m.pos; omega
    ⟨⟨q.prevHeight, hj_lt⟩,
      ⟨q.initPath, q.inTopLayer_initPath (by rcases hsu with ⟨m, hm⟩; simp [hm])⟩⟩
  invFun := fun ⟨⟨j, hj⟩, ⟨p, hp⟩⟩ ↦
    let m : ℕ+ := ⟨k - j, by omega⟩
    ⟨p.snoc (.up m) (by simp only [RtlAirPocketStep.nextHeight?_up, Option.some.injEq]
                        change j + (k - j) = k; omega) (fun _ ↦ hp),
      fun htop ↦ htop m (by simp [RtlAirPocketDyckPath.snoc])⟩
  left_inv := fun ⟨q, hnq⟩ ↦ by
    apply Subtype.ext; ext1; dsimp only [RtlAirPocketDyckPath.snoc, RtlAirPocketDyckPath.initPath]
    rw [RtlAirPocketDyckPath.inTopLayer_iff, not_forall] at hnq; rcases hnq with ⟨m, hm⟩
    have hlast := Option.some.inj (q.getLast?_eq_lastStep.symm.trans (not_ne_iff.mp hm))
    have hnx := q.nextHeight?_lastStep
    rw [hlast, RtlAirPocketStep.nextHeight?_up, Option.some.injEq] at hnx
    have hm_val : k - q.prevHeight = (m : ℕ) := by omega
    have hm_eq : (⟨k - q.prevHeight, by rw [hm_val]; exact m.pos⟩ : ℕ+) = m := Subtype.ext hm_val
    rw [hm_eq, ← hlast, ← q.steps_eq_snoc]
  right_inv := fun ⟨⟨j, _⟩, ⟨p, _⟩⟩ ↦ by
    apply sigma_rtl_fin_ext <;> dsimp only [RtlAirPocketDyckPath.prevHeight,
      RtlAirPocketDyckPath.initPath, RtlAirPocketDyckPath.snoc]
    · rw [List.dropLast_concat, p.evalHeight_steps]; rfl
    · exact List.dropLast_concat

private lemma rtlBottomCount_succ_eq (n k : ℕ) :
    rtlBottomCount (n + 1) k =
      rtlBottomCount n (k + 1) + ∑ j ∈ Finset.range k, rtlTopCount n j := by
  have hcard : Fintype.card (RtlAirPocketDyckPath (n + 1) k) =
      rtlTopCount (n + 1) k +
        Fintype.card {p : RtlAirPocketDyckPath (n + 1) k // ¬ p.InTopLayer} := by
    rw [rtlTopCount_def, ← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _).symm
  rw [rtlBottomCount_succ, hcard, rtlTopCount_succ, Fintype.card_congr (rtlNotTopSuccEquiv n k),
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]; rfl

/-- Bottom-layer recursion $b_k(z) = z b_{k+1}(z) + z \sum_{0 \le j < k} a_j(z)$ for the
right-to-left model. -/
theorem rtlBottomSeries_eq (R : Type*) [Semiring R] (k : ℕ) :
    rtlBottomSeries R k =
      PowerSeries.X * rtlBottomSeries R (k + 1) +
        PowerSeries.X * ∑ j ∈ Finset.range k, rtlTopSeries R j := by
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]
  ext n; cases n with
  | zero =>
    rw [coeff_rtlBottomSeries, rtlBottomCount_zero, Nat.cast_zero, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, hX0, zero_mul, zero_mul, add_zero]
  | succ n =>
    rw [coeff_rtlBottomSeries, rtlBottomCount_succ_eq, Nat.cast_add, Nat.cast_sum, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_rtlBottomSeries, map_sum]
    simp only [coeff_rtlTopSeries]

/-- Every positive height `k ≥ 1` is reached in `1` step in a unique way (`[z^1] b_k(z) = 1`). -/
theorem coeff_one_rtlBottomSeries_of_pos (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff 1 (rtlBottomSeries R k) = 1 := by
  have h1 : rtlBottomCount 1 k = 1 := by
    rw [rtlBottomCount_succ_eq, rtlBottomCount_zero, zero_add]
    have hsum : ∑ j ∈ Finset.range k, rtlTopCount 0 j =
        ∑ j ∈ Finset.range k, if j = 0 then 1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ rtlTopCount_zero j
    rw [hsum, Finset.sum_ite_eq']; simp [Finset.mem_range.mpr hk]
  rw [coeff_rtlBottomSeries, h1, Nat.cast_one]

/-- Every height `k ≥ 0` is reached in `2` steps in a unique way (`[z^2] b_k(z) = 1`). -/
theorem coeff_two_rtlBottomSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff 2 (rtlBottomSeries R k) = 1 := by
  have h1 : rtlBottomCount 1 (k + 1) = 1 := by
    simpa using coeff_one_rtlBottomSeries_of_pos ℕ k.succ_pos
  have h2 : rtlBottomCount 2 k = 1 := by
    rw [rtlBottomCount_succ_eq, h1]
    have h0 : ∑ j ∈ Finset.range k, rtlTopCount 1 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [rtlTopCount_succ, rtlBottomCount_zero]
    omega
  rw [coeff_rtlBottomSeries, h2, Nat.cast_one]

end Papers.arxiv_2202_10205
