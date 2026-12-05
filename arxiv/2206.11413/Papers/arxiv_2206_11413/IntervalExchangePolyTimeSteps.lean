module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.PartialIETAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Encodings and Single-Step Polynomial-Time Certificates for Iterated IETs

This module defines canonical binary encodings (`Turing.MultiTapeTM.encNat`, `encPair`, `encList`)
for integer interval exchange bands, move frames, advance states, and queries, and proves
multi-tape Turing-machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`)
for the single-step forward and unwind transitions used by `IntervalExchangePolyTime` to establish
`completeIETIterate_polyTime` and `solvePartialIET_polyTime` (**Lemma 2**, `lem:partial-alg`).

## Main definitions

* `Papers.arxiv_2206_11413.encBand`, `encWeightedBand`, `encMoveFrame`, `encAdvanceState`,
  `encPartialIET`, `encCompleteIET`: canonical binary encodings via `Turing.MultiTapeTM`.
* `Papers.arxiv_2206_11413.CompleteIETQuery`, `PartialIETQuery`: query structures bundling
  valid inputs `(μ, x, K)` and `(f, x)` with `x < rangeLen`, together with `encCompleteIETQuery`
  and `encPartialIETQuery`.

## Main results

* `Papers.arxiv_2206_11413.ietForwardStep_polyTime`: multi-tape TM polynomial-time computability
  of a single forward reduction step `ietForwardStep`.
* `Papers.arxiv_2206_11413.ietUnwindStep_polyTime`: multi-tape TM polynomial-time computability
  of a single stack-unwinding step `ietUnwindStep`.
-/

namespace Papers.arxiv_2206_11413

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Binary Encodings for IET Data Structures -/

/-- Binary encoding of a `Band` as `((srcStart, tgtStart), len)`. -/
def encBand : Band ↪ List Bool :=
  ⟨fun b => encPair (encPair encNat encNat) encNat ((b.srcStart, b.tgtStart), b.len), by
    intro b₁ b₂ h
    have h1 := (encPair (encPair encNat encNat) encNat).injective h
    rcases b₁ with ⟨s1, t1, l1⟩; rcases b₂ with ⟨s2, t2, l2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

/-- Binary encoding of a `WeightedBand` as `((srcStart, tgtStart), (len, weight))`. -/
def encWeightedBand : WeightedBand ↪ List Bool :=
  ⟨fun b => encPair (encPair encNat encNat) (encPair encNat encNat)
      ((b.srcStart, b.tgtStart), (b.len, b.weight)), by
    intro b₁ b₂ h
    have h1 := (encPair (encPair encNat encNat) (encPair encNat encNat)).injective h
    rcases b₁ with ⟨s1, t1, l1, w1⟩; rcases b₂ with ⟨s2, t2, l2, w2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl⟩

/-- Tuple representation of a `MoveFrame` with uniform binary fields. -/
@[expose] def moveFrameToTuple :
    MoveFrame → ((Bool × Bool) × List WeightedBand) × ((ℕ × ℕ) × (ℕ × ℕ))
  | .move1 bands R wA => (((false, false), bands), ((R, wA), (0, 0)))
  | .move2 cut S q wB => (((false, true), []), ((cut, S), (q, wB)))
  | .move3 bands => (((true, false), bands), ((0, 0), (0, 0)))

theorem moveFrameToTuple_move1 (bands : List WeightedBand) (R wA : ℕ) :
    moveFrameToTuple (.move1 bands R wA) = (((false, false), bands), ((R, wA), (0, 0))) := rfl

theorem moveFrameToTuple_move2 (cut S q wB : ℕ) :
    moveFrameToTuple (.move2 cut S q wB) = (((false, true), []), ((cut, S), (q, wB))) := rfl

theorem moveFrameToTuple_move3 (bands : List WeightedBand) :
    moveFrameToTuple (.move3 bands) = (((true, false), bands), ((0, 0), (0, 0))) := rfl

private theorem moveFrameToTuple_injective : Function.Injective moveFrameToTuple := by
  intro f₁ f₂ h
  cases f₁ <;> cases f₂ <;>
    simp only [moveFrameToTuple, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  · subst h; rfl

/-- Binary encoding of a `MoveFrame` via `moveFrameToTuple`. -/
def encMoveFrame : MoveFrame ↪ List Bool :=
  ⟨fun fr =>
    encPair (encPair (encPair encBool encBool) (encList encWeightedBand))
      (encPair (encPair encNat encNat) (encPair encNat encNat)) (moveFrameToTuple fr), by
    intro f₁ f₂ h
    exact moveFrameToTuple_injective ((encPair _ _).injective h)⟩

/-- Binary encoding of an `AdvanceState`. -/
def encAdvanceState : AdvanceState ↪ List Bool :=
  ⟨fun st =>
    encPair (encPair (encList encWeightedBand) (encList encMoveFrame))
      (encPair (encPair encNat encNat) (encPair encNat encBool))
      ((st.bands, st.stack), ((st.rangeLen, st.pos), (st.budget, st.done))), by
    intro s₁ s₂ h
    have h1 := (encPair _ _).injective h
    rcases s₁ with ⟨b1, r1, p1, k1, d1, t1⟩
    rcases s₂ with ⟨b2, r2, p2, k2, d2, t2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩; rfl⟩

/-- Binary encoding of a `PartialIET` as `(rangeLen, bands)`. -/
def encPartialIET : PartialIET ↪ List Bool :=
  ⟨fun f => encPair encNat (encList encBand) (f.rangeLen, f.bands), by
    intro f₁ f₂ h
    have h1 := (encPair encNat (encList encBand)).injective h
    rcases f₁ with ⟨r1, b1, _, _, _, _, _⟩
    rcases f₂ with ⟨r2, b2, _, _, _, _, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl⟩

/-- Binary encoding of a `CompleteIET` as `(rangeLen, bands)`. -/
def encCompleteIET : CompleteIET ↪ List Bool :=
  ⟨fun μ => encPair encNat (encList encBand) (μ.rangeLen, μ.bands), by
    intro μ₁ μ₂ h
    have h1 := (encPair encNat (encList encBand)).injective h
    rcases μ₁ with ⟨⟨r1, b1, _, _, _, _, _⟩, _, _⟩
    rcases μ₂ with ⟨⟨r2, b2, _, _, _, _, _⟩, _, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl⟩

/-- A valid query `((μ, x), K)` to `completeIETIterate` with `x < μ.rangeLen`. -/
structure CompleteIETQuery where
  /-- The complete integer interval exchange transformation. -/
  iet : CompleteIET
  /-- Initial position `x < iet.rangeLen`. -/
  start : ℕ
  /-- Number of iterations `K`. -/
  steps : ℕ
  /-- Proof that `start` lies inside `[0, iet.rangeLen)`. -/
  start_lt : start < iet.rangeLen

/-- Binary encoding of a `CompleteIETQuery` as `((iet, start), steps)`. -/
def encCompleteIETQuery : CompleteIETQuery ↪ List Bool :=
  ⟨fun q => encPair (encPair encCompleteIET encNat) encNat ((q.iet, q.start), q.steps), by
    intro q₁ q₂ h
    have h1 := (encPair (encPair encCompleteIET encNat) encNat).injective h
    rcases q₁ with ⟨i1, x1, k1, _⟩
    rcases q₂ with ⟨i2, x2, k2, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

/-- A valid query `(f, x)` to `solvePartialIET` with `x < f.rangeLen`. -/
structure PartialIETQuery where
  /-- The partial integer interval exchange transformation. -/
  iet : PartialIET
  /-- Initial position `x < iet.rangeLen`. -/
  start : ℕ
  /-- Proof that `start` lies inside `[0, iet.rangeLen)`. -/
  start_lt : start < iet.rangeLen

/-- Binary encoding of a `PartialIETQuery` as `(iet, start)`. -/
def encPartialIETQuery : PartialIETQuery ↪ List Bool :=
  ⟨fun q => encPair encPartialIET encNat (q.iet, q.start), by
    intro q₁ q₂ h
    have h1 := (encPair encPartialIET encNat).injective h
    rcases q₁ with ⟨i1, x1, _⟩
    rcases q₂ with ⟨i2, x2, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl⟩

theorem encBand_apply (b : Band) :
    encBand b = encPair (encPair encNat encNat) encNat ((b.srcStart, b.tgtStart), b.len) := by
  rfl

theorem encWeightedBand_apply (b : WeightedBand) :
    encWeightedBand b = encPair (encPair encNat encNat) (encPair encNat encNat)
      ((b.srcStart, b.tgtStart), (b.len, b.weight)) := by rfl

theorem encMoveFrame_apply (fr : MoveFrame) :
    encMoveFrame fr = encPair (encPair (encPair encBool encBool) (encList encWeightedBand))
      (encPair (encPair encNat encNat) (encPair encNat encNat)) (moveFrameToTuple fr) := by rfl

theorem encAdvanceState_apply (st : AdvanceState) :
    encAdvanceState st = encPair (encPair (encList encWeightedBand) (encList encMoveFrame))
      (encPair (encPair encNat encNat) (encPair encNat encBool))
      ((st.bands, st.stack), ((st.rangeLen, st.pos), (st.budget, st.done))) := by rfl

theorem encPartialIET_apply (f : PartialIET) :
    encPartialIET f = encPair encNat (encList encBand) (f.rangeLen, f.bands) := by rfl

theorem encCompleteIET_apply (μ : CompleteIET) :
    encCompleteIET μ = encPair encNat (encList encBand) (μ.rangeLen, μ.bands) := by rfl

theorem encCompleteIETQuery_apply (q : CompleteIETQuery) :
    encCompleteIETQuery q = encPair (encPair encCompleteIET encNat) encNat
      ((q.iet, q.start), q.steps) := by rfl

theorem encPartialIETQuery_apply (q : PartialIETQuery) :
    encPartialIETQuery q = encPair encPartialIET encNat (q.iet, q.start) := by rfl

/-! ### Reusable Polynomial-Time Combinators -/

theorem binary_le' {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => decide (l a ≤ r a)) input encBool := by
  have hlt := binary_lt' hr hl
  have hnot := bool_not.comp hlt
  have heq : (fun a => decide (l a ≤ r a)) = Bool.not ∘ (fun a => decide (r a < l a)) := by
    funext a
    simp only [Function.comp_def]
    by_cases h : r a < l a
    · have h' : ¬ (l a ≤ r a) := by omega
      simp [h, h']
    · have h' : l a ≤ r a := by omega
      simp [h, h']
  rw [heq]; exact hnot

theorem binary_mul' {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => l a * r a) input encNat :=
  binary_mul.comp (hl.prod hr)

theorem listLength_unary {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (List.length (α := α)) (encList encA) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × α => p.1 + 1)
      (encPair encUnary encA) encUnary :=
    unary_succ.comp (fst encUnary encA)
  have hfold := foldl_of_bounded_growth (encIn := encList encA) (encA := encA) (encB := encUnary)
    (list := fun l => l) (init := fun _ => 0) (step := fun n _ => n + 1)
    id' (const 0) hstep (growth := 1) (fun n _ => by simp [encUnary_apply])
  have heq : (fun l : List α => l.foldl (fun n _ => n + 1) 0) = List.length := by
    funext l
    have haux : ∀ (acc : ℕ) (xs : List α), xs.foldl (fun n _ => n + 1) acc = acc + xs.length := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    have h0 := haux 0 l
    omega
  rwa [heq] at hfold

private theorem encBand_unpack :
    ComputableInPolyTime (fun b : Band => ((b.srcStart, b.tgtStart), b.len))
      encBand (encPair (encPair encNat encNat) encNat) :=
  .of_eq fun _ => rfl

theorem encBand_mk {α : Type} {encIn : α ↪ List Bool} {s t l : α → ℕ}
    (hs : ComputableInPolyTime s encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun a => Band.mk (s a) (t a) (l a)) encIn encBand :=
  of_enc_eq ((hs.prod ht).prod hl) (fun _ => rfl)

theorem encBand_srcStart : ComputableInPolyTime Band.srcStart encBand encNat :=
  ((fst encNat encNat).comp (fst (encPair encNat encNat) encNat)).comp encBand_unpack

theorem encBand_tgtStart : ComputableInPolyTime Band.tgtStart encBand encNat :=
  ((snd encNat encNat).comp (fst (encPair encNat encNat) encNat)).comp encBand_unpack

theorem encBand_len : ComputableInPolyTime Band.len encBand encNat :=
  (snd (encPair encNat encNat) encNat).comp encBand_unpack

private theorem encWB_unpack :
    ComputableInPolyTime (fun b : WeightedBand => ((b.srcStart, b.tgtStart), (b.len, b.weight)))
      encWeightedBand (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
  .of_eq fun _ => rfl

theorem encWeightedBand_mk {α : Type} {encIn : α ↪ List Bool} {s t l w : α → ℕ}
    (hs : ComputableInPolyTime s encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hl : ComputableInPolyTime l encIn encNat) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => WeightedBand.mk (s a) (t a) (l a) (w a)) encIn encWeightedBand :=
  of_enc_eq ((hs.prod ht).prod (hl.prod hw)) (fun _ => rfl)

theorem encWB_srcStart : ComputableInPolyTime WeightedBand.srcStart encWeightedBand encNat :=
  ((fst encNat encNat).comp (fst (encPair encNat encNat) (encPair encNat encNat))).comp
    encWB_unpack

theorem encWB_tgtStart : ComputableInPolyTime WeightedBand.tgtStart encWeightedBand encNat :=
  ((snd encNat encNat).comp (fst (encPair encNat encNat) (encPair encNat encNat))).comp
    encWB_unpack

theorem encWB_len : ComputableInPolyTime WeightedBand.len encWeightedBand encNat :=
  ((fst encNat encNat).comp (snd (encPair encNat encNat) (encPair encNat encNat))).comp
    encWB_unpack

theorem encWB_weight : ComputableInPolyTime WeightedBand.weight encWeightedBand encNat :=
  ((snd encNat encNat).comp (snd (encPair encNat encNat) (encPair encNat encNat))).comp
    encWB_unpack

theorem band_toWeighted_polyTime :
    ComputableInPolyTime Band.toWeighted encBand encWeightedBand :=
  encWeightedBand_mk encBand_srcStart encBand_tgtStart encBand_len (const 1)

theorem moveFrame_move1_polyTime {α : Type} {encIn : α ↪ List Bool}
    {bs : α → List WeightedBand} {r w : α → ℕ}
    (hbs : ComputableInPolyTime bs encIn (encList encWeightedBand))
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => MoveFrame.move1 (bs a) (r a) (w a)) encIn encMoveFrame :=
  of_enc_eq ((((const (false, false)).prod hbs).prod ((hr.prod hw).prod (const (0, 0)))))
    (fun _ => rfl)

theorem moveFrame_move2_polyTime {α : Type} {encIn : α ↪ List Bool}
    {c s q w : α → ℕ}
    (hc : ComputableInPolyTime c encIn encNat) (hs : ComputableInPolyTime s encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => MoveFrame.move2 (c a) (s a) (q a) (w a)) encIn encMoveFrame :=
  of_enc_eq ((((const (false, true)).prod (const ([] : List WeightedBand))).prod
    ((hc.prod hs).prod (hq.prod hw)))) (fun _ => rfl)

theorem moveFrame_move3_polyTime {α : Type} {encIn : α ↪ List Bool}
    {bs : α → List WeightedBand}
    (hbs : ComputableInPolyTime bs encIn (encList encWeightedBand)) :
    ComputableInPolyTime (fun a => MoveFrame.move3 (bs a)) encIn encMoveFrame :=
  of_enc_eq ((((const (true, false)).prod hbs).prod
    ((const (0, 0)).prod (const (0, 0))))) (fun _ => rfl)

theorem moveFrameToTuple_polyTime :
    ComputableInPolyTime moveFrameToTuple encMoveFrame
      (encPair (encPair (encPair encBool encBool) (encList encWeightedBand))
        (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
  id'.of_enc_eq (fun _ => rfl)

theorem advState_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {bs : α → List WeightedBand} {rl pos bud : α → ℕ} {dn : α → Bool} {stk : α → List MoveFrame}
    (hbs : ComputableInPolyTime bs encIn (encList encWeightedBand))
    (hrl : ComputableInPolyTime rl encIn encNat) (hpos : ComputableInPolyTime pos encIn encNat)
    (hbud : ComputableInPolyTime bud encIn encNat) (hdn : ComputableInPolyTime dn encIn encBool)
    (hstk : ComputableInPolyTime stk encIn (encList encMoveFrame)) :
    ComputableInPolyTime
      (fun a => AdvanceState.mk (bs a) (rl a) (pos a) (bud a) (dn a) (stk a))
      encIn encAdvanceState :=
  of_enc_eq ((hbs.prod hstk).prod ((hrl.prod hpos).prod (hbud.prod hdn))) (fun _ => rfl)

private theorem encAdvState_unpack :
    ComputableInPolyTime
      (fun st : AdvanceState =>
        ((st.bands, st.stack), ((st.rangeLen, st.pos), (st.budget, st.done))))
      encAdvanceState
      (encPair (encPair (encList encWeightedBand) (encList encMoveFrame))
        (encPair (encPair encNat encNat) (encPair encNat encBool))) :=
  .of_eq fun _ => rfl

theorem advState_bands_polyTime :
    ComputableInPolyTime AdvanceState.bands encAdvanceState (encList encWeightedBand) :=
  ((fst (encList encWeightedBand) (encList encMoveFrame)).comp
    (fst _ _)).comp encAdvState_unpack

theorem advState_stack_polyTime :
    ComputableInPolyTime AdvanceState.stack encAdvanceState (encList encMoveFrame) :=
  ((snd (encList encWeightedBand) (encList encMoveFrame)).comp
    (fst _ _)).comp encAdvState_unpack

theorem advState_rangeLen_polyTime :
    ComputableInPolyTime AdvanceState.rangeLen encAdvanceState encNat :=
  ((fst encNat encNat).comp ((fst (encPair encNat encNat) (encPair encNat encBool)).comp
    (snd _ _))).comp encAdvState_unpack

theorem advState_pos_polyTime :
    ComputableInPolyTime AdvanceState.pos encAdvanceState encNat :=
  ((snd encNat encNat).comp ((fst (encPair encNat encNat) (encPair encNat encBool)).comp
    (snd _ _))).comp encAdvState_unpack

theorem advState_budget_polyTime :
    ComputableInPolyTime AdvanceState.budget encAdvanceState encNat :=
  ((fst encNat encBool).comp ((snd (encPair encNat encNat) (encPair encNat encBool)).comp
    (snd _ _))).comp encAdvState_unpack

theorem advState_done_polyTime :
    ComputableInPolyTime AdvanceState.done encAdvanceState encBool :=
  ((snd encNat encBool).comp ((snd (encPair encNat encNat) (encPair encNat encBool)).comp
    (snd _ _))).comp encAdvState_unpack

/-! ### Polynomial-Time Forward Step and Unwind Step -/

private theorem findRightSrc_eq_find? (M : ℕ) (bands : List WeightedBand) :
    findRightSrc M bands = bands.find? (fun b => decide (b.srcStart + b.len = M)) := by
  induction bands with
  | nil => rfl
  | cons b bs ih =>
    simp only [findRightSrc_cons, List.find?_cons]
    by_cases h : b.srcStart + b.len = M <;> simp [h, ih]

private theorem findRightTgt_eq_find? (M : ℕ) (bands : List WeightedBand) :
    findRightTgt M bands = bands.find? (fun b => decide (b.tgtStart + b.len = M)) := by
  induction bands with
  | nil => rfl
  | cons b bs ih =>
    simp only [findRightTgt_cons, List.find?_cons]
    by_cases h : b.tgtStart + b.len = M <;> simp [h, ih]

private theorem weightedStep_eq_find? (bands : List WeightedBand) (x : ℕ) :
    weightedStep bands x =
      match bands.find? (fun b => decide (b.srcStart ≤ x ∧ x < b.srcStart + b.len)) with
      | some b => (x - b.srcStart + b.tgtStart, b.weight)
      | none => (x, 1) := by
  induction bands with
  | nil => rfl
  | cons b bs ih =>
    simp only [weightedStep_cons, List.find?_cons]
    by_cases h : b.srcStart ≤ x ∧ x < b.srcStart + b.len <;> simp [h, ih]

private theorem findRightSrc_polyTime :
    ComputableInPolyTime (fun p : ℕ × List WeightedBand => findRightSrc p.1 p.2)
      (encPair encNat (encList encWeightedBand)) (encOption encWeightedBand) := by
  have heq : (fun p : ℕ × List WeightedBand => findRightSrc p.1 p.2) =
      fun p => p.2.find? (fun b => decide (b.srcStart + b.len = p.1)) := by
    funext ⟨M, bs⟩; exact findRightSrc_eq_find? M bs
  rw [heq]
  refine findWithInput (snd _ _) ?_
  exact decide_eq'
    (binary_add' (encWB_srcStart.comp (snd _ _)) (encWB_len.comp (snd _ _)))
    ((fst _ _).comp (fst _ _))

private theorem findRightTgt_polyTime :
    ComputableInPolyTime (fun p : ℕ × List WeightedBand => findRightTgt p.1 p.2)
      (encPair encNat (encList encWeightedBand)) (encOption encWeightedBand) := by
  have heq : (fun p : ℕ × List WeightedBand => findRightTgt p.1 p.2) =
      fun p => p.2.find? (fun b => decide (b.tgtStart + b.len = p.1)) := by
    funext ⟨M, bs⟩; exact findRightTgt_eq_find? M bs
  rw [heq]
  refine findWithInput (snd _ _) ?_
  exact decide_eq'
    (binary_add' (encWB_tgtStart.comp (snd _ _)) (encWB_len.comp (snd _ _)))
    ((fst _ _).comp (fst _ _))

private theorem weightedStep_polyTime :
    ComputableInPolyTime (fun p : List WeightedBand × ℕ => weightedStep p.1 p.2)
      (encPair (encList encWeightedBand) encNat) (encPair encNat encNat) := by
  have hpred : ComputableInPolyTime
      (fun p : (List WeightedBand × ℕ) × WeightedBand =>
        decide (p.2.srcStart ≤ p.1.2 ∧ p.1.2 < p.2.srcStart + p.2.len))
      (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand) encBool := by
    have hx : ComputableInPolyTime (fun p : (List WeightedBand × ℕ) × WeightedBand => p.1.2)
        (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand) encNat :=
      (snd (encList encWeightedBand) encNat).comp
        (fst (encPair (encList encWeightedBand) encNat) encWeightedBand)
    have hs : ComputableInPolyTime
        (fun p : (List WeightedBand × ℕ) × WeightedBand => p.2.srcStart)
        (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand) encNat :=
      encWB_srcStart.comp (snd (encPair (encList encWeightedBand) encNat) encWeightedBand)
    have hl : ComputableInPolyTime (fun p : (List WeightedBand × ℕ) × WeightedBand => p.2.len)
        (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand) encNat :=
      encWB_len.comp (snd (encPair (encList encWeightedBand) encNat) encWeightedBand)
    exact decide_and (binary_le' hs hx) (binary_lt' hx (binary_add' hs hl))
  have hfind : ComputableInPolyTime
      (fun p : List WeightedBand × ℕ =>
        p.1.find? (fun b => decide (b.srcStart ≤ p.2 ∧ p.2 < b.srcStart + b.len)))
      (encPair (encList encWeightedBand) encNat) (encOption encWeightedBand) :=
    findWithInput (fst (encList encWeightedBand) encNat) hpred
  have hfb : ComputableInPolyTime (fun p : List WeightedBand × ℕ => (p.2, 1))
      (encPair (encList encWeightedBand) encNat) (encPair encNat encNat) :=
    (snd (encList encWeightedBand) encNat).prod
      (const (encIn := encPair (encList encWeightedBand) encNat) (encOut := encNat) 1)
  have hbody : ComputableInPolyTime
      (fun p : (List WeightedBand × ℕ) × WeightedBand =>
        (p.1.2 - p.2.srcStart + p.2.tgtStart, p.2.weight))
      (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand)
      (encPair encNat encNat) := by
    have hx : ComputableInPolyTime (fun p : (List WeightedBand × ℕ) × WeightedBand => p.1.2)
        (encPair (encPair (encList encWeightedBand) encNat) encWeightedBand) encNat :=
      (snd (encList encWeightedBand) encNat).comp
        (fst (encPair (encList encWeightedBand) encNat) encWeightedBand)
    have hs := encWB_srcStart.comp (snd (encPair (encList encWeightedBand) encNat) encWeightedBand)
    have ht := encWB_tgtStart.comp (snd (encPair (encList encWeightedBand) encNat) encWeightedBand)
    have hw := encWB_weight.comp (snd (encPair (encList encWeightedBand) encNat) encWeightedBand)
    exact (binary_add' (binary_sub' hx hs) ht).prod hw
  have hres : ComputableInPolyTime
      (fun p : List WeightedBand × ℕ =>
        Option.elim (p.1.find? (fun b => decide (b.srcStart ≤ p.2 ∧ p.2 < b.srcStart + b.len)))
          (p.2, 1) (fun b => (p.2 - b.srcStart + b.tgtStart, b.weight)))
      (encPair (encList encWeightedBand) encNat) (encPair encNat encNat) :=
    optionElimWithInput hfind hfb hbody
  have heq : (fun p : List WeightedBand × ℕ => weightedStep p.1 p.2) =
      fun p => Option.elim
        (p.1.find? (fun b => decide (b.srcStart ≤ p.2 ∧ p.2 < b.srcStart + b.len)))
        (p.2, 1) (fun b => (p.2 - b.srcStart + b.tgtStart, b.weight)) := by
    funext ⟨bs, x⟩
    rw [weightedStep_eq_find?]
    cases bs.find? (fun b => decide (b.srcStart ≤ x ∧ x < b.srcStart + b.len)) <;> rfl
  rw [heq]; exact hres

private theorem move1Bands_polyTime :
    ComputableInPolyTime
      (fun p : List WeightedBand × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) =>
        move1Bands p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2)
      (encPair (encList encWeightedBand)
        (encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encNat)))
      (encList encWeightedBand) := by
  set encP := encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encNat)
  have hM : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hR : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hq : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hrem : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hwA : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.2)
      (encPair encP encWeightedBand) encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.2)
      (encPair encP encWeightedBand) encWeightedBand := snd _ _
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) =>
        let b := p.2
        if b.srcStart + b.len = p.1.1.1 then
          if 0 < p.1.2.1.2 then [WeightedBand.mk b.srcStart b.tgtStart p.1.2.1.2 b.weight] else []
        else if p.1.1.1 - p.1.1.2 ≤ b.tgtStart then
          [WeightedBand.mk b.srcStart (b.tgtStart - p.1.2.1.1 * p.1.1.2) b.len
            (b.weight + p.1.2.1.1 * p.1.2.2)]
        else [b])
      (encPair encP encWeightedBand) (encList encWeightedBand) := by
    refine ite_decide (decide_eq' (binary_add' (encWB_srcStart.comp hb) (encWB_len.comp hb)) hM)
      (ite_decide (binary_lt' (const 0) hrem)
        (cons' (encWeightedBand_mk (encWB_srcStart.comp hb) (encWB_tgtStart.comp hb) hrem
          (encWB_weight.comp hb)) (const []))
        (const []))
      (ite_decide (binary_le' (binary_sub' hM hR) (encWB_tgtStart.comp hb))
        (cons' (encWeightedBand_mk (encWB_srcStart.comp hb)
          (binary_sub' (encWB_tgtStart.comp hb) (binary_mul' hq hR))
          (encWB_len.comp hb)
          (binary_add' (encWB_weight.comp hb) (binary_mul' hq hwA))) (const []))
        (cons' hb (const [])))
  exact flatMapWith hstep (snd _ _) (fst _ _)

private theorem move2Bands_polyTime :
    ComputableInPolyTime
      (fun p : List WeightedBand × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) =>
        move2Bands p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2)
      (encPair (encList encWeightedBand)
        (encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encNat)))
      (encList encWeightedBand) := by
  set encP := encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encNat)
  have hM : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hS : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hq : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hrem : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hwB : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.1.2.2)
      (encPair encP encWeightedBand) encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) => p.2)
      (encPair encP encWeightedBand) encWeightedBand := snd _ _
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × WeightedBand) =>
        let b := p.2
        if b.tgtStart + b.len = p.1.1.1 then
          if 0 < p.1.2.1.2 then [WeightedBand.mk b.srcStart b.tgtStart p.1.2.1.2 b.weight] else []
        else if p.1.1.1 - p.1.1.2 ≤ b.srcStart then
          [WeightedBand.mk (b.srcStart - p.1.2.1.1 * p.1.1.2) b.tgtStart b.len
            (b.weight + p.1.2.1.1 * p.1.2.2)]
        else [b])
      (encPair encP encWeightedBand) (encList encWeightedBand) := by
    refine ite_decide (decide_eq' (binary_add' (encWB_tgtStart.comp hb) (encWB_len.comp hb)) hM)
      (ite_decide (binary_lt' (const 0) hrem)
        (cons' (encWeightedBand_mk (encWB_srcStart.comp hb) (encWB_tgtStart.comp hb) hrem
          (encWB_weight.comp hb)) (const []))
        (const []))
      (ite_decide (binary_le' (binary_sub' hM hS) (encWB_srcStart.comp hb))
        (cons' (encWeightedBand_mk
          (binary_sub' (encWB_srcStart.comp hb) (binary_mul' hq hS))
          (encWB_tgtStart.comp hb)
          (encWB_len.comp hb)
          (binary_add' (encWB_weight.comp hb) (binary_mul' hq hwB))) (const []))
        (cons' hb (const [])))
  exact flatMapWith hstep (snd _ _) (fst _ _)

private theorem move3aBands_polyTime :
    ComputableInPolyTime
      (fun p : List WeightedBand × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        move3aBands p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encList encWeightedBand) (encPair (encPair encNat encNat) (encPair encNat encNat)))
      (encList encWeightedBand) := by
  set encP := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hM : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hcut : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp (fst _ _))
  have htA : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.2.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hwA : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.2.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.2)
      (encPair encP encWeightedBand) encWeightedBand := snd _ _
  have hleftLen := binary_sub' hcut (encWB_tgtStart.comp hb)
  have hrightLen := binary_sub' (binary_add' (encWB_tgtStart.comp hb) (encWB_len.comp hb)) hcut
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) =>
        let b := p.2
        if b.srcStart + b.len = p.1.1.1 then []
        else if b.tgtStart + b.len ≤ p.1.1.2 then [b]
        else if p.1.1.2 ≤ b.tgtStart then
          [WeightedBand.mk b.srcStart (b.tgtStart - p.1.1.2 + p.1.2.1) b.len
            (b.weight + p.1.2.2)]
        else
          let leftLen := p.1.1.2 - b.tgtStart
          let rightLen := b.tgtStart + b.len - p.1.1.2
          [WeightedBand.mk b.srcStart b.tgtStart leftLen b.weight,
            WeightedBand.mk (b.srcStart + leftLen) p.1.2.1 rightLen (b.weight + p.1.2.2)])
      (encPair encP encWeightedBand) (encList encWeightedBand) := by
    refine ite_decide (decide_eq' (binary_add' (encWB_srcStart.comp hb) (encWB_len.comp hb)) hM)
      (const [])
      (ite_decide (binary_le' (binary_add' (encWB_tgtStart.comp hb) (encWB_len.comp hb)) hcut)
        (cons' hb (const []))
        (ite_decide (binary_le' hcut (encWB_tgtStart.comp hb))
          (cons' (encWeightedBand_mk (encWB_srcStart.comp hb)
            (binary_add' (binary_sub' (encWB_tgtStart.comp hb) hcut) htA)
            (encWB_len.comp hb) (binary_add' (encWB_weight.comp hb) hwA)) (const []))
          (cons' (encWeightedBand_mk (encWB_srcStart.comp hb) (encWB_tgtStart.comp hb)
            hleftLen (encWB_weight.comp hb))
            (cons' (encWeightedBand_mk (binary_add' (encWB_srcStart.comp hb) hleftLen)
              htA hrightLen (binary_add' (encWB_weight.comp hb) hwA)) (const [])))))
  exact flatMapWith hstep (snd _ _) (fst _ _)

private theorem move3bBands_polyTime :
    ComputableInPolyTime
      (fun p : List WeightedBand × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        move3bBands p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encList encWeightedBand) (encPair (encPair encNat encNat) (encPair encNat encNat)))
      (encList encWeightedBand) := by
  set encP := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hM : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.1.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hcut : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.1.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((fst _ _).comp (fst _ _))
  have hsB : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.2.1)
      (encPair encP encWeightedBand) encNat :=
    (fst encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hwB : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.1.2.2)
      (encPair encP encWeightedBand) encNat :=
    (snd encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) => p.2)
      (encPair encP encWeightedBand) encWeightedBand := snd _ _
  have hleftLen := binary_sub' hcut (encWB_srcStart.comp hb)
  have hrightLen := binary_sub' (binary_add' (encWB_srcStart.comp hb) (encWB_len.comp hb)) hcut
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × WeightedBand) =>
        let b := p.2
        if b.tgtStart + b.len = p.1.1.1 then []
        else if b.srcStart + b.len ≤ p.1.1.2 then [b]
        else if p.1.1.2 ≤ b.srcStart then
          [WeightedBand.mk (b.srcStart - p.1.1.2 + p.1.2.1) b.tgtStart b.len
            (b.weight + p.1.2.2)]
        else
          let leftLen := p.1.1.2 - b.srcStart
          let rightLen := b.srcStart + b.len - p.1.1.2
          [WeightedBand.mk b.srcStart b.tgtStart leftLen b.weight,
            WeightedBand.mk p.1.2.1 (b.tgtStart + leftLen) rightLen (b.weight + p.1.2.2)])
      (encPair encP encWeightedBand) (encList encWeightedBand) := by
    refine ite_decide (decide_eq' (binary_add' (encWB_tgtStart.comp hb) (encWB_len.comp hb)) hM)
      (const [])
      (ite_decide (binary_le' (binary_add' (encWB_srcStart.comp hb) (encWB_len.comp hb)) hcut)
        (cons' hb (const []))
        (ite_decide (binary_le' hcut (encWB_srcStart.comp hb))
          (cons' (encWeightedBand_mk
            (binary_add' (binary_sub' (encWB_srcStart.comp hb) hcut) hsB)
            (encWB_tgtStart.comp hb)
            (encWB_len.comp hb) (binary_add' (encWB_weight.comp hb) hwB)) (const []))
          (cons' (encWeightedBand_mk (encWB_srcStart.comp hb) (encWB_tgtStart.comp hb)
            hleftLen (encWB_weight.comp hb))
            (cons' (encWeightedBand_mk hsB
              (binary_add' (encWB_tgtStart.comp hb) hleftLen)
              hrightLen (binary_add' (encWB_weight.comp hb) hwB)) (const [])))))
  exact flatMapWith hstep (snd _ _) (fst _ _)

/-- Helper: body of `ietForwardStep` when both rightmost bands `(bA, bB)` are found. -/
private def ietForwardBoth (st : AdvanceState) (bA bB : WeightedBand) : AdvanceState :=
  let M := st.rangeLen
  let a := bA.len
  let b := bB.len
  if bA.tgtStart + a = M then
    let cut := M - a
    if cut ≤ st.pos then
      { st with budget := st.budget % bA.weight, done := true }
    else
      let newBands := st.bands.filter (fun bd => decide (bd.srcStart + bd.len ≠ M))
      { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
        done := false, stack := st.stack }
  else
    let R := M - (bA.tgtStart + a)
    let S := M - (bB.srcStart + b)
    if R ≤ a then
      let q := a / R
      let rem := a % R
      let cut := M - q * R
      if cut ≤ st.pos then
        let s := 1 + (st.pos - cut) / R
        if st.budget < s * bA.weight then
          let t := st.budget / bA.weight
          { st with pos := st.pos - t * R, budget := st.budget % bA.weight, done := true }
        else
          let x₁ := st.pos - s * R
          let K₁ := st.budget - s * bA.weight
          let newBands := move1Bands st.bands M R q rem bA.weight
          { bands := newBands, rangeLen := cut, pos := x₁, budget := K₁, done := false,
            stack := .move1 st.bands R bA.weight :: st.stack }
      else
        let newBands := move1Bands st.bands M R q rem bA.weight
        { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
          stack := .move1 st.bands R bA.weight :: st.stack }
    else if S ≤ b then
      let q := b / S
      let rem := b % S
      let cut := M - q * S
      if cut ≤ st.pos then
        let (x', K', stopped) :=
          if st.pos < M - S then
            let s := 1 + (M - S - 1 - st.pos) / S
            if st.budget < s * bB.weight then
              let t := st.budget / bB.weight
              (st.pos + t * S, st.budget % bB.weight, true)
            else
              (st.pos + s * S, st.budget - s * bB.weight, false)
          else (st.pos, st.budget, false)
        if stopped then
          { st with pos := x', budget := K', done := true }
        else
          let p := weightedStep st.bands x'
          if K' < p.2 then
            { st with pos := x', budget := K', done := true }
          else
            let newBands := move2Bands st.bands M S q rem bB.weight
            { bands := newBands, rangeLen := cut, pos := p.1, budget := K' - p.2,
              done := false, stack := .move2 cut S q bB.weight :: st.stack }
      else
        let newBands := move2Bands st.bands M S q rem bB.weight
        { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
          stack := .move2 cut S q bB.weight :: st.stack }
    else if b ≤ a then
      let cut := M - a
      if cut ≤ st.pos then
        if st.budget < bA.weight then
          { st with done := true }
        else
          let x₁ := st.pos - bA.srcStart + bA.tgtStart
          let K₁ := st.budget - bA.weight
          let newBands := move3aBands st.bands M cut bA.tgtStart bA.weight
          { bands := newBands, rangeLen := cut, pos := x₁, budget := K₁, done := false,
            stack := .move3 st.bands :: st.stack }
      else
        let newBands := move3aBands st.bands M cut bA.tgtStart bA.weight
        { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
          stack := .move3 st.bands :: st.stack }
    else
      let cut := M - b
      if cut ≤ st.pos then
        let p := weightedStep st.bands st.pos
        if st.budget < p.2 then
          { st with done := true }
        else
          let newBands := move3bBands st.bands M cut bB.srcStart bB.weight
          { bands := newBands, rangeLen := cut, pos := p.1, budget := st.budget - p.2,
            done := false, stack := .move3 st.bands :: st.stack }
      else
        let newBands := move3bBands st.bands M cut bB.srcStart bB.weight
        { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
          stack := .move3 st.bands :: st.stack }

private theorem ietForwardBoth_polyTime :
    ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand => ietForwardBoth p.1.1 p.1.2 p.2)
      (encPair (encPair encAdvanceState encWeightedBand) encWeightedBand) encAdvanceState := by
  set encI := encPair (encPair encAdvanceState encWeightedBand) encWeightedBand
  have hst : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand => p.1.1) encI encAdvanceState :=
    (fst _ _).comp (fst _ _)
  have hbA : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand => p.1.2) encI encWeightedBand :=
    (snd _ _).comp (fst _ _)
  have hbB : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand => p.2) encI encWeightedBand :=
    snd _ _
  have hbs := advState_bands_polyTime.comp hst
  have hM := advState_rangeLen_polyTime.comp hst
  have hpos := advState_pos_polyTime.comp hst
  have hbud := advState_budget_polyTime.comp hst
  have hstk := advState_stack_polyTime.comp hst
  have ha := encWB_len.comp hbA
  have hb := encWB_len.comp hbB
  have htA := encWB_tgtStart.comp hbA
  have hsA := encWB_srcStart.comp hbA
  have hwA := encWB_weight.comp hbA
  have hsB := encWB_srcStart.comp hbB
  have hwB := encWB_weight.comp hbB
  have hR := binary_sub' hM (binary_add' htA ha)
  have hS := binary_sub' hM (binary_add' hsB hb)
  -- Move 0 branch
  have hmove0 : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
        let st := p.1.1; let bA := p.1.2; let M := st.rangeLen; let a := bA.len; let cut := M - a
        if cut ≤ st.pos then { st with budget := st.budget % bA.weight, done := true }
        else
          let newBands := st.bands.filter (fun bd => decide (bd.srcStart + bd.len ≠ M))
          { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
            done := false, stack := st.stack })
      encI encAdvanceState := by
    have hcut := binary_sub' hM ha
    have hfilt : ComputableInPolyTime
        (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
          p.1.1.bands.filter (fun bd => decide (bd.srcStart + bd.len ≠ p.1.1.rangeLen)))
        encI (encList encWeightedBand) := by
      refine filterWithInput hbs ?_
      exact decide_ne
        (binary_add' (encWB_srcStart.comp (snd _ _)) (encWB_len.comp (snd _ _)))
        (hM.comp (fst _ _))
    exact ite_decide (binary_le' hcut hpos)
      (advState_mk_polyTime hbs hM hpos (binary_mod' hbud hwA) (const true) hstk)
      (advState_mk_polyTime hfilt hcut hpos hbud (const false) hstk)
  -- Move 1 branch
  have hmove1 : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
        let st := p.1.1; let bA := p.1.2; let M := st.rangeLen; let a := bA.len
        let R := M - (bA.tgtStart + a); let q := a / R; let rem := a % R; let cut := M - q * R
        if cut ≤ st.pos then
          let s := 1 + (st.pos - cut) / R
          if st.budget < s * bA.weight then
            let t := st.budget / bA.weight
            { st with pos := st.pos - t * R, budget := st.budget % bA.weight, done := true }
          else
            let x₁ := st.pos - s * R; let K₁ := st.budget - s * bA.weight
            let newBands := move1Bands st.bands M R q rem bA.weight
            { bands := newBands, rangeLen := cut, pos := x₁, budget := K₁, done := false,
              stack := .move1 st.bands R bA.weight :: st.stack }
        else
          let newBands := move1Bands st.bands M R q rem bA.weight
          { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
            stack := .move1 st.bands R bA.weight :: st.stack })
      encI encAdvanceState := by
    have hq := binary_div' ha hR
    have hrem := binary_mod' ha hR
    have hcut := binary_sub' hM (binary_mul' hq hR)
    have hnb := move1Bands_polyTime.comp (hbs.prod ((hM.prod hR).prod ((hq.prod hrem).prod hwA)))
    have hfr := moveFrame_move1_polyTime hbs hR hwA
    have hs := binary_add' (const 1) (binary_div' (binary_sub' hpos hcut) hR)
    have ht := binary_div' hbud hwA
    exact ite_decide (binary_le' hcut hpos)
      (ite_decide (binary_lt' hbud (binary_mul' hs hwA))
        (advState_mk_polyTime hbs hM (binary_sub' hpos (binary_mul' ht hR))
          (binary_mod' hbud hwA) (const true) hstk)
        (advState_mk_polyTime hnb hcut (binary_sub' hpos (binary_mul' hs hR))
          (binary_sub' hbud (binary_mul' hs hwA)) (const false) (cons' hfr hstk)))
      (advState_mk_polyTime hnb hcut hpos hbud (const false) (cons' hfr hstk))
  -- Move 2 branch
  have hmove2 : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
        let st := p.1.1; let bB := p.2; let M := st.rangeLen; let b := bB.len
        let S := M - (bB.srcStart + b); let q := b / S; let rem := b % S; let cut := M - q * S
        if cut ≤ st.pos then
          let (x', K', stopped) :=
            if st.pos < M - S then
              let s := 1 + (M - S - 1 - st.pos) / S
              if st.budget < s * bB.weight then
                let t := st.budget / bB.weight
                (st.pos + t * S, st.budget % bB.weight, true)
              else
                (st.pos + s * S, st.budget - s * bB.weight, false)
            else (st.pos, st.budget, false)
          if stopped then { st with pos := x', budget := K', done := true }
          else
            let pr := weightedStep st.bands x'
            if K' < pr.2 then { st with pos := x', budget := K', done := true }
            else
              let newBands := move2Bands st.bands M S q rem bB.weight
              { bands := newBands, rangeLen := cut, pos := pr.1, budget := K' - pr.2,
                done := false, stack := .move2 cut S q bB.weight :: st.stack }
        else
          let newBands := move2Bands st.bands M S q rem bB.weight
          { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
            stack := .move2 cut S q bB.weight :: st.stack })
      encI encAdvanceState := by
    have hq := binary_div' hb hS
    have hrem := binary_mod' hb hS
    have hcut := binary_sub' hM (binary_mul' hq hS)
    have hnb := move2Bands_polyTime.comp (hbs.prod ((hM.prod hS).prod ((hq.prod hrem).prod hwB)))
    have hfr := moveFrame_move2_polyTime hcut hS hq hwB
    have hMS := binary_sub' hM hS
    have hs := binary_add' (const 1) (binary_div' (binary_sub' (binary_sub' hMS (const 1)) hpos) hS)
    have ht := binary_div' hbud hwB
    have htrip : ComputableInPolyTime
        (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
          let st := p.1.1; let bB := p.2; let M := st.rangeLen; let b := bB.len
          let S := M - (bB.srcStart + b)
          if st.pos < M - S then
            let s := 1 + (M - S - 1 - st.pos) / S
            if st.budget < s * bB.weight then
              let t := st.budget / bB.weight
              (st.pos + t * S, (st.budget % bB.weight, true))
            else
              (st.pos + s * S, (st.budget - s * bB.weight, false))
          else (st.pos, (st.budget, false)))
        encI (encPair encNat (encPair encNat encBool)) :=
      ite_decide (binary_lt' hpos hMS)
        (ite_decide (binary_lt' hbud (binary_mul' hs hwB))
          ((binary_add' hpos (binary_mul' ht hS)).prod ((binary_mod' hbud hwB).prod (const true)))
          ((binary_add' hpos (binary_mul' hs hS)).prod
            ((binary_sub' hbud (binary_mul' hs hwB)).prod (const false))))
        (hpos.prod (hbud.prod (const false)))
    have hx' := htrip.fst'
    have hK' := htrip.snd'.fst'
    have hstop := htrip.snd'.snd'
    have hpr := weightedStep_polyTime.comp (hbs.prod hx')
    exact ite_decide (binary_le' hcut hpos)
      (ite hstop
        (advState_mk_polyTime hbs hM hx' hK' (const true) hstk)
        (ite_decide (binary_lt' hK' hpr.snd')
          (advState_mk_polyTime hbs hM hx' hK' (const true) hstk)
          (advState_mk_polyTime hnb hcut hpr.fst' (binary_sub' hK' hpr.snd') (const false)
            (cons' hfr hstk))))
      (advState_mk_polyTime hnb hcut hpos hbud (const false) (cons' hfr hstk))
  -- Move 3a branch
  have hmove3a : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
        let st := p.1.1; let bA := p.1.2; let M := st.rangeLen; let a := bA.len; let cut := M - a
        if cut ≤ st.pos then
          if st.budget < bA.weight then { st with done := true }
          else
            let x₁ := st.pos - bA.srcStart + bA.tgtStart; let K₁ := st.budget - bA.weight
            let newBands := move3aBands st.bands M cut bA.tgtStart bA.weight
            { bands := newBands, rangeLen := cut, pos := x₁, budget := K₁, done := false,
              stack := .move3 st.bands :: st.stack }
        else
          let newBands := move3aBands st.bands M cut bA.tgtStart bA.weight
          { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
            stack := .move3 st.bands :: st.stack })
      encI encAdvanceState := by
    have hcut := binary_sub' hM ha
    have hnb := move3aBands_polyTime.comp (hbs.prod ((hM.prod hcut).prod (htA.prod hwA)))
    have hfr := moveFrame_move3_polyTime hbs
    exact ite_decide (binary_le' hcut hpos)
      (ite_decide (binary_lt' hbud hwA)
        (advState_mk_polyTime hbs hM hpos hbud (const true) hstk)
        (advState_mk_polyTime hnb hcut (binary_add' (binary_sub' hpos hsA) htA)
          (binary_sub' hbud hwA) (const false) (cons' hfr hstk)))
      (advState_mk_polyTime hnb hcut hpos hbud (const false) (cons' hfr hstk))
  -- Move 3b branch
  have hmove3b : ComputableInPolyTime
      (fun p : (AdvanceState × WeightedBand) × WeightedBand =>
        let st := p.1.1; let bB := p.2; let M := st.rangeLen; let b := bB.len; let cut := M - b
        if cut ≤ st.pos then
          let pr := weightedStep st.bands st.pos
          if st.budget < pr.2 then { st with done := true }
          else
            let newBands := move3bBands st.bands M cut bB.srcStart bB.weight
            { bands := newBands, rangeLen := cut, pos := pr.1, budget := st.budget - pr.2,
              done := false, stack := .move3 st.bands :: st.stack }
        else
          let newBands := move3bBands st.bands M cut bB.srcStart bB.weight
          { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget, done := false,
            stack := .move3 st.bands :: st.stack })
      encI encAdvanceState := by
    have hcut := binary_sub' hM hb
    have hnb := move3bBands_polyTime.comp (hbs.prod ((hM.prod hcut).prod (hsB.prod hwB)))
    have hfr := moveFrame_move3_polyTime hbs
    have hpr := weightedStep_polyTime.comp (hbs.prod hpos)
    exact ite_decide (binary_le' hcut hpos)
      (ite_decide (binary_lt' hbud hpr.snd')
        (advState_mk_polyTime hbs hM hpos hbud (const true) hstk)
        (advState_mk_polyTime hnb hcut hpr.fst' (binary_sub' hbud hpr.snd') (const false)
          (cons' hfr hstk)))
      (advState_mk_polyTime hnb hcut hpos hbud (const false) (cons' hfr hstk))
  exact ite_decide (decide_eq' (binary_add' htA ha) hM) hmove0
    (ite_decide (binary_le' hR ha) hmove1
      (ite_decide (binary_le' hS hb) hmove2
        (ite_decide (binary_le' hb ha) hmove3a hmove3b)))

theorem ietForwardStep_polyTime :
    ComputableInPolyTime ietForwardStep encAdvanceState encAdvanceState := by
  have hdone : ComputableInPolyTime (fun st : AdvanceState => { st with done := true })
      encAdvanceState encAdvanceState :=
    advState_mk_polyTime advState_bands_polyTime advState_rangeLen_polyTime
      advState_pos_polyTime advState_budget_polyTime (const true) advState_stack_polyTime
  have hsrc := findRightSrc_polyTime.comp (advState_rangeLen_polyTime.prod advState_bands_polyTime)
  have htgt := findRightTgt_polyTime.comp (advState_rangeLen_polyTime.prod advState_bands_polyTime)
  have hinner : ComputableInPolyTime
      (fun p : AdvanceState × WeightedBand =>
        Option.elim (findRightTgt p.1.rangeLen p.1.bands) { p.1 with done := true }
          (fun bB => ietForwardBoth p.1 p.2 bB))
      (encPair encAdvanceState encWeightedBand) encAdvanceState :=
    optionElimWithInput (htgt.comp (fst _ _)) (hdone.comp (fst _ _)) ietForwardBoth_polyTime
  have houter : ComputableInPolyTime
      (fun st : AdvanceState =>
        Option.elim (findRightSrc st.rangeLen st.bands) { st with done := true }
          (fun bA =>
            Option.elim (findRightTgt st.rangeLen st.bands) { st with done := true }
              (fun bB => ietForwardBoth st bA bB)))
      encAdvanceState encAdvanceState :=
    optionElimWithInput hsrc hdone hinner
  have hcond := bool_or' advState_done_polyTime
    (decide_eq' advState_rangeLen_polyTime (const 0))
  have hres := ite hcond hdone houter
  have heq : ietForwardStep = fun st =>
      if (st.done || decide (st.rangeLen = 0)) = true then { st with done := true }
      else Option.elim (findRightSrc st.rangeLen st.bands) { st with done := true }
        (fun bA => Option.elim (findRightTgt st.rangeLen st.bands) { st with done := true }
          (fun bB => ietForwardBoth st bA bB)) := by
    funext st
    rw [ietForwardStep_eq]
    by_cases hb : (st.done || decide (st.rangeLen = 0)) = true
    · simp only [hb, ite_true]
    · simp only [hb]
      cases findRightSrc st.rangeLen st.bands <;>
        cases findRightTgt st.rangeLen st.bands <;> rfl
  rw [heq]; exact hres

theorem ietUnwindStep_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × MoveFrame => ietUnwindStep p.1 p.2)
      (encPair (encPair encNat encNat) encMoveFrame) (encPair encNat encNat) := by
  set encI := encPair (encPair encNat encNat) encMoveFrame
  have hacc1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × MoveFrame => p.1.1) encI encNat :=
    (fst _ _).comp (fst _ _)
  have hacc2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × MoveFrame => p.1.2) encI encNat :=
    (snd _ _).comp (fst _ _)
  have htup := moveFrameToTuple_polyTime.comp (snd (encPair encNat encNat) encMoveFrame)
  have htag1 := htup.fst'.fst'.fst'
  have htag2 := htup.fst'.fst'.snd'
  have hbs := htup.fst'.snd'
  have ha := htup.snd'.fst'.fst'
  have hb := htup.snd'.fst'.snd'
  have hc := htup.snd'.snd'.fst'
  have hd := htup.snd'.snd'.snd'
  have hp := weightedStep_polyTime.comp (hbs.prod hacc1)
  have hrem2 := binary_sub' hacc2 hp.snd'
  have hm1 := ite_decide (binary_lt' hacc2 hp.snd') (hacc1.prod hacc2)
    ((binary_sub' hp.fst' (binary_mul' (binary_div' hrem2 hb) ha)).prod (binary_mod' hrem2 hb))
  have hm2 := ite_decide (binary_le' (binary_sub' ha hb) hacc1)
    (ite_decide (binary_lt' hacc2 (binary_mul' hc hd))
      ((binary_add' hacc1 (binary_mul' (binary_div' hacc2 hd) hb)).prod (binary_mod' hacc2 hd))
      ((binary_add' hacc1 (binary_mul' hc hb)).prod (binary_sub' hacc2 (binary_mul' hc hd))))
    (hacc1.prod hacc2)
  have hm3 := ite_decide (binary_lt' hacc2 hp.snd') (hacc1.prod hacc2)
    (hp.fst'.prod (binary_sub' hacc2 hp.snd'))
  have hres := ite htag1 hm3 (ite htag2 hm2 hm1)
  have heq : (fun p : (ℕ × ℕ) × MoveFrame => ietUnwindStep p.1 p.2) =
      fun p =>
        let t := moveFrameToTuple p.2
        if t.1.1.1 = true then
          let pr := weightedStep t.1.2 p.1.1
          if p.1.2 < pr.2 then (p.1.1, p.1.2) else (pr.1, p.1.2 - pr.2)
        else if t.1.1.2 = true then
          if t.2.1.1 - t.2.1.2 ≤ p.1.1 then
            if p.1.2 < t.2.2.1 * t.2.2.2 then
              (p.1.1 + (p.1.2 / t.2.2.2) * t.2.1.2, p.1.2 % t.2.2.2)
            else
              (p.1.1 + t.2.2.1 * t.2.1.2, p.1.2 - t.2.2.1 * t.2.2.2)
          else (p.1.1, p.1.2)
        else
          let pr := weightedStep t.1.2 p.1.1
          if p.1.2 < pr.2 then (p.1.1, p.1.2)
          else
            let rem2 := p.1.2 - pr.2
            (pr.1 - (rem2 / t.2.1.2) * t.2.1.1, rem2 % t.2.1.2) := by
    funext ⟨⟨x, K⟩, fr⟩
    cases fr with
    | move1 bands R wA =>
      simp only [ietUnwindStep_move1, moveFrameToTuple, Bool.false_eq_true, ↓reduceIte]; rfl
    | move2 cut S q wB =>
      simp only [ietUnwindStep_move2, moveFrameToTuple, Bool.false_eq_true, ↓reduceIte]; rfl
    | move3 bands =>
      simp only [ietUnwindStep_move3, moveFrameToTuple, ↓reduceIte]; rfl
  rw [heq]; exact hres

end

end Papers.arxiv_2206_11413
