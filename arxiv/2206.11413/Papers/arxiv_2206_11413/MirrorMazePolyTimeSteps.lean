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

public import Papers.arxiv_2206_11413.MirrorMaze
public import Papers.arxiv_2206_11413.IntervalExchangePolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.PolyTime.Int.ExactDiv

/-!
# Binary Encodings and Ray-Shooting Polynomial-Time Primitives for Mirror Mazes

This module defines canonical binary encodings (`encMirrorKind`, `encD4`, `encRatPt`, `encHitKind`,
`encHitCandidate`, `encOctSegment`, `encMirrorMaze`, `encSlotState`, `encRayFate`) and proves
multi-tape Turing-machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`)
for the geometric and exact integer-arithmetic ray-shooting primitives underlying **Lemma 6** and
**Theorem 7**:

* `primitiveDir_polyTime` (Euclidean `gcd` reduction to primitive direction),
* `kappaInt_polyTime`, `kappaReflectShift_polyTime`, `segStep_polyTime`, `segCount_polyTime`,
  `segKappaLo_polyTime`, `segKappaHi_polyTime`, `segPtOfKappa_polyTime`,
* `rayHitGridPt_polyTime`, `pickCloserHit_polyTime`, `rayHitSegment_polyTime`,
  `shootRaySegs_polyTime`, `shootRayExact_polyTime`.

## Main definitions

* `Papers.arxiv_2206_11413.encMirrorMaze`, `encRayFate`, `encOctSegment`, `encRatPt`,
  `encHitCandidate`, `encSlotState`: canonical binary encodings via `encIntBin`, `encNat`,
  `encBool`, `encPair`, and `encList`.

## Main results

* `Papers.arxiv_2206_11413.primitiveDir_polyTime`: multi-tape TM polytime `primitiveDir`.
* `Papers.arxiv_2206_11413.shootRayExact_polyTime`: multi-tape TM polytime `shootRayExact`.
-/

namespace Papers.arxiv_2206_11413

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Canonical Binary Encodings for Mirror Maze Types -/

/-- Canonical 2-bit encoding of `MirrorKind`. -/
@[expose] def mirrorKindToBits : MirrorKind → Bool × Bool
  | .horizontal => (false, false)
  | .vertical => (false, true)
  | .diagPos => (true, false)
  | .diagNeg => (true, true)

private theorem mirrorKindToBits_injective : Function.Injective mirrorKindToBits := by
  intro a b h
  cases a <;> cases b <;> simp [mirrorKindToBits] at h <;> rfl

/-- Binary encoding of `MirrorKind`. -/
def encMirrorKind : MirrorKind ↪ List Bool :=
  ⟨fun k => encPair encBool encBool (mirrorKindToBits k),
    fun _ _ h => mirrorKindToBits_injective ((encPair encBool encBool).injective h)⟩

theorem encMirrorKind_apply (k : MirrorKind) :
    encMirrorKind k = encPair encBool encBool (mirrorKindToBits k) := by rfl

/-- Binary encoding of `D4` as `((swap, negX), negY)`. -/
def encD4 : D4 ↪ List Bool :=
  ⟨fun g => encPair (encPair encBool encBool) encBool ((g.swap, g.negX), g.negY), by
    intro g₁ g₂ h
    have h1 := (encPair (encPair encBool encBool) encBool).injective h
    rcases g₁ with ⟨s1, x1, y1⟩; rcases g₂ with ⟨s2, x2, y2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

theorem encD4_apply (g : D4) :
    encD4 g = encPair (encPair encBool encBool) encBool ((g.swap, g.negX), g.negY) := by rfl

/-- Binary encoding of `RatPt` as `((numX, numY), den)`. -/
def encRatPt : RatPt ↪ List Bool :=
  ⟨fun p => encPair (encPair encIntBin encIntBin) encNat ((p.numX, p.numY), p.den), by
    intro p₁ p₂ h
    have h1 := (encPair (encPair encIntBin encIntBin) encNat).injective h
    rcases p₁ with ⟨x1, y1, d1, _⟩; rcases p₂ with ⟨x2, y2, d2, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

theorem encRatPt_apply (p : RatPt) :
    encRatPt p = encPair (encPair encIntBin encIntBin) encNat ((p.numX, p.numY), p.den) := by rfl

/-- Flat tuple representation of `HitKind`. -/
@[expose] def hitKindToTuple : HitKind → (Bool × Bool) × (ℕ × (ℤ × ℤ))
  | .segInterior idx => ((false, false), (idx, (0, 0)))
  | .endpoint pt => ((false, true), (0, pt))
  | .startPt => ((true, false), (0, (0, 0)))

theorem hitKindToTuple_segInterior (idx : ℕ) :
    hitKindToTuple (.segInterior idx) = ((false, false), (idx, (0, 0))) := rfl

theorem hitKindToTuple_endpoint (pt : ℤ × ℤ) :
    hitKindToTuple (.endpoint pt) = ((false, true), (0, pt)) := rfl

theorem hitKindToTuple_startPt :
    hitKindToTuple .startPt = ((true, false), (0, (0, 0))) := rfl

private theorem hitKindToTuple_injective : Function.Injective hitKindToTuple := by
  intro a b h
  cases a <;> cases b <;>
    simp only [hitKindToTuple, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
  · subst h; rfl
  · subst h; rfl
  · rfl

/-- Binary encoding of `HitKind`. -/
def encHitKind : HitKind ↪ List Bool :=
  ⟨fun k =>
    encPair (encPair encBool encBool) (encPair encNat (encPair encIntBin encIntBin))
      (hitKindToTuple k),
    fun _ _ h => hitKindToTuple_injective ((encPair _ _).injective h)⟩

theorem encHitKind_apply (k : HitKind) :
    encHitKind k =
      encPair (encPair encBool encBool) (encPair encNat (encPair encIntBin encIntBin))
        (hitKindToTuple k) := by rfl

/-- Binary encoding of `HitCandidate` as `((tNum, tDen), kind)`. -/
def encHitCandidate : HitCandidate ↪ List Bool :=
  ⟨fun hc => encPair (encPair encIntBin encNat) encHitKind ((hc.tNum, hc.tDen), hc.kind), by
    intro a b h
    have h1 := (encPair (encPair encIntBin encNat) encHitKind).injective h
    rcases a with ⟨n1, d1, k1⟩; rcases b with ⟨n2, d2, k2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

theorem encHitCandidate_apply (hc : HitCandidate) :
    encHitCandidate hc =
      encPair (encPair encIntBin encNat) encHitKind ((hc.tNum, hc.tDen), hc.kind) := by rfl

/-- Binary encoding of `OctSegment` as `((startPt, kind), (gridLen, (reflectPos, reflectNeg)))`. -/
def encOctSegment : OctSegment ↪ List Bool :=
  ⟨fun s =>
    encPair (encPair (encPair encIntBin encIntBin) encMirrorKind)
      (encPair encNat (encPair encBool encBool))
      ((s.startPt, s.kind), (s.gridLen, (s.reflectPos, s.reflectNeg))), by
    intro s₁ s₂ h
    have h1 := (encPair _ _).injective h
    rcases s₁ with ⟨p1, k1, l1, _, rp1, rn1⟩; rcases s₂ with ⟨p2, k2, l2, _, rp2, rn2⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩⟩⟩; rfl⟩

theorem encOctSegment_apply (s : OctSegment) :
    encOctSegment s =
      encPair (encPair (encPair encIntBin encIntBin) encMirrorKind)
        (encPair encNat (encPair encBool encBool))
        ((s.startPt, s.kind), (s.gridLen, (s.reflectPos, s.reflectNeg))) := by rfl

/-- Binary encoding of `MirrorMaze` as `(segments, (startPt, startDir))`. -/
def encMirrorMaze : MirrorMaze ↪ List Bool :=
  ⟨fun m =>
    encPair (encList encOctSegment)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
      (m.segments, (m.startPt, m.startDir)), by
    intro m₁ m₂ h
    have h1 := (encPair _ _).injective h
    rcases m₁ with ⟨s1, _, p1, d1, _, _⟩; rcases m₂ with ⟨s2, _, p2, d2, _, _⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, ⟨rfl, rfl⟩⟩; rfl⟩

theorem encMirrorMaze_apply (m : MirrorMaze) :
    encMirrorMaze m =
      encPair (encList encOctSegment)
        (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
        (m.segments, (m.startPt, m.startDir)) := by rfl

/-- Flat tuple representation of `SlotState`. -/
@[expose] def slotStateToTuple : SlotState → Bool × ((ℕ × D4) × ℤ)
  | .start => (false, ((0, D4.id), 0))
  | .segSlot i g κ => (true, ((i, g), κ))

theorem slotStateToTuple_start : slotStateToTuple .start = (false, ((0, D4.id), 0)) := rfl

theorem slotStateToTuple_segSlot (i : ℕ) (g : D4) (κ : ℤ) :
    slotStateToTuple (.segSlot i g κ) = (true, ((i, g), κ)) := rfl

private theorem slotStateToTuple_injective : Function.Injective slotStateToTuple := by
  intro a b h
  cases a <;> cases b <;>
    simp only [slotStateToTuple, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
  · rfl
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

/-- Binary encoding of `SlotState`. -/
def encSlotState : SlotState ↪ List Bool :=
  ⟨fun st =>
    encPair encBool (encPair (encPair encNat encD4) encIntBin) (slotStateToTuple st),
    fun _ _ h => slotStateToTuple_injective ((encPair _ _).injective h)⟩

theorem encSlotState_apply (st : SlotState) :
    encSlotState st =
      encPair encBool (encPair (encPair encNat encD4) encIntBin) (slotStateToTuple st) := by rfl

/-- Flat tuple representation of `RayFate`. -/
@[expose] def rayFateToTuple :
    RayFate → (Bool × Bool) × ((ℕ × RatPt) × ((ℤ × ℤ) × ((ℤ × ℤ) × ℕ)))
  | .absorbedAtSegment idx pt inDir k =>
    ((false, false), ((idx, pt), ((0, 0), (inDir, k))))
  | .absorbedAtEndpoint pt inDir k =>
    ((false, true), ((0, RatPt.ofInt (0, 0)), (pt, (inDir, k))))
  | .returnedToStart k =>
    ((true, false), ((0, RatPt.ofInt (0, 0)), ((0, 0), ((0, 0), k))))
  | .escaped orig escDir k =>
    ((true, true), ((0, orig), ((0, 0), (escDir, k))))

theorem rayFateToTuple_absorbedAtSegment (idx : ℕ) (pt : RatPt) (inDir : ℤ × ℤ) (k : ℕ) :
    rayFateToTuple (.absorbedAtSegment idx pt inDir k) =
      ((false, false), ((idx, pt), ((0, 0), (inDir, k)))) := rfl

theorem rayFateToTuple_escaped (orig : RatPt) (escDir : ℤ × ℤ) (k : ℕ) :
    rayFateToTuple (.escaped orig escDir k) =
      ((true, true), ((0, orig), ((0, 0), (escDir, k)))) := rfl

private theorem rayFateToTuple_injective : Function.Injective rayFateToTuple := by
  intro a b h
  cases a <;> cases b <;>
    simp only [rayFateToTuple, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
  · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Binary encoding of `RayFate`. -/
def encRayFate : RayFate ↪ List Bool :=
  ⟨fun rf =>
    encPair (encPair encBool encBool)
      (encPair (encPair encNat encRatPt)
        (encPair (encPair encIntBin encIntBin) (encPair (encPair encIntBin encIntBin) encNat)))
      (rayFateToTuple rf),
    fun _ _ h => rayFateToTuple_injective ((encPair _ _).injective h)⟩

theorem encRayFate_apply (rf : RayFate) :
    encRayFate rf =
      encPair (encPair encBool encBool)
        (encPair (encPair encNat encRatPt)
          (encPair (encPair encIntBin encIntBin) (encPair (encPair encIntBin encIntBin) encNat)))
        (rayFateToTuple rf) := by rfl

/-! ### Reusable Integer & Struct Polytime Combinators -/

theorem intBin_lt' {α : Type} {encIn : α ↪ List Bool} {l r : α → ℤ}
    (hl : ComputableInPolyTime l encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun a => decide (l a < r a)) encIn encBool :=
  intBin_lt.comp (hl.prod hr)

theorem intBin_le' {α : Type} {encIn : α ↪ List Bool} {l r : α → ℤ}
    (hl : ComputableInPolyTime l encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun a => decide (l a ≤ r a)) encIn encBool :=
  intBin_le.comp (hl.prod hr)

theorem intBin_min' {α : Type} {encIn : α ↪ List Bool} {l r : α → ℤ}
    (hl : ComputableInPolyTime l encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun a => min (l a) (r a)) encIn encIntBin := by
  have h := ite_decide (intBin_le' hl hr) hl hr
  have heq : (fun a => if l a ≤ r a then l a else r a) = fun a => min (l a) (r a) := by
    funext a; exact (min_def (l a) (r a)).symm
  rwa [heq] at h

theorem intBin_max' {α : Type} {encIn : α ↪ List Bool} {l r : α → ℤ}
    (hl : ComputableInPolyTime l encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun a => max (l a) (r a)) encIn encIntBin := by
  have h := ite_decide (intBin_le' hl hr) hr hl
  have heq : (fun a => if l a ≤ r a then r a else l a) = fun a => max (l a) (r a) := by
    funext a; exact (max_def (l a) (r a)).symm
  rwa [heq] at h

/-- Canonical binary encoding of integer pairs `ℤ × ℤ`. -/
public abbrev encIntPair : (ℤ × ℤ) ↪ List Bool := encPair encIntBin encIntBin

theorem encMirrorKind_unpack :
    ComputableInPolyTime mirrorKindToBits encMirrorKind (encPair encBool encBool) :=
  .of_eq fun k => (encMirrorKind_apply k).symm

theorem encD4_unpack :
    ComputableInPolyTime (fun g : D4 => ((g.swap, g.negX), g.negY))
      encD4 (encPair (encPair encBool encBool) encBool) :=
  .of_eq fun g => (encD4_apply g).symm

theorem encD4_mk {α : Type} {encIn : α ↪ List Bool} {s x y : α → Bool}
    (hs : ComputableInPolyTime s encIn encBool)
    (hx : ComputableInPolyTime x encIn encBool)
    (hy : ComputableInPolyTime y encIn encBool) :
    ComputableInPolyTime (fun a => D4.mk (s a) (x a) (y a)) encIn encD4 :=
  of_enc_eq ((hs.prod hx).prod hy) (fun _ => (encD4_apply _).symm)

theorem encD4_swap : ComputableInPolyTime D4.swap encD4 encBool :=
  ((fst encBool encBool).comp (fst (encPair encBool encBool) encBool)).comp encD4_unpack

theorem encD4_negX : ComputableInPolyTime D4.negX encD4 encBool :=
  ((snd encBool encBool).comp (fst (encPair encBool encBool) encBool)).comp encD4_unpack

theorem encD4_negY : ComputableInPolyTime D4.negY encD4 encBool :=
  (snd (encPair encBool encBool) encBool).comp encD4_unpack

theorem encRatPt_unpack :
    ComputableInPolyTime (fun p : RatPt => ((p.numX, p.numY), p.den))
      encRatPt (encPair encIntPair encNat) :=
  .of_eq fun p => (encRatPt_apply p).symm

theorem encRatPt_numX : ComputableInPolyTime RatPt.numX encRatPt encIntBin :=
  ((fst encIntBin encIntBin).comp (fst encIntPair encNat)).comp encRatPt_unpack

theorem encRatPt_numY : ComputableInPolyTime RatPt.numY encRatPt encIntBin :=
  ((snd encIntBin encIntBin).comp (fst encIntPair encNat)).comp encRatPt_unpack

theorem encRatPt_den : ComputableInPolyTime RatPt.den encRatPt encNat :=
  (snd encIntPair encNat).comp encRatPt_unpack

theorem ratPt_ofInt_polyTime : ComputableInPolyTime RatPt.ofInt encIntPair encRatPt :=
  of_enc_eq (id'.prod (const (encIn := encIntPair) (encOut := encNat) 1))
    (fun _ => (encRatPt_apply _).symm)

theorem encHitKind_unpack :
    ComputableInPolyTime hitKindToTuple encHitKind
      (encPair (encPair encBool encBool) (encPair encNat encIntPair)) :=
  .of_eq fun k => (encHitKind_apply k).symm

theorem encHitKind_segInterior {α : Type} {encIn : α ↪ List Bool} {idx : α → ℕ}
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun a => HitKind.segInterior (idx a)) encIn encHitKind :=
  of_enc_eq
    ((const (encIn := encIn) (encOut := encPair encBool encBool) (false, false)).prod
      (hidx.prod (const (encIn := encIn) (encOut := encIntPair) (0, 0))))
    (fun _ => (encHitKind_apply _).symm)

theorem encHitKind_endpoint {α : Type} {encIn : α ↪ List Bool} {pt : α → ℤ × ℤ}
    (hpt : ComputableInPolyTime pt encIn encIntPair) :
    ComputableInPolyTime (fun a => HitKind.endpoint (pt a)) encIn encHitKind :=
  of_enc_eq
    ((const (encIn := encIn) (encOut := encPair encBool encBool) (false, true)).prod
      ((const (encIn := encIn) (encOut := encNat) 0).prod hpt))
    (fun _ => (encHitKind_apply _).symm)

theorem encHitCandidate_unpack :
    ComputableInPolyTime (fun hc : HitCandidate => ((hc.tNum, hc.tDen), hc.kind))
      encHitCandidate (encPair (encPair encIntBin encNat) encHitKind) :=
  .of_eq fun hc => (encHitCandidate_apply hc).symm

theorem encHitCandidate_mk {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℤ} {d : α → ℕ} {k : α → HitKind}
    (hn : ComputableInPolyTime n encIn encIntBin)
    (hd : ComputableInPolyTime d encIn encNat)
    (hk : ComputableInPolyTime k encIn encHitKind) :
    ComputableInPolyTime (fun a => HitCandidate.mk (n a) (d a) (k a)) encIn encHitCandidate :=
  of_enc_eq ((hn.prod hd).prod hk) (fun _ => (encHitCandidate_apply _).symm)

theorem encHitCandidate_tNum : ComputableInPolyTime HitCandidate.tNum encHitCandidate encIntBin :=
  ((fst encIntBin encNat).comp (fst (encPair encIntBin encNat) encHitKind)).comp
    encHitCandidate_unpack

theorem encHitCandidate_tDen : ComputableInPolyTime HitCandidate.tDen encHitCandidate encNat :=
  ((snd encIntBin encNat).comp (fst (encPair encIntBin encNat) encHitKind)).comp
    encHitCandidate_unpack

theorem encHitCandidate_kind : ComputableInPolyTime HitCandidate.kind encHitCandidate encHitKind :=
  (snd (encPair encIntBin encNat) encHitKind).comp encHitCandidate_unpack

theorem encOctSegment_unpack :
    ComputableInPolyTime
      (fun s : OctSegment => ((s.startPt, s.kind), (s.gridLen, (s.reflectPos, s.reflectNeg))))
      encOctSegment
      (encPair (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool))) :=
  .of_eq fun s => (encOctSegment_apply s).symm

theorem encOctSegment_startPt :
    ComputableInPolyTime OctSegment.startPt encOctSegment encIntPair := by
  have h := ((fst encIntPair encMirrorKind).comp
    (fst (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool)))).comp
    encOctSegment_unpack
  dsimp only [Function.comp_def] at h
  exact h

theorem encOctSegment_kind : ComputableInPolyTime OctSegment.kind encOctSegment encMirrorKind :=
  ((snd encIntPair encMirrorKind).comp
    (fst (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool)))).comp
    encOctSegment_unpack

theorem encOctSegment_gridLen : ComputableInPolyTime OctSegment.gridLen encOctSegment encNat :=
  ((fst encNat (encPair encBool encBool)).comp
    (snd (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool)))).comp
    encOctSegment_unpack

theorem encOctSegment_reflectPos :
    ComputableInPolyTime OctSegment.reflectPos encOctSegment encBool :=
  ((fst encBool encBool).comp
    ((snd encNat (encPair encBool encBool)).comp
      (snd (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool))))).comp
    encOctSegment_unpack

theorem encOctSegment_reflectNeg :
    ComputableInPolyTime OctSegment.reflectNeg encOctSegment encBool :=
  ((snd encBool encBool).comp
    ((snd encNat (encPair encBool encBool)).comp
      (snd (encPair encIntPair encMirrorKind) (encPair encNat (encPair encBool encBool))))).comp
    encOctSegment_unpack

theorem encMirrorMaze_unpack :
    ComputableInPolyTime
      (fun m : MirrorMaze => (m.segments, (m.startPt, m.startDir)))
      encMirrorMaze (encPair (encList encOctSegment) (encPair encIntPair encIntPair)) :=
  .of_eq fun m => (encMirrorMaze_apply m).symm

theorem encMirrorMaze_segments :
    ComputableInPolyTime MirrorMaze.segments encMirrorMaze (encList encOctSegment) :=
  (fst (encList encOctSegment) (encPair encIntPair encIntPair)).comp encMirrorMaze_unpack

theorem encMirrorMaze_startPt :
    ComputableInPolyTime MirrorMaze.startPt encMirrorMaze encIntPair := by
  have h := ((fst encIntPair encIntPair).comp
    (snd (encList encOctSegment) (encPair encIntPair encIntPair))).comp encMirrorMaze_unpack
  dsimp only [Function.comp_def] at h
  exact h

theorem encMirrorMaze_startDir :
    ComputableInPolyTime MirrorMaze.startDir encMirrorMaze encIntPair := by
  have h := ((snd encIntPair encIntPair).comp
    (snd (encList encOctSegment) (encPair encIntPair encIntPair))).comp encMirrorMaze_unpack
  dsimp only [Function.comp_def] at h
  exact h

/-! ### Elementary Geometric & `D4` Operations -/

/-- Branch on a `MirrorKind` value using its 2-bit representation. -/
private theorem mirrorKind_case {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {k : α → MirrorKind} {fh fv fdp fdn : α → β}
    (hk : ComputableInPolyTime k encIn encMirrorKind)
    (hh : ComputableInPolyTime fh encIn encOut)
    (hv : ComputableInPolyTime fv encIn encOut)
    (hdp : ComputableInPolyTime fdp encIn encOut)
    (hdn : ComputableInPolyTime fdn encIn encOut) :
    ComputableInPolyTime
      (fun a => match k a with
        | .horizontal => fh a
        | .vertical => fv a
        | .diagPos => fdp a
        | .diagNeg => fdn a) encIn encOut := by
  have hb := encMirrorKind_unpack.comp hk
  have hb1 := (fst encBool encBool).comp hb
  have hb2 := (snd encBool encBool).comp hb
  have h := ite hb1 (ite hb2 hdn hdp) (ite hb2 hv hh)
  dsimp only [Function.comp_def] at h
  have heq : (fun a => if (mirrorKindToBits (k a)).1 then
        if (mirrorKindToBits (k a)).2 then fdn a else fdp a
      else if (mirrorKindToBits (k a)).2 then fv a else fh a) =
      fun a => match k a with
        | .horizontal => fh a
        | .vertical => fv a
        | .diagPos => fdp a
        | .diagNeg => fdn a := by
    funext a; cases k a <;> rfl
  rwa [heq] at h

theorem mirrorKind_dirVec_polyTime :
    ComputableInPolyTime MirrorKind.dirVec encMirrorKind encIntPair := by
  have h := mirrorKind_case (k := fun k => k) id'
    (const (encIn := encMirrorKind) (encOut := encIntPair) (1, 0))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (0, 1))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (1, 1))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (1, -1))
  have heq : (fun k : MirrorKind => match k with
      | .horizontal => ((1 : ℤ), (0 : ℤ))
      | .vertical => (0, 1)
      | .diagPos => (1, 1)
      | .diagNeg => (1, -1)) = MirrorKind.dirVec := by
    funext k; cases k <;> rfl
  rwa [heq] at h

theorem mirrorKind_normalVec_polyTime :
    ComputableInPolyTime MirrorKind.normalVec encMirrorKind encIntPair := by
  have h := mirrorKind_case (k := fun k => k) id'
    (const (encIn := encMirrorKind) (encOut := encIntPair) (0, 1))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (1, 0))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (-1, 1))
    (const (encIn := encMirrorKind) (encOut := encIntPair) (1, 1))
  have heq : (fun k : MirrorKind => match k with
      | .horizontal => ((0 : ℤ), (1 : ℤ))
      | .vertical => (1, 0)
      | .diagPos => (-1, 1)
      | .diagNeg => (1, 1)) = MirrorKind.normalVec := by
    funext k; cases k <;> rfl
  rwa [heq] at h

theorem mirrorKind_toD4_polyTime :
    ComputableInPolyTime MirrorKind.toD4 encMirrorKind encD4 := by
  have h := mirrorKind_case (k := fun k => k) id'
    (const (encIn := encMirrorKind) (encOut := encD4) ⟨false, false, true⟩)
    (const (encIn := encMirrorKind) (encOut := encD4) ⟨false, true, false⟩)
    (const (encIn := encMirrorKind) (encOut := encD4) ⟨true, false, false⟩)
    (const (encIn := encMirrorKind) (encOut := encD4) ⟨true, true, true⟩)
  have heq : (fun k : MirrorKind => match k with
      | .horizontal => D4.mk false false true
      | .vertical => D4.mk false true false
      | .diagPos => D4.mk true false false
      | .diagNeg => D4.mk true true true) = MirrorKind.toD4 := by
    funext k; cases k <;> rfl
  rwa [heq] at h

private theorem bool_xor_polyTime {α : Type} {encIn : α ↪ List Bool} {a b : α → Bool}
    (ha : ComputableInPolyTime a encIn encBool) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => xor (a x) (b x)) encIn encBool := by
  have h := ite ha (bool_not.comp hb) hb
  dsimp only [Function.comp_def] at h
  have heq : (fun x => if a x then !(b x) else b x) = fun x => xor (a x) (b x) := by
    funext x; cases a x <;> cases b x <;> rfl
  rwa [heq] at h

theorem d4_mul_polyTime :
    ComputableInPolyTime (fun p : D4 × D4 => p.1.mul p.2) (encPair encD4 encD4) encD4 := by
  have hs1 := encD4_swap.comp (fst encD4 encD4)
  have hx1 := encD4_negX.comp (fst encD4 encD4)
  have hy1 := encD4_negY.comp (fst encD4 encD4)
  have hs2 := encD4_swap.comp (snd encD4 encD4)
  have hx2 := encD4_negX.comp (snd encD4 encD4)
  have hy2 := encD4_negY.comp (snd encD4 encD4)
  have hsw := bool_xor_polyTime hs1 hs2
  have hnx := bool_xor_polyTime hx1 (ite hs1 hy2 hx2)
  have hny := bool_xor_polyTime hy1 (ite hs1 hx2 hy2)
  have h := encD4_mk hsw hnx hny
  dsimp only [Function.comp_def] at h
  have heq : (fun p : D4 × D4 =>
      D4.mk (xor p.1.swap p.2.swap)
        (xor p.1.negX (if p.1.swap then p.2.negY else p.2.negX))
        (xor p.1.negY (if p.1.swap then p.2.negX else p.2.negY))) =
      fun p : D4 × D4 => p.1.mul p.2 := by
    funext ⟨⟨s1, x1, y1⟩, ⟨s2, x2, y2⟩⟩
    cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;> rfl
  rwa [heq] at h

theorem d4_act_polyTime :
    ComputableInPolyTime (fun p : D4 × (ℤ × ℤ) => p.1.act p.2)
      (encPair encD4 encIntPair) encIntPair := by
  have hsw := encD4_swap.comp (fst encD4 encIntPair)
  have hnx := encD4_negX.comp (fst encD4 encIntPair)
  have hny := encD4_negY.comp (fst encD4 encIntPair)
  have hvx := (fst encIntBin encIntBin).comp (snd encD4 encIntPair)
  have hvy := (snd encIntBin encIntBin).comp (snd encD4 encIntPair)
  have hx0 := ite hsw hvy hvx
  have hy0 := ite hsw hvx hvy
  have hx := ite hnx (intBin_neg.comp hx0) hx0
  have hy := ite hny (intBin_neg.comp hy0) hy0
  exact hx.prod hy

theorem d4_det_polyTime : ComputableInPolyTime D4.det encD4 encIntBin := by
  have hp := bool_xor_polyTime (bool_xor_polyTime encD4_swap encD4_negX) encD4_negY
  have h := ite hp
    (const (encIn := encD4) (encOut := encIntBin) (-1))
    (const (encIn := encD4) (encOut := encIntBin) 1)
  have heq : (fun g : D4 => if xor (xor g.swap g.negX) g.negY then (-1 : ℤ) else 1) = D4.det := by
    funext ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> rfl
  rwa [heq] at h

theorem d4_toNat_polyTime : ComputableInPolyTime D4.toNat encD4 encNat := by
  have h1 := ite encD4_swap
    (const (encIn := encD4) (encOut := encNat) 4)
    (const (encIn := encD4) (encOut := encNat) 0)
  have h2 := ite encD4_negX
    (const (encIn := encD4) (encOut := encNat) 2)
    (const (encIn := encD4) (encOut := encNat) 0)
  have h3 := ite encD4_negY
    (const (encIn := encD4) (encOut := encNat) 1)
    (const (encIn := encD4) (encOut := encNat) 0)
  exact binary_add' (binary_add' h1 h2) h3

/-- **Polynomial-Time Reduction to Primitive Direction Vector** (`primitiveDir`). -/
theorem primitiveDir_polyTime :
    ComputableInPolyTime primitiveDir encIntPair encIntPair := by
  have hvx : ComputableInPolyTime (fun v : ℤ × ℤ => v.1) encIntPair encIntBin :=
    fst encIntBin encIntBin
  have hvy : ComputableInPolyTime (fun v : ℤ × ℤ => v.2) encIntPair encIntBin :=
    snd encIntBin encIntBin
  have hg : ComputableInPolyTime (fun v : ℤ × ℤ => Int.gcd v.1 v.2) encIntPair encNat :=
    binary_gcd' (intBin_natAbs.comp hvx) (intBin_natAbs.comp hvy)
  have hgz : ComputableInPolyTime (fun v : ℤ × ℤ => decide (Int.gcd v.1 v.2 = 0))
      encIntPair encBool :=
    decide_eq' hg (const (encIn := encIntPair) (encOut := encNat) 0)
  have hgZ := intBin_natCast.comp hg
  exact ite_decide hgz
    (const (encIn := encIntPair) (encOut := encIntPair) (0, 0))
    ((intBin_div' hvx hgZ).prod (intBin_div' hvy hgZ))

theorem octSegment_endPt_polyTime :
    ComputableInPolyTime OctSegment.endPt encOctSegment encIntPair := by
  have hst := encOctSegment_startPt
  have hgl := intBin_natCast.comp encOctSegment_gridLen
  have hdv := mirrorKind_dirVec_polyTime.comp encOctSegment_kind
  have hx := intBin_add' ((fst encIntBin encIntBin).comp hst)
    (intBin_mul' hgl ((fst encIntBin encIntBin).comp hdv))
  have hy := intBin_add' ((snd encIntBin encIntBin).comp hst)
    (intBin_mul' hgl ((snd encIntBin encIntBin).comp hdv))
  exact hx.prod hy

theorem octSegment_mirrorOffset_polyTime :
    ComputableInPolyTime (fun s : OctSegment => s.mirror.offset) encOctSegment encIntBin := by
  have hpx := (fst encIntBin encIntBin).comp encOctSegment_startPt
  have hpy := (snd encIntBin encIntBin).comp encOctSegment_startPt
  have h := mirrorKind_case encOctSegment_kind hpy hpx (intBin_sub' hpy hpx) (intBin_add' hpx hpy)
  dsimp only [Function.comp_def] at h
  have heq : (fun s : OctSegment => match s.kind with
      | .horizontal => s.startPt.2
      | .vertical => s.startPt.1
      | .diagPos => s.startPt.2 - s.startPt.1
      | .diagNeg => s.startPt.1 + s.startPt.2) = fun s => s.mirror.offset := by
    funext s; rfl
  rwa [heq] at h

theorem octSegment_isReflectiveFor_polyTime :
    ComputableInPolyTime (fun p : OctSegment × (ℤ × ℤ) => p.1.isReflectiveFor p.2)
      (encPair encOctSegment encIntPair) encBool := by
  have hs := fst encOctSegment encIntPair
  have hv := snd encOctSegment encIntPair
  have hnv := mirrorKind_normalVec_polyTime.comp (encOctSegment_kind.comp hs)
  have hdot := intBin_add'
    (intBin_mul' ((fst encIntBin encIntBin).comp hv) ((fst encIntBin encIntBin).comp hnv))
    (intBin_mul' ((snd encIntBin encIntBin).comp hv) ((snd encIntBin encIntBin).comp hnv))
  exact ite_decide
    (intBin_lt' hdot (const (encIn := encPair encOctSegment encIntPair) (encOut := encIntBin) 0))
    (encOctSegment_reflectPos.comp hs)
    (encOctSegment_reflectNeg.comp hs)

/-! ### Transverse Coordinates `kappaInt`, `kappaReflectShift`, and `segPtOfKappa` -/

theorem kappaInt_polyTime :
    ComputableInPolyTime (fun p : ((ℤ × ℤ) × D4) × (ℤ × ℤ) => kappaInt p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair encD4) encIntPair) encIntBin := by
  have hv0 := (fst encIntPair encD4).comp (fst (encPair encIntPair encD4) encIntPair)
  have hg := (snd encIntPair encD4).comp (fst (encPair encIntPair encD4) encIntPair)
  have hp := snd (encPair encIntPair encD4) encIntPair
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hcross := intBin_sub'
    (intBin_mul' ((fst encIntBin encIntBin).comp hp) ((snd encIntBin encIntBin).comp hv))
    (intBin_mul' ((snd encIntBin encIntBin).comp hp) ((fst encIntBin encIntBin).comp hv))
  exact intBin_mul' (d4_det_polyTime.comp hg) hcross

theorem kappaReflectShift_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × OctSegment) × D4 => kappaReflectShift p.1.1 p.1.2.mirror p.2)
      (encPair (encPair encIntPair encOctSegment) encD4) encIntBin := by
  let encIn := encPair (encPair encIntPair encOctSegment) encD4
  have hv0 := (fst encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hs := (snd encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hg := snd (encPair encIntPair encOctSegment) encD4
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hvx := (fst encIntBin encIntBin).comp hv
  have hvy := (snd encIntBin encIntBin).comp hv
  have hc := octSegment_mirrorOffset_polyTime.comp hs
  have htwo : ComputableInPolyTime (fun _ : ((ℤ × ℤ) × OctSegment) × D4 => (2 : ℤ))
      encIn encIntBin := const 2
  have hbody := mirrorKind_case (encOctSegment_kind.comp hs)
    (intBin_mul' (intBin_mul' htwo hc) hvx)
    (intBin_neg.comp (intBin_mul' (intBin_mul' htwo hc) hvy))
    (intBin_mul' hc (intBin_add' hvx hvy))
    (intBin_mul' hc (intBin_sub' hvx hvy))
  exact intBin_mul' (d4_det_polyTime.comp hg) hbody

theorem segStep_polyTime :
    ComputableInPolyTime (fun p : ((ℤ × ℤ) × OctSegment) × D4 => segStep p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair encOctSegment) encD4) encNat := by
  have hv0 := (fst encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hs := (snd encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hg := snd (encPair encIntPair encOctSegment) encD4
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hd := mirrorKind_dirVec_polyTime.comp (encOctSegment_kind.comp hs)
  have hcross := intBin_sub'
    (intBin_mul' ((fst encIntBin encIntBin).comp hd) ((snd encIntBin encIntBin).comp hv))
    (intBin_mul' ((snd encIntBin encIntBin).comp hd) ((fst encIntBin encIntBin).comp hv))
  exact intBin_natAbs.comp hcross

theorem segCount_polyTime :
    ComputableInPolyTime (fun p : ((ℤ × ℤ) × OctSegment) × D4 => segCount p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair encOctSegment) encD4) encNat := by
  let encIn := encPair (encPair encIntPair encOctSegment) encD4
  have hs := (snd encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hst := segStep_polyTime
  exact ite_decide (decide_eq' hst (const (encIn := encIn) (encOut := encNat) 0))
    (const (encIn := encIn) (encOut := encNat) 0)
    (binary_sub' (binary_mul' (encOctSegment_gridLen.comp hs) hst)
      (const (encIn := encIn) (encOut := encNat) 1))

theorem segKappaLo_polyTime :
    ComputableInPolyTime (fun p : ((ℤ × ℤ) × OctSegment) × D4 => segKappaLo p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair encOctSegment) encD4) encIntBin := by
  have hv0 := (fst encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hs := (snd encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hg := snd (encPair encIntPair encOctSegment) encD4
  have hka := kappaInt_polyTime.comp ((hv0.prod hg).prod (encOctSegment_startPt.comp hs))
  have hkb := kappaInt_polyTime.comp ((hv0.prod hg).prod (octSegment_endPt_polyTime.comp hs))
  exact intBin_min' hka hkb

theorem segKappaHi_polyTime :
    ComputableInPolyTime (fun p : ((ℤ × ℤ) × OctSegment) × D4 => segKappaHi p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair encOctSegment) encD4) encIntBin := by
  have hv0 := (fst encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hs := (snd encIntPair encOctSegment).comp (fst (encPair encIntPair encOctSegment) encD4)
  have hg := snd (encPair encIntPair encOctSegment) encD4
  have hka := kappaInt_polyTime.comp ((hv0.prod hg).prod (encOctSegment_startPt.comp hs))
  have hkb := kappaInt_polyTime.comp ((hv0.prod hg).prod (octSegment_endPt_polyTime.comp hs))
  exact intBin_max' hka hkb

theorem segPtOfKappa_polyTime :
    ComputableInPolyTime
      (fun p : (((ℤ × ℤ) × OctSegment) × D4) × ℤ => segPtOfKappa p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIntPair encOctSegment) encD4) encIntBin) encRatPt := by
  let encIn := encPair (encPair (encPair encIntPair encOctSegment) encD4) encIntBin
  have hp1 := fst (encPair (encPair encIntPair encOctSegment) encD4) encIntBin
  have hκ := snd (encPair (encPair encIntPair encOctSegment) encD4) encIntBin
  have hv0 := (fst encIntPair encOctSegment).comp
    ((fst (encPair encIntPair encOctSegment) encD4).comp hp1)
  have hs := (snd encIntPair encOctSegment).comp
    ((fst (encPair encIntPair encOctSegment) encD4).comp hp1)
  have hg := (snd (encPair encIntPair encOctSegment) encD4).comp hp1
  have hstPt := encOctSegment_startPt.comp hs
  have henPt := octSegment_endPt_polyTime.comp hs
  have hka := kappaInt_polyTime.comp ((hv0.prod hg).prod hstPt)
  have hkb := kappaInt_polyTime.comp ((hv0.prod hg).prod henPt)
  have hden := intBin_natAbs.comp (intBin_sub' hkb hka)
  have hdenZ := intBin_natCast.comp hden
  have hnum := ite_decide (intBin_lt' hka hkb) (intBin_sub' hκ hka) (intBin_sub' hka hκ)
  have hdx := intBin_sub' ((fst encIntBin encIntBin).comp henPt)
    ((fst encIntBin encIntBin).comp hstPt)
  have hdy := intBin_sub' ((snd encIntBin encIntBin).comp henPt)
    ((snd encIntBin encIntBin).comp hstPt)
  have hnx := intBin_add' (intBin_mul' ((fst encIntBin encIntBin).comp hstPt) hdenZ)
    (intBin_mul' hnum hdx)
  have hny := intBin_add' (intBin_mul' ((snd encIntBin encIntBin).comp hstPt) hdenZ)
    (intBin_mul' hnum hdy)
  have hraw := ite_decide
    (binary_lt' (const (encIn := encIn) (encOut := encNat) 0) hden)
    ((hnx.prod hny).prod hden)
    (hstPt.prod (const (encIn := encIn) (encOut := encNat) 1))
  dsimp only [Function.comp_def] at hraw
  refine of_enc_eq hraw fun p => ?_
  rw [encRatPt_apply]
  rw [segPtOfKappa_eq]
  dsimp only
  split_ifs <;> rfl

/-! ### Exact Integer-Arithmetic Ray Shooter in Polynomial Time -/

theorem rayHitGridPt_polyTime :
    ComputableInPolyTime
      (fun p : ((RatPt × (ℤ × ℤ)) × (ℤ × ℤ)) × HitKind =>
        rayHitGridPt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatPt encIntPair) encIntPair) encHitKind)
      (encOption encHitCandidate) := by
  let encIn := encPair (encPair (encPair encRatPt encIntPair) encIntPair) encHitKind
  have hp1 := fst (encPair (encPair encRatPt encIntPair) encIntPair) encHitKind
  have hp11 := (fst (encPair encRatPt encIntPair) encIntPair).comp hp1
  have ho := (fst encRatPt encIntPair).comp hp11
  have hv := (snd encRatPt encIntPair).comp hp11
  have he := (snd (encPair encRatPt encIntPair) encIntPair).comp hp1
  have hk := snd (encPair (encPair encRatPt encIntPair) encIntPair) encHitKind
  have hox := encRatPt_numX.comp ho
  have hoy := encRatPt_numY.comp ho
  have hod := encRatPt_den.comp ho
  have hodZ := intBin_natCast.comp hod
  have hvx := (fst encIntBin encIntBin).comp hv
  have hvy := (snd encIntBin encIntBin).comp hv
  have hex := (fst encIntBin encIntBin).comp he
  have hey := (snd encIntBin encIntBin).comp he
  have hdx := intBin_sub' (intBin_mul' hex hodZ) hox
  have hdy := intBin_sub' (intBin_mul' hey hodZ) hoy
  have hcol := decide_eq' (intBin_mul' hdx hvy) (intBin_mul' hdy hvx)
  have hnum := intBin_add' (intBin_mul' hdx hvx) (intBin_mul' hdy hvy)
  have hv2 := intBin_toNat.comp (intBin_add' (intBin_mul' hvx hvx) (intBin_mul' hvy hvy))
  have hden := binary_mul' hod hv2
  have hcand := (optionSome encHitCandidate).comp (encHitCandidate_mk hnum hden hk)
  have hnone : ComputableInPolyTime
      (fun _ : ((RatPt × (ℤ × ℤ)) × (ℤ × ℤ)) × HitKind => (none : Option HitCandidate))
      encIn (encOption encHitCandidate) := const none
  exact ite_decide hcol
    (ite_decide (intBin_lt' (const (encIn := encIn) (encOut := encIntBin) 0) hnum) hcand hnone)
    hnone

theorem pickCloserHit_polyTime :
    ComputableInPolyTime (fun p : Option HitCandidate × Option HitCandidate =>
        pickCloserHit p.1 p.2)
      (encPair (encOption encHitCandidate) (encOption encHitCandidate))
      (encOption encHitCandidate) := by
  let encIn := encPair (encOption encHitCandidate) (encOption encHitCandidate)
  have ha := fst (encOption encHitCandidate) (encOption encHitCandidate)
  have hb := snd (encOption encHitCandidate) (encOption encHitCandidate)
  have hbody1 : ComputableInPolyTime
      (fun p : (Option HitCandidate × Option HitCandidate) × HitCandidate =>
        Option.elim p.1.2 (some p.2) fun h₂ =>
          let lhs := p.2.tNum * (h₂.tDen : ℤ)
          let rhs := h₂.tNum * (p.2.tDen : ℤ)
          if lhs < rhs then some p.2
          else if rhs < lhs then some h₂
          else if (hitKindToTuple p.2.kind).1.1 = false ∧
              (hitKindToTuple p.2.kind).1.2 = false then some h₂
          else some p.2)
      (encPair encIn encHitCandidate) (encOption encHitCandidate) := by
    let encM := encPair encIn encHitCandidate
    have hb' : ComputableInPolyTime
        (fun p : (Option HitCandidate × Option HitCandidate) × HitCandidate => p.1.2)
        encM (encOption encHitCandidate) := hb.comp (fst encIn encHitCandidate)
    have hh1' : ComputableInPolyTime
        (fun p : (Option HitCandidate × Option HitCandidate) × HitCandidate => p.2)
        encM encHitCandidate := snd encIn encHitCandidate
    have hbody2 : ComputableInPolyTime
        (fun q : ((Option HitCandidate × Option HitCandidate) × HitCandidate) × HitCandidate =>
          let h₁ := q.1.2
          let h₂ := q.2
          let lhs := h₁.tNum * (h₂.tDen : ℤ)
          let rhs := h₂.tNum * (h₁.tDen : ℤ)
          if lhs < rhs then some h₁
          else if rhs < lhs then some h₂
          else if (hitKindToTuple h₁.kind).1.1 = false ∧
              (hitKindToTuple h₁.kind).1.2 = false then some h₂
          else some h₁)
        (encPair encM encHitCandidate) (encOption encHitCandidate) := by
      let encN := encPair encM encHitCandidate
      have hh1 := (snd encIn encHitCandidate).comp (fst encM encHitCandidate)
      have hh2 := snd encM encHitCandidate
      have hlhs := intBin_mul' (encHitCandidate_tNum.comp hh1)
        (intBin_natCast.comp (encHitCandidate_tDen.comp hh2))
      have hrhs := intBin_mul' (encHitCandidate_tNum.comp hh2)
        (intBin_natCast.comp (encHitCandidate_tDen.comp hh1))
      have htag := (fst (encPair encBool encBool) _).comp
        (encHitKind_unpack.comp (encHitCandidate_kind.comp hh1))
      have hseg := decide_and
        (decide_eq' ((fst encBool encBool).comp htag)
          (const (encIn := encN) (encOut := encBool) false))
        (decide_eq' ((snd encBool encBool).comp htag)
          (const (encIn := encN) (encOut := encBool) false))
      exact ite_decide (intBin_lt' hlhs hrhs) ((optionSome encHitCandidate).comp hh1)
        (ite_decide (intBin_lt' hrhs hlhs) ((optionSome encHitCandidate).comp hh2)
          (ite_decide hseg ((optionSome encHitCandidate).comp hh2)
            ((optionSome encHitCandidate).comp hh1)))
    exact optionElimWithInput
      (body := fun (p : (Option HitCandidate × Option HitCandidate) × HitCandidate)
          (h₂ : HitCandidate) =>
        let lhs := p.2.tNum * (h₂.tDen : ℤ)
        let rhs := h₂.tNum * (p.2.tDen : ℤ)
        if lhs < rhs then some p.2
        else if rhs < lhs then some h₂
        else if (hitKindToTuple p.2.kind).1.1 = false ∧
            (hitKindToTuple p.2.kind).1.2 = false then some h₂
        else some p.2)
      hb' ((optionSome encHitCandidate).comp hh1') hbody2
  have hres := optionElimWithInput
    (body := fun (p : Option HitCandidate × Option HitCandidate) (h₁ : HitCandidate) =>
      Option.elim p.2 (some h₁) fun h₂ =>
        let lhs := h₁.tNum * (h₂.tDen : ℤ)
        let rhs := h₂.tNum * (h₁.tDen : ℤ)
        if lhs < rhs then some h₁
        else if rhs < lhs then some h₂
        else if (hitKindToTuple h₁.kind).1.1 = false ∧
            (hitKindToTuple h₁.kind).1.2 = false then some h₂
        else some h₁)
    ha hb hbody1
  have heq : (fun p : Option HitCandidate × Option HitCandidate =>
      Option.elim p.1 p.2 fun h₁ =>
        Option.elim p.2 (some h₁) fun h₂ =>
          let lhs := h₁.tNum * (h₂.tDen : ℤ)
          let rhs := h₂.tNum * (h₁.tDen : ℤ)
          if lhs < rhs then some h₁
          else if rhs < lhs then some h₂
          else if (hitKindToTuple h₁.kind).1.1 = false ∧
              (hitKindToTuple h₁.kind).1.2 = false then some h₂
          else some h₁) =
      fun p => pickCloserHit p.1 p.2 := by
    funext ⟨a, b⟩
    cases a with
    | none => rfl
    | some h₁ =>
      cases b with
      | none => rfl
      | some h₂ =>
        simp only [Option.elim, pickCloserHit_some]
        cases h₁.kind <;> simp [hitKindToTuple]
  rwa [heq] at hres

theorem rayHitSegment_polyTime :
    ComputableInPolyTime
      (fun p : ((RatPt × (ℤ × ℤ)) × ℕ) × OctSegment =>
        rayHitSegment p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatPt encIntPair) encNat) encOctSegment)
      (encOption encHitCandidate) := by
  let encIn := encPair (encPair (encPair encRatPt encIntPair) encNat) encOctSegment
  have hp1 := fst (encPair (encPair encRatPt encIntPair) encNat) encOctSegment
  have hp11 := (fst (encPair encRatPt encIntPair) encNat).comp hp1
  have ho := (fst encRatPt encIntPair).comp hp11
  have hv := (snd encRatPt encIntPair).comp hp11
  have hidx := (snd (encPair encRatPt encIntPair) encNat).comp hp1
  have hs := snd (encPair (encPair encRatPt encIntPair) encNat) encOctSegment
  have hox := encRatPt_numX.comp ho
  have hoy := encRatPt_numY.comp ho
  have hod := encRatPt_den.comp ho
  have hodZ := intBin_natCast.comp hod
  have hvx := (fst encIntBin encIntBin).comp hv
  have hvy := (snd encIntBin encIntBin).comp hv
  have hn := mirrorKind_normalVec_polyTime.comp (encOctSegment_kind.comp hs)
  have hnx := (fst encIntBin encIntBin).comp hn
  have hny := (snd encIntBin encIntBin).comp hn
  have hvn := intBin_add' (intBin_mul' hvx hnx) (intBin_mul' hvy hny)
  have hstPt := encOctSegment_startPt.comp hs
  have henPt := octSegment_endPt_polyTime.comp hs
  have hpar := pickCloserHit_polyTime.comp
    ((rayHitGridPt_polyTime.comp (((ho.prod hv).prod hstPt).prod (encHitKind_endpoint hstPt))).prod
      (rayHitGridPt_polyTime.comp (((ho.prod hv).prod henPt).prod (encHitKind_endpoint henPt))))
  have hdistN := intBin_sub'
    (intBin_mul' (octSegment_mirrorOffset_polyTime.comp hs) hodZ)
    (intBin_add' (intBin_mul' hox hnx) (intBin_mul' hoy hny))
  have htNum := ite_decide
    (intBin_lt' (const (encIn := encIn) (encOut := encIntBin) 0) hvn)
    hdistN (intBin_neg.comp hdistN)
  have htDen := binary_mul' hod (intBin_natAbs.comp hvn)
  have hoCross := intBin_sub' (intBin_mul' hox hvy) (intBin_mul' hoy hvx)
  have haCross := intBin_mul'
    (intBin_sub' (intBin_mul' ((fst encIntBin encIntBin).comp hstPt) hvy)
      (intBin_mul' ((snd encIntBin encIntBin).comp hstPt) hvx)) hodZ
  have hbCross := intBin_mul'
    (intBin_sub' (intBin_mul' ((fst encIntBin encIntBin).comp henPt) hvy)
      (intBin_mul' ((snd encIntBin encIntBin).comp henPt) hvx)) hodZ
  have hnone : ComputableInPolyTime
      (fun _ : ((RatPt × (ℤ × ℤ)) × ℕ) × OctSegment => (none : Option HitCandidate))
      encIn (encOption encHitCandidate) := const none
  have htrans := ite_decide
    (intBin_lt' (const (encIn := encIn) (encOut := encIntBin) 0) htNum)
    (ite_decide (decide_eq' hoCross haCross)
      ((optionSome encHitCandidate).comp
        (encHitCandidate_mk htNum htDen (encHitKind_endpoint hstPt)))
      (ite_decide (decide_eq' hoCross hbCross)
        ((optionSome encHitCandidate).comp
          (encHitCandidate_mk htNum htDen (encHitKind_endpoint henPt)))
        (ite_decide
          (decide_and (intBin_lt' (intBin_min' haCross hbCross) hoCross)
            (intBin_lt' hoCross (intBin_max' haCross hbCross)))
          ((optionSome encHitCandidate).comp
            (encHitCandidate_mk htNum htDen (encHitKind_segInterior hidx)))
          hnone)))
    hnone
  exact ite_decide (decide_eq' hvn (const (encIn := encIn) (encOut := encIntBin) 0)) hpar htrans

private theorem pickCloserHit_eq_left_or_right (a b : Option HitCandidate) :
    pickCloserHit a b = a ∨ pickCloserHit a b = b := by
  cases a with
  | none => right; rfl
  | some h₁ =>
    cases b with
    | none => left; rfl
    | some h₂ =>
      simp only [pickCloserHit_some]
      split_ifs
      · left; rfl
      · right; rfl
      · cases h₁.kind <;> simp

private theorem shootRaySegs_eq_foldl_map (o : RatPt) (v : ℤ × ℤ) :
    ∀ (l : List OctSegment) (base : ℕ),
      shootRaySegs o v base l =
        (((l.zipIdx base).reverse).map (fun p => rayHitSegment o v p.2 p.1)).foldl
          (fun acc cand => pickCloserHit cand acc) none := by
  intro l
  induction l with
  | nil => intro base; rfl
  | cons s rest ih =>
    intro base
    simp only [shootRaySegs_cons, List.zipIdx_cons, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (base + 1)]

theorem shootRaySegs_polyTime :
    ComputableInPolyTime
      (fun p : (RatPt × (ℤ × ℤ)) × List OctSegment => shootRaySegs p.1.1 p.1.2 0 p.2)
      (encPair (encPair encRatPt encIntPair) (encList encOctSegment))
      (encOption encHitCandidate) := by
  let encIn := encPair (encPair encRatPt encIntPair) (encList encOctSegment)
  have hrevZip : ComputableInPolyTime
      (fun p : (RatPt × (ℤ × ℤ)) × List OctSegment => (p.2.zipIdx).reverse)
      encIn (encList (encPair encOctSegment encUnary)) :=
    (listReverse (encPair encOctSegment encUnary)).comp
      ((zipIdx encOctSegment).comp (snd (encPair encRatPt encIntPair) (encList encOctSegment)))
  have hmapBody : ComputableInPolyTime
      (fun q : (RatPt × (ℤ × ℤ)) × (OctSegment × ℕ) =>
        rayHitSegment q.1.1 q.1.2 q.2.2 q.2.1)
      (encPair (encPair encRatPt encIntPair) (encPair encOctSegment encUnary))
      (encOption encHitCandidate) := by
    have hov := fst (encPair encRatPt encIntPair) (encPair encOctSegment encUnary)
    have hs := (fst encOctSegment encUnary).comp
      (snd (encPair encRatPt encIntPair) (encPair encOctSegment encUnary))
    have hidx := unary_to_binary.comp ((snd encOctSegment encUnary).comp
      (snd (encPair encRatPt encIntPair) (encPair encOctSegment encUnary)))
    exact rayHitSegment_polyTime.comp ((hov.prod hidx).prod hs)
  have hcands : ComputableInPolyTime
      (fun p : (RatPt × (ℤ × ℤ)) × List OctSegment =>
        ((p.2.zipIdx).reverse).map (fun q => rayHitSegment p.1.1 p.1.2 q.2 q.1))
      encIn (encList (encOption encHitCandidate)) :=
    mapWith hmapBody (fst (encPair encRatPt encIntPair) (encList encOctSegment)) hrevZip
  have hfold : ComputableInPolyTime
      (fun l : List (Option HitCandidate) =>
        l.foldl (fun acc cand => pickCloserHit cand acc) none)
      (encList (encOption encHitCandidate)) (encOption encHitCandidate) := by
    have hstep : ComputableInPolyTime
        (fun q : Option HitCandidate × Option HitCandidate => pickCloserHit q.2 q.1)
        (encPair (encOption encHitCandidate) (encOption encHitCandidate))
        (encOption encHitCandidate) :=
      pickCloserHit_polyTime.comp ((snd _ _).prod (fst _ _))
    exact (foldl_spec (encIn := encList (encOption encHitCandidate))
      (encA := encOption encHitCandidate) (encB := encOption encHitCandidate)
      (encL := encList (encOption encHitCandidate))
      (list := fun l => l) (init := fun _ => none)
      (step := fun acc cand => pickCloserHit cand acc)
      id' (const none) hstep
      (invariant := fun l _ acc => acc = none ∨ acc ∈ l)
      (fun _ => Or.inl rfl)
      (fun l pref acc a hpref hinv => by
        rcases pickCloserHit_eq_left_or_right a acc with h | h
        · rw [h]; right; exact hpref.subset (List.mem_append_right _ List.mem_cons_self)
        · rw [h]; exact hinv)
      (size := fun l => (encList (encOption encHitCandidate) l).length + 1)
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
      (fun l _ acc _ hinv => by
        rcases hinv with rfl | hmem
        · simp [encOption_none]
        · exact Nat.le_succ_of_le (SizedListEncoding.length_elem_le
            (encA := encOption encHitCandidate) (encL := encList (encOption encHitCandidate))
            l acc hmem))).1
  have hcomp := hfold.comp hcands
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun p : (RatPt × (ℤ × ℤ)) × List OctSegment =>
      (((p.2.zipIdx).reverse).map (fun q => rayHitSegment p.1.1 p.1.2 q.2 q.1)).foldl
        (fun acc cand => pickCloserHit cand acc) none) =
      fun p => shootRaySegs p.1.1 p.1.2 0 p.2 := by
    funext ⟨⟨o, v⟩, segs⟩
    exact (shootRaySegs_eq_foldl_map o v segs 0).symm
  rwa [heq] at hcomp

/-- **Multi-Tape TM Polynomial-Time Computability of `shootRayExact`**. -/
theorem shootRayExact_polyTime :
    ComputableInPolyTime
      (fun p : ((List OctSegment × (ℤ × ℤ)) × Bool) × (RatPt × (ℤ × ℤ)) =>
        shootRayExact p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encList encOctSegment) encIntPair) encBool)
        (encPair encRatPt encIntPair))
      (encOption encHitCandidate) := by
  let encIn := encPair (encPair (encPair (encList encOctSegment) encIntPair) encBool)
    (encPair encRatPt encIntPair)
  have hp1 := fst (encPair (encPair (encList encOctSegment) encIntPair) encBool)
    (encPair encRatPt encIntPair)
  have hp11 := (fst (encPair (encList encOctSegment) encIntPair) encBool).comp hp1
  have hsegs := (fst (encList encOctSegment) encIntPair).comp hp11
  have hstartPt := (snd (encList encOctSegment) encIntPair).comp hp11
  have hcs := (snd (encPair (encList encOctSegment) encIntPair) encBool).comp hp1
  have hov := snd (encPair (encPair (encList encOctSegment) encIntPair) encBool)
    (encPair encRatPt encIntPair)
  have hsegHit := shootRaySegs_polyTime.comp (hov.prod hsegs)
  have hstHit := rayHitGridPt_polyTime.comp
    ((hov.prod hstartPt).prod (const (encIn := encIn) (encOut := encHitKind) HitKind.startPt))
  exact ite hcs (pickCloserHit_polyTime.comp (hstHit.prod hsegHit)) hsegHit

end

end Papers.arxiv_2206_11413
