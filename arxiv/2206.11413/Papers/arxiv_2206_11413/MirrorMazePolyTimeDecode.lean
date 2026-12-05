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

public import Papers.arxiv_2206_11413.MirrorMazePolyTimeSteps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Block Indexing, Slot Decoding, and Interval Sorting for Mirror Mazes

This module proves multi-tape Turing-machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for the block-indexing, slot-decoding, sorting, and
gap-partitioning subroutines used by **Lemma 6** (`mazeToPartialIET`) and **Theorem 7**
(`solveMirrorMaze`):

* `segTotalCount_polyTime`, `mazeTotalRange_polyTime`, `blockBase_polyTime`,
* `decodeSlot_polyTime`, `slotOrigin_polyTime`, `slotDir_polyTime`,
* `sortDedupInt_polyTime`, `gapIntervals_polyTime`.
-/

namespace Papers.arxiv_2206_11413

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Helper List & Lookup Combinators -/

/-- Default fallback segment used for totalized bounded list lookup (`List.getD`). -/
@[expose] def defaultOctSegment : OctSegment :=
  ⟨(0, 0), .horizontal, 1, Nat.one_pos, false, false⟩

theorem list_take_min_length {α : Type*} (l : List α) (i : ℕ) :
    l.take (min l.length i) = l.take i := by
  by_cases h : i ≤ l.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), List.take_length, List.take_of_length_le (by omega)]

theorem list_getElem?_eq_if_getD {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l[i]? = if i < l.length then some (l.getD (min l.length i) d) else none := by
  by_cases h : i < l.length
  · simp only [h, ↓reduceIte, List.getElem?_eq_getElem h, Nat.min_eq_right (Nat.le_of_lt h),
      List.getD, Option.getD_some]
  · simp only [h, ↓reduceIte, List.getElem?_eq_none (not_lt.mp h)]

theorem listCons_polyTime {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α}
    (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encA) :=
  (cons encA).comp (ha.prod hl)

theorem listAppend_polyTime {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l₁ l₂ : γ → List α}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (listAppend encA).comp (h₁.prod h₂)

/-! ### Block Offsets and Slot Decoding in Polynomial Time -/

theorem segTotalCount_polyTime :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × OctSegment => segTotalCount p.1 p.2)
      (encPair encIntPair encOctSegment) encNat := by
  let encIn := encPair encIntPair encOctSegment
  have hmap : ComputableInPolyTime
      (fun p : (ℤ × ℤ) × OctSegment => D4.all.map fun g => segCount p.1 p.2 g)
      encIn (encList encNat) := by
    refine mapConst D4.all fun g _ => ?_
    have hg := segCount_polyTime.comp (id'.prod (const (encIn := encIn) (encOut := encD4) g))
    dsimp only [Function.comp_def] at hg
    exact hg
  have h := binary_sum.comp hmap
  dsimp only [Function.comp_def] at h
  exact h

theorem mazeTotalRange_polyTime :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × List OctSegment => mazeTotalRange p.1 p.2)
      (encPair encIntPair (encList encOctSegment)) encNat := by
  let encIn := encPair encIntPair (encList encOctSegment)
  have hmap := mapWith segTotalCount_polyTime
    (fst encIntPair (encList encOctSegment)) (snd encIntPair (encList encOctSegment))
  exact binary_add' (const (encIn := encIn) (encOut := encNat) 1) (binary_sum.comp hmap)

private theorem d4_takeCountSum_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : (ℤ × ℤ) × OctSegment =>
        ((D4.all.take k).map fun g' => segCount p.1 p.2 g').sum)
      (encPair encIntPair encOctSegment) encNat := by
  let encIn := encPair encIntPair encOctSegment
  have hmap : ComputableInPolyTime
      (fun p : (ℤ × ℤ) × OctSegment => (D4.all.take k).map fun g' => segCount p.1 p.2 g')
      encIn (encList encNat) := by
    refine mapConst (D4.all.take k) fun g' _ => ?_
    have hg := segCount_polyTime.comp (id'.prod (const (encIn := encIn) (encOut := encD4) g'))
    dsimp only [Function.comp_def] at hg
    exact hg
  have h := binary_sum.comp hmap
  dsimp only [Function.comp_def] at h
  exact h

private theorem d4_prefixSum_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × OctSegment) × D4 =>
        ((D4.all.take p.2.toNat).map fun g' => segCount p.1.1 p.1.2 g').sum)
      (encPair (encPair encIntPair encOctSegment) encD4) encNat := by
  have hp1 := fst (encPair encIntPair encOctSegment) encD4
  have hg := snd (encPair encIntPair encOctSegment) encD4
  have hsw := encD4_swap.comp hg
  have hnx := encD4_negX.comp hg
  have hny := encD4_negY.comp hg
  have f0 := (d4_takeCountSum_polyTime 0).comp hp1
  have f1 := (d4_takeCountSum_polyTime 1).comp hp1
  have f2 := (d4_takeCountSum_polyTime 2).comp hp1
  have f3 := (d4_takeCountSum_polyTime 3).comp hp1
  have f4 := (d4_takeCountSum_polyTime 4).comp hp1
  have f5 := (d4_takeCountSum_polyTime 5).comp hp1
  have f6 := (d4_takeCountSum_polyTime 6).comp hp1
  have f7 := (d4_takeCountSum_polyTime 7).comp hp1
  have h := ite hsw (ite hnx (ite hny f7 f6) (ite hny f5 f4))
    (ite hnx (ite hny f3 f2) (ite hny f1 f0))
  dsimp only [Function.comp_def] at h
  have heq : (fun p : ((ℤ × ℤ) × OctSegment) × D4 =>
      if p.2.swap then
        if p.2.negX then
          if p.2.negY then ((D4.all.take 7).map fun g' => segCount p.1.1 p.1.2 g').sum
          else ((D4.all.take 6).map fun g' => segCount p.1.1 p.1.2 g').sum
        else if p.2.negY then ((D4.all.take 5).map fun g' => segCount p.1.1 p.1.2 g').sum
          else ((D4.all.take 4).map fun g' => segCount p.1.1 p.1.2 g').sum
      else if p.2.negX then
          if p.2.negY then ((D4.all.take 3).map fun g' => segCount p.1.1 p.1.2 g').sum
          else ((D4.all.take 2).map fun g' => segCount p.1.1 p.1.2 g').sum
        else if p.2.negY then ((D4.all.take 1).map fun g' => segCount p.1.1 p.1.2 g').sum
          else ((D4.all.take 0).map fun g' => segCount p.1.1 p.1.2 g').sum) =
      fun p => ((D4.all.take p.2.toNat).map fun g' => segCount p.1.1 p.1.2 g').sum := by
    funext ⟨⟨v₀, s⟩, ⟨sw, nx, ny⟩⟩
    cases sw <;> cases nx <;> cases ny <;> rfl
  rwa [heq] at h

theorem blockBase_polyTime :
    ComputableInPolyTime
      (fun p : (((ℤ × ℤ) × List OctSegment) × ℕ) × D4 =>
        blockBase p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encNat) encD4) encNat := by
  let encIn := encPair (encPair (encPair encIntPair (encList encOctSegment)) encNat) encD4
  have hp1 := fst (encPair (encPair encIntPair (encList encOctSegment)) encNat) encD4
  have hg := snd (encPair (encPair encIntPair (encList encOctSegment)) encNat) encD4
  have hp11 := (fst (encPair encIntPair (encList encOctSegment)) encNat).comp hp1
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hp11
  have hsegs := (snd encIntPair (encList encOctSegment)).comp hp11
  have hi := (snd (encPair encIntPair (encList encOctSegment)) encNat).comp hp1
  have hlenU := (length_list encOctSegment).comp hsegs
  have hlenB := unary_to_binary.comp hlenU
  have hiU := binary_min_unary' hlenU hi
  have htake := listTakeWithInput hsegs hiU
  have hpart1 := binary_sum.comp (mapWith segTotalCount_polyTime hv0 htake)
  have hget := listGetDWithInput hsegs hiU defaultOctSegment
  have hpart2 := ite_decide (binary_lt' hi hlenB)
    (d4_prefixSum_polyTime.comp ((hv0.prod hget).prod hg))
    (const (encIn := encIn) (encOut := encNat) 0)
  have hres := binary_add'
    (binary_add' (const (encIn := encIn) (encOut := encNat) 1) hpart1) hpart2
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : (((ℤ × ℤ) × List OctSegment) × ℕ) × D4 =>
      1 + ((p.1.1.2.take (min p.1.1.2.length p.1.2)).map (segTotalCount p.1.1.1)).sum +
        if p.1.2 < p.1.1.2.length then
          ((D4.all.take p.2.toNat).map fun g' =>
            segCount p.1.1.1 (p.1.1.2.getD (min p.1.1.2.length p.1.2) defaultOctSegment) g').sum
        else 0) =
      fun p => blockBase p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    funext ⟨⟨⟨v₀, segs⟩, i⟩, g⟩
    rw [blockBase_eq]
    rw [list_take_min_length, list_getElem?_eq_if_getD segs i defaultOctSegment]
    split_ifs <;> rfl
  rwa [heq] at hres

private theorem findDirSlot_const_polyTime (gs : List D4) :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × OctSegment) × ℕ => findDirSlot p.1.1 p.1.2 p.2 gs)
      (encPair (encPair encIntPair encOctSegment) encNat) (encPair encD4 encNat) := by
  let encIn := encPair (encPair encIntPair encOctSegment) encNat
  induction gs with
  | nil => exact const (encIn := encIn) (encOut := encPair encD4 encNat) (D4.id, 0)
  | cons g rest ih =>
    have hp1 := fst (encPair encIntPair encOctSegment) encNat
    have hr := snd (encPair encIntPair encOctSegment) encNat
    have hc := segCount_polyTime.comp (hp1.prod (const (encIn := encIn) (encOut := encD4) g))
    exact ite_decide (binary_lt' hr hc)
      ((const (encIn := encIn) (encOut := encD4) g).prod hr)
      (ih.comp (hp1.prod (binary_sub' hr hc)))

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private def findSegFoldStep (acc : Option ((OctSegment × ℕ) × ℕ) × ℕ)
    (item : (OctSegment × ℕ) × ℕ) : Option ((OctSegment × ℕ) × ℕ) × ℕ :=
  if acc.1.isSome then acc
  else if acc.2 < item.2 then (some (item.1, acc.2), 0)
  else (none, acc.2 - item.2)

private theorem findSegFoldStep_some (x : (OctSegment × ℕ) × ℕ) (rem : ℕ)
    (l : List ((OctSegment × ℕ) × ℕ)) :
    (l.foldl findSegFoldStep (some x, rem)).1 = some x := by
  induction l generalizing rem with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, findSegFoldStep, Option.isSome_some, ↓reduceIte]
    exact ih rem

private theorem findSegSlot_eq_foldl (v₀ : ℤ × ℤ) :
    ∀ (segs : List OctSegment) (base r : ℕ),
      findSegSlot v₀ base r segs =
        Option.elim
          ((((segs.zipIdx base).map (fun q => ((q.1, q.2), segTotalCount v₀ q.1))).foldl
            findSegFoldStep (none, r)).1)
          .start
          (fun found =>
            let (g, k) := findDirSlot v₀ found.1.1 found.2 D4.all
            .segSlot found.1.2 g (segKappaLo v₀ found.1.1 g + 1 + (k : ℤ))) := by
  intro segs
  induction segs with
  | nil => intro base r; rfl
  | cons s rest ih =>
    intro base r
    simp only [findSegSlot_cons, List.zipIdx_cons, List.map_cons, List.foldl_cons, findSegFoldStep,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : r < segTotalCount v₀ s
    · simp only [hlt, ↓reduceIte, findSegFoldStep_some, Option.elim]
    · simp only [hlt, ↓reduceIte]
      exact ih (base + 1) (r - segTotalCount v₀ s)

private theorem encSlotState_segSlot {α : Type} {encIn : α ↪ List Bool}
    {i : α → ℕ} {g : α → D4} {κ : α → ℤ}
    (hi : ComputableInPolyTime i encIn encNat)
    (hg : ComputableInPolyTime g encIn encD4)
    (hκ : ComputableInPolyTime κ encIn encIntBin) :
    ComputableInPolyTime (fun a => SlotState.segSlot (i a) (g a) (κ a)) encIn encSlotState :=
  of_enc_eq
    ((const (encIn := encIn) (encOut := encBool) true).prod ((hi.prod hg).prod hκ))
    (fun _ => encSlotState_apply _)

private theorem encSlotState_unpack :
    ComputableInPolyTime slotStateToTuple encSlotState
      (encPair encBool (encPair (encPair encNat encD4) encIntBin)) :=
  .of_eq fun st => (encSlotState_apply st).symm

private theorem findSegSlot_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ => findSegSlot p.1.1 0 p.2 p.1.2)
      (encPair (encPair encIntPair (encList encOctSegment)) encNat) encSlotState := by
  let encIn := encPair (encPair encIntPair (encList encOctSegment)) encNat
  let encItem := encPair (encPair encOctSegment encNat) encNat
  let encAcc := encPair (encOption (encPair (encPair encOctSegment encNat) encNat)) encNat
  have hp1 := fst (encPair encIntPair (encList encOctSegment)) encNat
  have hr := snd (encPair encIntPair (encList encOctSegment)) encNat
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hp1
  have hsegs := (snd encIntPair (encList encOctSegment)).comp hp1
  have hzip : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ => p.1.2.zipIdx)
      encIn (encList (encPair encOctSegment encUnary)) :=
    (zipIdx encOctSegment).comp hsegs
  have hmapBody : ComputableInPolyTime
      (fun q : (ℤ × ℤ) × (OctSegment × ℕ) => ((q.2.1, q.2.2), segTotalCount q.1 q.2.1))
      (encPair encIntPair (encPair encOctSegment encUnary)) encItem := by
    have qv0 := fst encIntPair (encPair encOctSegment encUnary)
    have qs := (fst encOctSegment encUnary).comp (snd encIntPair (encPair encOctSegment encUnary))
    have qi := unary_to_binary.comp
      ((snd encOctSegment encUnary).comp (snd encIntPair (encPair encOctSegment encUnary)))
    have h := (qs.prod qi).prod (segTotalCount_polyTime.comp (qv0.prod qs))
    dsimp only [Function.comp_def] at h
    exact h
  have hitems : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ =>
        p.1.2.zipIdx.map fun q => ((q.1, q.2), segTotalCount p.1.1 q.1))
      encIn (encList encItem) :=
    mapWith hmapBody hv0 hzip
  have hfold : ComputableInPolyTime
      (fun q : List ((OctSegment × ℕ) × ℕ) × ℕ => q.1.foldl findSegFoldStep (none, q.2))
      (encPair (encList encItem) encNat) encAcc := by
    let encF := encPair (encList encItem) encNat
    have hstep : ComputableInPolyTime
        (fun q : (Option ((OctSegment × ℕ) × ℕ) × ℕ) × ((OctSegment × ℕ) × ℕ) =>
          findSegFoldStep q.1 q.2)
        (encPair encAcc encItem) encAcc := by
      have hacc := fst encAcc encItem
      have hitem := snd encAcc encItem
      have hfound := (fst (encOption (encPair (encPair encOctSegment encNat) encNat)) encNat).comp
        hacc
      have hrem := (snd (encOption (encPair (encPair encOctSegment encNat) encNat)) encNat).comp
        hacc
      have hpair := (fst (encPair encOctSegment encNat) encNat).comp hitem
      have hc := (snd (encPair encOctSegment encNat) encNat).comp hitem
      exact ite (optionIsSome hfound) hacc
        (ite_decide (binary_lt' hrem hc)
          (((optionSome (encPair (encPair encOctSegment encNat) encNat)).comp
              (hpair.prod hrem)).prod
            (const (encIn := encPair encAcc encItem) (encOut := encNat) 0))
          ((const (encIn := encPair encAcc encItem)
              (encOut := encOption (encPair (encPair encOctSegment encNat) encNat)) none).prod
            (binary_sub' hrem hc)))
    exact (foldl_spec (encIn := encF) (encA := encItem) (encB := encAcc)
      (list := fun q => q.1) (init := fun q => (none, q.2)) (step := findSegFoldStep)
      (fst (encList encItem) encNat)
      ((const (encIn := encF)
          (encOut := encOption (encPair (encPair encOctSegment encNat) encNat)) none).prod
        (snd (encList encItem) encNat))
      hstep
      (invariant := fun q _ acc =>
        acc.2 ≤ q.2 ∧
        (acc.1 = none ∨ ∃ item ∈ q.1, ∃ rem' ≤ q.2, acc.1 = some (item.1, rem')))
      (fun _ => ⟨le_refl _, Or.inl rfl⟩)
      (fun q pref acc item hpref hinv => by
        simp only [findSegFoldStep]
        by_cases hs : acc.1.isSome = true
        · simp only [hs, ↓reduceIte]; exact hinv
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : acc.2 < item.2
          · simp only [hlt, ↓reduceIte]
            exact ⟨Nat.zero_le _, Or.inr ⟨item,
              hpref.subset (List.mem_append_right _ List.mem_cons_self), acc.2, hinv.1, rfl⟩⟩
          · simp only [hlt, ↓reduceIte]
            exact ⟨le_trans (Nat.sub_le _ _) hinv.1, Or.inl trivial⟩)
      (size := fun q => 10 * ((encF q).length + 1))
      (PolyBounded.of_forall_le 10 1 (fun _ => by simp))
      (fun q _ acc _ hinv => by
        set L := (encF q).length
        have hlistL : (encList encItem q.1).length ≤ L :=
          length_le_encPair_left (encList encItem) encNat q
        have hrL : (encNat q.2).length ≤ L :=
          length_le_encPair_right (encList encItem) encNat q
        have hremL : (encNat acc.2).length ≤ L := le_trans (length_encNat_le_of_le hinv.1) hrL
        have hoptL : (encOption (encPair (encPair encOctSegment encNat) encNat) acc.1).length ≤
            3 * L + 2 := by
          rcases hinv.2 with hnone | ⟨item, hmem, rem', hle, hsome⟩
          · rw [hnone, encOption_none, List.length_nil]; omega
          · rw [hsome, encOption_some, List.length_cons, length_encPair]
            dsimp only
            have hitemL : (encItem item).length ≤ L :=
              le_trans (SizedListEncoding.length_elem_le (encA := encItem)
                (encL := encList encItem) q.1 item hmem) hlistL
            have hpairL : (encPair encOctSegment encNat item.1).length ≤ L :=
              le_trans (length_le_encPair_left (encPair encOctSegment encNat) encNat item) hitemL
            have hrem'L : (encNat rem').length ≤ L := le_trans (length_encNat_le_of_le hle) hrL
            omega
        rw [length_encPair]
        omega)).1
  have hfoundOpt : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ =>
        ((p.1.2.zipIdx.map fun q => ((q.1, q.2), segTotalCount p.1.1 q.1)).foldl
          findSegFoldStep (none, p.2)).1)
      encIn (encOption (encPair (encPair encOctSegment encNat) encNat)) :=
    (fst (encOption (encPair (encPair encOctSegment encNat) encNat)) encNat).comp
      (hfold.comp (hitems.prod hr))
  have hbody : ComputableInPolyTime
      (fun q : (((ℤ × ℤ) × List OctSegment) × ℕ) × ((OctSegment × ℕ) × ℕ) =>
        let (g, k) := findDirSlot q.1.1.1 q.2.1.1 q.2.2 D4.all
        SlotState.segSlot q.2.1.2 g (segKappaLo q.1.1.1 q.2.1.1 g + 1 + (k : ℤ)))
      (encPair encIn (encPair (encPair encOctSegment encNat) encNat)) encSlotState := by
    let encB := encPair encIn (encPair (encPair encOctSegment encNat) encNat)
    have qv0 := hv0.comp (fst encIn (encPair (encPair encOctSegment encNat) encNat))
    have qf := snd encIn (encPair (encPair encOctSegment encNat) encNat)
    have qpair := (fst (encPair encOctSegment encNat) encNat).comp qf
    have qs := (fst encOctSegment encNat).comp qpair
    have qi := (snd encOctSegment encNat).comp qpair
    have qrem := (snd (encPair encOctSegment encNat) encNat).comp qf
    have hgk := (findDirSlot_const_polyTime D4.all).comp ((qv0.prod qs).prod qrem)
    have hg := (fst encD4 encNat).comp hgk
    have hk := (snd encD4 encNat).comp hgk
    have hlo := segKappaLo_polyTime.comp ((qv0.prod qs).prod hg)
    have hκ := intBin_add'
      (intBin_add' hlo (const (encIn := encB) (encOut := encIntBin) 1))
      (intBin_natCast.comp hk)
    exact encSlotState_segSlot qi hg hκ
  have hres := optionElimWithInput
    (body := fun (p : ((ℤ × ℤ) × List OctSegment) × ℕ) (found : (OctSegment × ℕ) × ℕ) =>
      let (g, k) := findDirSlot p.1.1 found.1.1 found.2 D4.all
      SlotState.segSlot found.1.2 g (segKappaLo p.1.1 found.1.1 g + 1 + (k : ℤ)))
    hfoundOpt (const (encIn := encIn) (encOut := encSlotState) SlotState.start) hbody
  have heq : (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ =>
      Option.elim
        ((p.1.2.zipIdx.map fun q => ((q.1, q.2), segTotalCount p.1.1 q.1)).foldl
          findSegFoldStep (none, p.2)).1
        SlotState.start
        (fun found =>
          let (g, k) := findDirSlot p.1.1 found.1.1 found.2 D4.all
          SlotState.segSlot found.1.2 g (segKappaLo p.1.1 found.1.1 g + 1 + (k : ℤ)))) =
      fun p => findSegSlot p.1.1 0 p.2 p.1.2 := by
    funext ⟨⟨v₀, segs⟩, r⟩
    exact (findSegSlot_eq_foldl v₀ segs 0 r).symm
  rwa [heq] at hres

theorem decodeSlot_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × ℕ => decodeSlot p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair (encList encOctSegment)) encNat) encSlotState := by
  let encIn := encPair (encPair encIntPair (encList encOctSegment)) encNat
  have hp1 := fst (encPair encIntPair (encList encOctSegment)) encNat
  have hu := snd (encPair encIntPair (encList encOctSegment)) encNat
  exact ite_decide (decide_eq' hu (const (encIn := encIn) (encOut := encNat) 0))
    (const (encIn := encIn) (encOut := encSlotState) SlotState.start)
    (findSegSlot_polyTime.comp
      (hp1.prod (binary_sub' hu (const (encIn := encIn) (encOut := encNat) 1))))

theorem slotOrigin_polyTime :
    ComputableInPolyTime (fun p : MirrorMaze × ℕ => slotOrigin p.1 p.2)
      (encPair encMirrorMaze encNat) encRatPt := by
  have hm := fst encMirrorMaze encNat
  have hu := snd encMirrorMaze encNat
  have hv0 := primitiveDir_polyTime.comp (encMirrorMaze_startDir.comp hm)
  have hsegs := encMirrorMaze_segments.comp hm
  have hstPt := encMirrorMaze_startPt.comp hm
  have hst := decodeSlot_polyTime.comp ((hv0.prod hsegs).prod hu)
  have htup := encSlotState_unpack.comp hst
  have htag := (fst encBool (encPair (encPair encNat encD4) encIntBin)).comp htup
  have hpay := (snd encBool (encPair (encPair encNat encD4) encIntBin)).comp htup
  have hi := (fst encNat encD4).comp ((fst (encPair encNat encD4) encIntBin).comp hpay)
  have hg := (snd encNat encD4).comp ((fst (encPair encNat encD4) encIntBin).comp hpay)
  have hκ := (snd (encPair encNat encD4) encIntBin).comp hpay
  have hlenU := (length_list encOctSegment).comp hsegs
  have hlenB := unary_to_binary.comp hlenU
  have hiU := binary_min_unary' hlenU hi
  have hget := listGetDWithInput hsegs hiU defaultOctSegment
  have hfb := ratPt_ofInt_polyTime.comp hstPt
  have hres := ite htag
    (ite_decide (binary_lt' hi hlenB)
      (segPtOfKappa_polyTime.comp (((hv0.prod hget).prod hg).prod hκ)) hfb)
    hfb
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : MirrorMaze × ℕ =>
      if (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).1 then
        if (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).2.1.1 <
            p.1.segments.length then
          segPtOfKappa (primitiveDir p.1.startDir)
            (p.1.segments.getD
              (min p.1.segments.length
                (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).2.1.1)
              defaultOctSegment)
            (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).2.1.2
            (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).2.2
        else RatPt.ofInt p.1.startPt
      else RatPt.ofInt p.1.startPt) =
      fun p => slotOrigin p.1 p.2 := by
    funext ⟨m, u⟩
    rw [slotOrigin_eq]
    dsimp only
    rcases hdec : decodeSlot (primitiveDir m.startDir) m.segments u with _ | ⟨i, g, κ⟩
    · simp only [slotStateToTuple_start, Bool.false_eq_true, ↓reduceIte]
    · simp only [slotStateToTuple_segSlot, ↓reduceIte,
        list_getElem?_eq_if_getD m.segments i defaultOctSegment]
      by_cases hlt : i < m.segments.length
      · simp only [hlt, ↓reduceIte, Nat.min_eq_right (le_of_lt hlt)]
      · simp only [hlt, ↓reduceIte]
  rwa [heq] at hres

theorem slotDir_polyTime :
    ComputableInPolyTime (fun p : MirrorMaze × ℕ => slotDir p.1 p.2)
      (encPair encMirrorMaze encNat) encD4 := by
  let encIn := encPair encMirrorMaze encNat
  have hm := fst encMirrorMaze encNat
  have hu := snd encMirrorMaze encNat
  have hv0 := primitiveDir_polyTime.comp (encMirrorMaze_startDir.comp hm)
  have hsegs := encMirrorMaze_segments.comp hm
  have hst := decodeSlot_polyTime.comp ((hv0.prod hsegs).prod hu)
  have htup := encSlotState_unpack.comp hst
  have htag := (fst encBool (encPair (encPair encNat encD4) encIntBin)).comp htup
  have hpay := (snd encBool (encPair (encPair encNat encD4) encIntBin)).comp htup
  have hg := (snd encNat encD4).comp ((fst (encPair encNat encD4) encIntBin).comp hpay)
  have hres := ite htag hg (const (encIn := encIn) (encOut := encD4) D4.id)
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : MirrorMaze × ℕ =>
      if (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).1 then
        (slotStateToTuple (decodeSlot (primitiveDir p.1.startDir) p.1.segments p.2)).2.1.2
      else D4.id) =
      fun p => slotDir p.1 p.2 := by
    funext ⟨m, u⟩
    rw [slotDir_eq]
    generalize hdec : decodeSlot (primitiveDir m.startDir) m.segments u = st
    cases st <;> rfl
  rwa [heq] at hres

/-! ### Sorting/Deduplicating Integer Splits & Gap Intervals -/

private def dedupStep (acc : List ℤ) (x : ℤ) : List ℤ :=
  if acc.isEmpty then [x]
  else if x = acc.headD 0 then acc
  else x :: acc

private theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℤ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ z, z ∈ l₁ ↔ z ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a = b ∨ a ∈ bs := List.mem_cons.mp ((hmem a).mp List.mem_cons_self)
        have hb : b = a ∨ b ∈ as := List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)
        rcases ha with rfl | habs
        · rfl
        · rcases hb with rfl | hbas
          · rfl
          · have h1 := h₂.1 a habs; have h2 := h₁.1 b hbas; omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun z => ?_
      constructor
      · intro hz
        have hne : z ≠ a := by have := h₁.1 z hz; omega
        exact (List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _ hz))).resolve_left hne
      · intro hz
        have hne : z ≠ a := by have := h₂.1 z hz; omega
        exact (List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem _ hz))).resolve_left hne

private theorem dedupStep_spec :
    ∀ (xs acc : List ℤ),
      xs.Pairwise (· ≤ ·) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ x ∈ xs, a ≤ x) →
      ((xs.foldl dedupStep acc).reverse).Pairwise (· < ·) ∧
      ∀ z, z ∈ (xs.foldl dedupStep acc).reverse ↔ z ∈ acc ∨ z ∈ xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ hacc _
    refine ⟨?_, fun z => by simp⟩
    rw [List.foldl_nil, List.pairwise_reverse]
    exact hacc
  | cons x rest ih =>
    intro acc hxs hacc hle
    rw [List.pairwise_cons] at hxs
    simp only [List.foldl_cons, dedupStep]
    cases acc with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hres := ih [x] hxs.2 (by simp) (fun a ha y hy => by
        simp only [List.mem_singleton] at ha; subst ha; exact hxs.1 y hy)
      refine ⟨hres.1, fun z => ?_⟩
      rw [hres.2]; simp [List.mem_cons]
    | cons h t =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      by_cases hxh : x = h
      · subst hxh
        simp only [↓reduceIte]
        have hres := ih (x :: t) hxs.2 hacc
          (fun a ha y hy => hle a ha y (List.mem_cons_of_mem _ hy))
        refine ⟨hres.1, fun z => ?_⟩
        rw [hres.2]; simp only [List.mem_cons]; tauto
      · simp only [hxh, ↓reduceIte]
        have hhx : h < x := by
          have h1 := hle h List.mem_cons_self x List.mem_cons_self; omega
        have hacc' : (x :: h :: t).Pairwise (· > ·) := by
          rw [List.pairwise_cons] at hacc ⊢
          refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hacc⟩
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact hhx
          · exact lt_trans (hacc.1 y hyt) hhx
        have hle' : ∀ a ∈ x :: h :: t, ∀ y ∈ rest, a ≤ y := by
          intro a ha y hy
          rcases List.mem_cons.mp ha with rfl | hat
          · exact hxs.1 y hy
          · exact hle a hat y (List.mem_cons_of_mem _ hy)
        have hres := ih (x :: h :: t) hxs.2 hacc' hle'
        refine ⟨hres.1, fun z => ?_⟩
        rw [hres.2]; simp only [List.mem_cons]; tauto

private theorem sortDedupInt_eq_foldl (l : List ℤ) :
    sortDedupInt l = ((l.insertionSort (· ≤ ·)).foldl dedupStep []).reverse := by
  have hpw : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) l
  have hperm := List.perm_insertionSort (· ≤ ·) l
  obtain ⟨h2, hmem2⟩ := dedupStep_spec (l.insertionSort (· ≤ ·)) [] hpw (by simp)
    (fun _ h => by cases h)
  refine pairwise_lt_eq_of_mem_iff (sortDedupInt_pairwise l) h2 fun z => ?_
  rw [mem_sortDedupInt_iff, hmem2]
  simp [hperm.mem_iff]

theorem sortDedupInt_polyTime :
    ComputableInPolyTime sortDedupInt (encList encIntBin) (encList encIntBin) := by
  have hsort : ComputableInPolyTime (fun l : List ℤ => l.insertionSort (· ≤ ·))
      (encList encIntBin) (encList encIntBin) := by
    refine insertionSortWithInput (encIn := encList encIntBin) (encA := encIntBin)
      (r := fun _ a b => a ≤ b) id' ?_
    exact intBin_le'
      ((snd (encList encIntBin) encIntBin).comp
        (fst (encPair (encList encIntBin) encIntBin) encIntBin))
      (snd (encPair (encList encIntBin) encIntBin) encIntBin)
  have hstep : ComputableInPolyTime (fun p : List ℤ × ℤ => dedupStep p.1 p.2)
      (encPair (encList encIntBin) encIntBin) (encList encIntBin) := by
    let encS := encPair (encList encIntBin) encIntBin
    have hacc := fst (encList encIntBin) encIntBin
    have hx := snd (encList encIntBin) encIntBin
    have hhead := listHeadDWithInput hacc (const (encIn := encS) (encOut := encIntBin) 0)
    have hnil := const (encIn := encS) (encOut := encList encIntBin) ([] : List ℤ)
    exact ite ((listIsEmpty' encIntBin).comp hacc) (listCons_polyTime hx hnil)
      (ite_decide (decide_eq' hx hhead) hacc (listCons_polyTime hx hacc))
  have hfold : ComputableInPolyTime (fun l : List ℤ => l.foldl dedupStep [])
      (encList encIntBin) (encList encIntBin) := by
    exact (foldl_spec (encIn := encList encIntBin) (encA := encIntBin) (encB := encList encIntBin)
      (list := fun l => l) (init := fun _ => []) (step := dedupStep)
      id' (const []) hstep
      (invariant := fun l pref acc => acc.length ≤ pref.length ∧ ∀ y ∈ acc, y ∈ l)
      (fun _ => ⟨le_refl _, fun _ h => by cases h⟩)
      (fun l pref acc x hpref hinv => by
        have hx : x ∈ l := hpref.subset (List.mem_append_right _ List.mem_cons_self)
        simp only [dedupStep, List.length_append, List.length_singleton]
        split_ifs
        · exact ⟨by simp, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hx⟩
        · exact ⟨by omega, hinv.2⟩
        · refine ⟨by simp; omega, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact hx
          · exact hinv.2 y hyt)
      (size := fun l => 3 * ((encList encIntBin l).length + 1) ^ 2)
      (PolyBounded.of_forall_le 3 2 (fun _ => le_refl _))
      (fun l pref acc hpref hinv => by
        set L := (encList encIntBin l).length
        have hlen_acc : acc.length ≤ L :=
          le_trans hinv.1 (le_trans hpref.length_le
            (SizedListEncoding.length_le (encA := encIntBin) (encL := encList encIntBin) l))
        have helem : ∀ y ∈ acc, (encIntBin y).length ≤ L := fun y hy =>
          SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
            l y (hinv.2 y hy)
        have h1 := length_encList_le encIntBin acc helem
        have h2 : acc.length * (2 * L + 1) ≤ L * (2 * L + 1) :=
          Nat.mul_le_mul_right _ hlen_acc
        have h3 : L * (2 * L + 1) ≤ 3 * (L + 1) ^ 2 := by nlinarith
        omega)).1
  have hcomp := (listReverse encIntBin).comp (hfold.comp hsort)
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun l : List ℤ => ((l.insertionSort (· ≤ ·)).foldl dedupStep []).reverse) =
      sortDedupInt := by
    funext l; exact (sortDedupInt_eq_foldl l).symm
  rwa [heq] at hcomp

private def gapFoldStep (st : ℤ × List (ℤ × ℤ)) (s : ℤ) : ℤ × List (ℤ × ℤ) :=
  (s, (st.1, s) :: st.2)

private theorem gapIntervals_eq_foldl (lo hi : ℤ) (splits : List ℤ) :
    gapIntervals lo hi splits =
      let res := splits.foldl gapFoldStep (lo, [])
      ((res.1, hi) :: res.2).reverse := by
  have hgen : ∀ (xs : List ℤ) (cur : ℤ) (acc : List (ℤ × ℤ)),
      let res := xs.foldl gapFoldStep (cur, acc)
      ((res.1, hi) :: res.2).reverse = acc.reverse ++ gapIntervals cur hi xs := by
    intro xs
    induction xs with
    | nil => intro cur acc; simp [gapIntervals_nil]
    | cons s rest ih =>
      intro cur acc
      simp only [List.foldl_cons, gapFoldStep, gapIntervals_cons]
      rw [ih s ((cur, s) :: acc)]
      simp [List.append_assoc]
  simpa using (hgen splits lo []).symm

private theorem gapFoldStep_polyTime :
    ComputableInPolyTime (fun q : (ℤ × List (ℤ × ℤ)) × ℤ => gapFoldStep q.1 q.2)
      (encPair (encPair encIntBin (encList encIntPair)) encIntBin)
      (encPair encIntBin (encList encIntPair)) := by
  have hcur := (fst encIntBin (encList encIntPair)).comp
    (fst (encPair encIntBin (encList encIntPair)) encIntBin)
  have hacc := (snd encIntBin (encList encIntPair)).comp
    (fst (encPair encIntBin (encList encIntPair)) encIntBin)
  dsimp only [Function.comp_def] at hcur hacc
  have hs := snd (encPair encIntBin (encList encIntPair)) encIntBin
  exact hs.prod (listCons_polyTime (hcur.prod hs) hacc)

private theorem gapFold_size_bound (p : ℤ × List ℤ) (pref : List ℤ) (st : ℤ × List (ℤ × ℤ))
    (hpref : pref <+: p.2)
    (hinv : st.2.length ≤ pref.length ∧ (st.1 = p.1 ∨ st.1 ∈ p.2) ∧
      ∀ g ∈ st.2, (g.1 = p.1 ∨ g.1 ∈ p.2) ∧ (g.2 = p.1 ∨ g.2 ∈ p.2)) :
    (encPair encIntBin (encList encIntPair) st).length ≤
      10 * ((encPair encIntBin (encList encIntBin) p).length + 1) ^ 2 := by
  set L := (encPair encIntBin (encList encIntBin) p).length
  have hloL : (encIntBin p.1).length ≤ L :=
    length_le_encPair_left encIntBin (encList encIntBin) p
  have hspL : (encList encIntBin p.2).length ≤ L :=
    length_le_encPair_right encIntBin (encList encIntBin) p
  have hmemL : ∀ z : ℤ, (z = p.1 ∨ z ∈ p.2) → (encIntBin z).length ≤ L := by
    intro z hz
    rcases hz with rfl | hm
    · exact hloL
    · exact le_trans (SizedListEncoding.length_elem_le (encA := encIntBin)
        (encL := encList encIntBin) p.2 z hm) hspL
  have hst1L : (encIntBin st.1).length ≤ L := hmemL st.1 hinv.2.1
  have hst2_len : st.2.length ≤ L :=
    le_trans hinv.1 (le_trans hpref.length_le
      (le_trans (SizedListEncoding.length_le (encA := encIntBin)
        (encL := encList encIntBin) p.2) hspL))
  have hpairL : ∀ g ∈ st.2, (encIntPair g).length ≤ 3 * L + 1 := by
    intro g hg
    have h1 := hmemL g.1 (hinv.2.2 g hg).1
    have h2 := hmemL g.2 (hinv.2.2 g hg).2
    change (encPair encIntBin encIntBin g).length ≤ 3 * L + 1
    rw [length_encPair]; omega
  have hlistL := length_encList_le encIntPair st.2 hpairL
  have hmul : st.2.length * (2 * (3 * L + 1) + 1) ≤ L * (2 * (3 * L + 1) + 1) :=
    Nat.mul_le_mul_right _ hst2_len
  have hquad : 2 * L + 1 + (L * (2 * (3 * L + 1) + 1) + 1) ≤ 10 * (L + 1) ^ 2 := by
    nlinarith only
  rw [length_encPair]
  omega

private theorem gapFold_polyTime :
    ComputableInPolyTime (fun p : ℤ × List ℤ => p.2.foldl gapFoldStep (p.1, []))
      (encPair encIntBin (encList encIntBin)) (encPair encIntBin (encList encIntPair)) := by
  have hinit : ComputableInPolyTime (fun p : ℤ × List ℤ => (p.1, ([] : List (ℤ × ℤ))))
      (encPair encIntBin (encList encIntBin)) (encPair encIntBin (encList encIntPair)) :=
    (fst encIntBin (encList encIntBin)).prod
      (const (encIn := encPair encIntBin (encList encIntBin)) (encOut := encList encIntPair) [])
  exact (foldl_spec (encIn := encPair encIntBin (encList encIntBin))
    (encA := encIntBin) (encB := encPair encIntBin (encList encIntPair))
    (list := fun p => p.2) (init := fun p => (p.1, [])) (step := gapFoldStep)
    (snd encIntBin (encList encIntBin)) hinit gapFoldStep_polyTime
    (invariant := fun p pref st =>
      st.2.length ≤ pref.length ∧
      (st.1 = p.1 ∨ st.1 ∈ p.2) ∧
      ∀ g ∈ st.2, (g.1 = p.1 ∨ g.1 ∈ p.2) ∧ (g.2 = p.1 ∨ g.2 ∈ p.2))
    (fun _ => ⟨le_refl _, Or.inl rfl, fun _ h => by cases h⟩)
    (fun p pref st s hpref hinv => by
      have hs : s ∈ p.2 := hpref.subset (List.mem_append_right _ List.mem_cons_self)
      refine ⟨by simp only [gapFoldStep, List.length_cons, List.length_append]; omega,
        Or.inr hs, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hgt
      · exact ⟨hinv.2.1, Or.inr hs⟩
      · exact hinv.2.2 g hgt)
    (size := fun p => 10 * ((encPair encIntBin (encList encIntBin) p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 10 2 (fun _ => le_refl _))
    gapFold_size_bound).1

theorem gapIntervals_polyTime :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × List ℤ => gapIntervals p.1.1 p.1.2 p.2)
      (encPair encIntPair (encList encIntBin)) (encList encIntPair) := by
  have hlo := (fst encIntBin encIntBin).comp (fst encIntPair (encList encIntBin))
  have hhi := (snd encIntBin encIntBin).comp (fst encIntPair (encList encIntBin))
  have hsp := snd encIntPair (encList encIntBin)
  have hfold := gapFold_polyTime.comp (hlo.prod hsp)
  have hres := (listReverse encIntPair).comp
    (listCons_polyTime (((fst encIntBin (encList encIntPair)).comp hfold).prod hhi)
      ((snd encIntBin (encList encIntPair)).comp hfold))
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : (ℤ × ℤ) × List ℤ =>
      let res := p.2.foldl gapFoldStep (p.1.1, [])
      ((res.1, p.1.2) :: res.2).reverse) =
      fun p => gapIntervals p.1.1 p.1.2 p.2 := by
    funext ⟨⟨lo, hi⟩, sp⟩
    exact (gapIntervals_eq_foldl lo hi sp).symm
  rwa [heq] at hres

end

end Papers.arxiv_2206_11413
