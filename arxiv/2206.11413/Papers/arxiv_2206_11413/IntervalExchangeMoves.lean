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

public import Papers.arxiv_2206_11413.IntervalExchangeDefs
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accelerated First-Return Reduction Moves (Definitions and Moves 0–2)

This module defines the four reduction moves of accelerated first-return induction for weighted
integer interval exchange transformations (`Move 0`, `Move 1`, `Move 2`, `Move 3a`, `Move 3b`),
the iterative forward/unwind loop (`ietFastAdvance`), and proves validity and first-return
correctness for Moves 0, 1, and 2 (using source/target duality for Move 2).

## Main definitions

* `Papers.arxiv_2206_11413.findRightSrc`, `Papers.arxiv_2206_11413.findRightTgt`:
  locating the rightmost source and target bands ending at `M`.
* `Papers.arxiv_2206_11413.MoveFrame`, `Papers.arxiv_2206_11413.AdvanceState`:
  unwind frames and iterative state for the forward reduction pass.
* `Papers.arxiv_2206_11413.move1Bands`, `move2Bands`, `move3aBands`, `move3bBands`:
  band transformations for the non-trivial moves.
* `Papers.arxiv_2206_11413.ietForwardStep`, `ietUnwindStep`, `ietFuel`, `ietFastAdvance`,
  `completeIETIterate`: the fast iterative IET algorithm.

## Main results

* `Papers.arxiv_2206_11413.move0_valid`, `move1_valid`, `move2_valid`: validity, first-return
  correctness, and band-count bounds for Moves 0–2.
-/

public section

namespace Papers.arxiv_2206_11413

/-! ### Algorithm Definitions -/

/-- Find the unique band whose source interval ends at `M`. -/
@[expose] def findRightSrc (M : ℕ) : List WeightedBand → Option WeightedBand
  | [] => none
  | b :: bs => if b.srcStart + b.len = M then some b else findRightSrc M bs

theorem findRightSrc_nil (M : ℕ) : findRightSrc M [] = none := rfl

theorem findRightSrc_cons (M : ℕ) (b : WeightedBand) (bs : List WeightedBand) :
    findRightSrc M (b :: bs) =
      if b.srcStart + b.len = M then some b else findRightSrc M bs := rfl

/-- Find the unique band whose target interval ends at `M`. -/
@[expose] def findRightTgt (M : ℕ) : List WeightedBand → Option WeightedBand
  | [] => none
  | b :: bs => if b.tgtStart + b.len = M then some b else findRightTgt M bs

theorem findRightTgt_nil (M : ℕ) : findRightTgt M [] = none := rfl

theorem findRightTgt_cons (M : ℕ) (b : WeightedBand) (bs : List WeightedBand) :
    findRightTgt M (b :: bs) =
      if b.tgtStart + b.len = M then some b else findRightTgt M bs := rfl

/-- Exit frame saved on the unwind stack during forward reduction. -/
inductive MoveFrame where
  /-- Move 1 exit frame: `bands` snapshot, shift `R`, and weight `wA`. -/
  | move1 (bands : List WeightedBand) (R wA : ℕ)
  /-- Move 2 exit frame: `cut`, shift `S`, quotient `q`, and weight `wB`. -/
  | move2 (cut S q wB : ℕ)
  /-- Move 3a/3b exit frame: `bands` snapshot (at most 1 residual step). -/
  | move3 (bands : List WeightedBand)
  deriving DecidableEq, Repr

/-- Iterative state of the forward reduction phase of accelerated first-return induction. -/
@[ext]
structure AdvanceState where
  /-- Current weighted bands on `[0, rangeLen)`. -/
  bands : List WeightedBand
  /-- Current active interval length `M`. -/
  rangeLen : ℕ
  /-- Current position `x < rangeLen`. -/
  pos : ℕ
  /-- Remaining step budget `K`. -/
  budget : ℕ
  /-- Whether forward reduction has terminated. -/
  done : Bool
  /-- Unwind stack of exit frames (innermost frame at head). -/
  stack : List MoveFrame
  deriving DecidableEq, Repr

/-- Rebuild bands for Move 1 (`a ≥ R > 0`, `cut = M - q * R`). -/
@[expose] def move1Bands (bands : List WeightedBand) (M R q rem wA : ℕ) : List WeightedBand :=
  bands.flatMap fun b =>
    if b.srcStart + b.len = M then
      if 0 < rem then [{ b with len := rem }] else []
    else if M - R ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - q * R, weight := b.weight + q * wA }]
    else [b]

/-- Rebuild bands for Move 2 (`b ≥ S > 0`, `cut = M - q * S`). -/
@[expose] def move2Bands (bands : List WeightedBand) (M S q rem wB : ℕ) : List WeightedBand :=
  bands.flatMap fun b =>
    if b.tgtStart + b.len = M then
      if 0 < rem then [{ b with len := rem }] else []
    else if M - S ≤ b.srcStart then
      [{ b with srcStart := b.srcStart - q * S, weight := b.weight + q * wB }]
    else [b]

/-- Rebuild bands for Move 3a (`a < R`, `b < S`, `a ≥ b`, `cut = M - a`). -/
@[expose] def move3aBands (bands : List WeightedBand) (M cut tA wA : ℕ) : List WeightedBand :=
  bands.flatMap fun b =>
    if b.srcStart + b.len = M then []
    else if b.tgtStart + b.len ≤ cut then [b]
    else if cut ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - cut + tA, weight := b.weight + wA }]
    else
      let leftLen := cut - b.tgtStart
      let rightLen := b.tgtStart + b.len - cut
      [ { b with len := leftLen },
        { srcStart := b.srcStart + leftLen, tgtStart := tA,
          len := rightLen, weight := b.weight + wA } ]

theorem move3aBands_eq_flatMap (bands : List WeightedBand) (M cut tA wA : ℕ) :
    move3aBands bands M cut tA wA =
      bands.flatMap fun b =>
        if b.srcStart + b.len = M then []
        else if b.tgtStart + b.len ≤ cut then [b]
        else if cut ≤ b.tgtStart then
          [{ b with tgtStart := b.tgtStart - cut + tA, weight := b.weight + wA }]
        else
          let leftLen := cut - b.tgtStart
          let rightLen := b.tgtStart + b.len - cut
          [ { b with len := leftLen },
            { srcStart := b.srcStart + leftLen, tgtStart := tA,
              len := rightLen, weight := b.weight + wA } ] := rfl

/-- Rebuild bands for Move 3b (`a < R`, `b < S`, `b > a`, `cut = M - b`). -/
@[expose] def move3bBands (bands : List WeightedBand) (M cut sB wB : ℕ) : List WeightedBand :=
  bands.flatMap fun b =>
    if b.tgtStart + b.len = M then []
    else if b.srcStart + b.len ≤ cut then [b]
    else if cut ≤ b.srcStart then
      [{ b with srcStart := b.srcStart - cut + sB, weight := b.weight + wB }]
    else
      let leftLen := cut - b.srcStart
      let rightLen := b.srcStart + b.len - cut
      [ { b with len := leftLen },
        { srcStart := sB, tgtStart := b.tgtStart + leftLen,
          len := rightLen, weight := b.weight + wB } ]

theorem move3bBands_eq_flatMap (bands : List WeightedBand) (M cut sB wB : ℕ) :
    move3bBands bands M cut sB wB =
      bands.flatMap fun b =>
        if b.tgtStart + b.len = M then []
        else if b.srcStart + b.len ≤ cut then [b]
        else if cut ≤ b.srcStart then
          [{ b with srcStart := b.srcStart - cut + sB, weight := b.weight + wB }]
        else
          let leftLen := cut - b.srcStart
          let rightLen := b.srcStart + b.len - cut
          [ { b with len := leftLen },
            { srcStart := sB, tgtStart := b.tgtStart + leftLen,
              len := rightLen, weight := b.weight + wB } ] := rfl

/-- One forward reduction step of accelerated first-return induction. -/
@[expose] def ietForwardStep (st : AdvanceState) : AdvanceState :=
  if st.done || st.rangeLen = 0 then { st with done := true }
  else
    let M := st.rangeLen
    match findRightSrc M st.bands, findRightTgt M st.bands with
    | some bA, some bB =>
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
    | _, _ => { st with done := true }

/-- Unwind a single `MoveFrame` during the backward pass. -/
@[expose] def ietUnwindStep (acc : ℕ × ℕ) : MoveFrame → ℕ × ℕ
  | .move1 bands R wA =>
    let p := weightedStep bands acc.1
    if acc.2 < p.2 then acc
    else
      let rem2 := acc.2 - p.2
      (p.1 - (rem2 / wA) * R, rem2 % wA)
  | .move2 cut S q wB =>
    if cut - S ≤ acc.1 then
      if acc.2 < q * wB then
        (acc.1 + (acc.2 / wB) * S, acc.2 % wB)
      else
        (acc.1 + q * S, acc.2 - q * wB)
    else acc
  | .move3 bands =>
    let p := weightedStep bands acc.1
    if acc.2 < p.2 then acc
    else (p.1, acc.2 - p.2)

theorem ietForwardStep_of_done {st : AdvanceState} (hd : st.done = true) :
    ietForwardStep st = { st with done := true } := by
  simp [ietForwardStep, hd]

theorem ietForwardStep_of_zero {st : AdvanceState} (hM : st.rangeLen = 0) :
    ietForwardStep st = { st with done := true } := by
  simp [ietForwardStep, hM]

theorem ietForwardStep_eq (st : AdvanceState) :
    ietForwardStep st =
      if st.done || st.rangeLen = 0 then { st with done := true }
      else
        let M := st.rangeLen
        match findRightSrc M st.bands, findRightTgt M st.bands with
        | some bA, some bB =>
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
                { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
                  done := false, stack := .move1 st.bands R bA.weight :: st.stack }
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
                { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
                  done := false, stack := .move2 cut S q bB.weight :: st.stack }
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
                { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
                  done := false, stack := .move3 st.bands :: st.stack }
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
                { bands := newBands, rangeLen := cut, pos := st.pos, budget := st.budget,
                  done := false, stack := .move3 st.bands :: st.stack }
        | _, _ => { st with done := true } := rfl

theorem ietUnwindStep_move1 (acc : ℕ × ℕ) (bands : List WeightedBand) (R wA : ℕ) :
    ietUnwindStep acc (.move1 bands R wA) =
      let p := weightedStep bands acc.1
      if acc.2 < p.2 then acc
      else
        let rem2 := acc.2 - p.2
        (p.1 - (rem2 / wA) * R, rem2 % wA) := rfl

theorem ietUnwindStep_move2 (acc : ℕ × ℕ) (cut S q wB : ℕ) :
    ietUnwindStep acc (.move2 cut S q wB) =
      if cut - S ≤ acc.1 then
        if acc.2 < q * wB then
          (acc.1 + (acc.2 / wB) * S, acc.2 % wB)
        else
          (acc.1 + q * S, acc.2 - q * wB)
      else acc := rfl

theorem ietUnwindStep_move3 (acc : ℕ × ℕ) (bands : List WeightedBand) :
    ietUnwindStep acc (.move3 bands) =
      let p := weightedStep bands acc.1
      if acc.2 < p.2 then acc
      else (p.1, acc.2 - p.2) := rfl

/-- Fuel upper bound for accelerated first-return induction on `m` bands of total length `M`. -/
@[expose] def ietFuel (m M : ℕ) : ℕ :=
  m + 2 * m * (Nat.log 2 M + 1) + 1

theorem ietFuel_eq (m M : ℕ) : ietFuel m M = m + 2 * m * (Nat.log 2 M + 1) + 1 := rfl

/-- Fast accelerated first-return algorithm for weighted IETs. -/
@[expose] def ietFastAdvance (bands : List WeightedBand) (M x K : ℕ) : ℕ × ℕ :=
  let init : AdvanceState :=
    { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
  let finalSt := ietForwardStep^[ietFuel bands.length M] init
  finalSt.stack.foldl ietUnwindStep (finalSt.pos, finalSt.budget)

theorem ietFastAdvance_eq (bands : List WeightedBand) (M x K : ℕ) :
    ietFastAdvance bands M x K =
      let init : AdvanceState :=
        { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
      let finalSt := ietForwardStep^[ietFuel bands.length M] init
      finalSt.stack.foldl ietUnwindStep (finalSt.pos, finalSt.budget) := rfl

/-- Fast algorithm for the iterated complete integer interval exchange transformation problem:
computes `μ.evalTotal^[K] x` for `x < μ.rangeLen`. -/
@[expose] def completeIETIterate (μ : CompleteIET) (x K : ℕ) : ℕ :=
  (ietFastAdvance (μ.bands.map Band.toWeighted) μ.rangeLen x K).1

theorem completeIETIterate_eq (μ : CompleteIET) (x K : ℕ) :
    completeIETIterate μ x K = (ietFastAdvance (μ.bands.map Band.toWeighted) μ.rangeLen x K).1 :=
  rfl

/-! ### Auxiliary Lemmas for Rightmost Bands and Disjointness -/

theorem findRightSrc_spec {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M) :
    ∃ bA ∈ bands, findRightSrc M bands = some bA ∧ bA.srcStart + bA.len = M ∧
      ∀ b ∈ bands, b.srcStart + b.len = M → b = bA := by
  obtain ⟨iA, hiA, huniqA⟩ := hv.src_part (M - 1) (by omega)
  have hleA := hv.src_le _ (List.getElem_mem iA.2)
  have hiA' := (WeightedBand.inSrc_iff _ _).mp hiA
  simp only [Fin.getElem_fin] at hiA'
  have hendA : bands[iA.1].srcStart + bands[iA.1].len = M := by omega
  have hall : ∀ b ∈ bands, b.srcStart + b.len = M → b = bands[iA.1] := by
    intro b hb hbe
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hbp := hv.len_pos _ (List.getElem_mem hj)
    let jFin : Fin bands.length := ⟨j, hj⟩
    have hjin : bands[jFin].inSrc (M - 1) := by
      rw [WeightedBand.inSrc_iff]; simp only [jFin, Fin.getElem_fin]; omega
    have hjeq : jFin = iA := huniqA jFin hjin
    have hjval : j = iA.1 := congrArg Fin.val hjeq
    subst hjval; rfl
  have hfind : ∀ (l : List WeightedBand), (∃ b ∈ l, b.srcStart + b.len = M) →
      ∃ b ∈ l, findRightSrc M l = some b ∧ b.srcStart + b.len = M := by
    intro l
    induction l with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons c cs ih =>
      rintro ⟨b, hb, hbe⟩
      simp only [findRightSrc]
      by_cases hc : c.srcStart + c.len = M
      · exact ⟨c, List.mem_cons_self, by simp [hc], hc⟩
      · simp only [hc, ↓reduceIte]
        rcases List.mem_cons.mp hb with rfl | hbcs
        · exact (hc hbe).elim
        · obtain ⟨b', hb', hf, hbe'⟩ := ih ⟨b, hbcs, hbe⟩
          exact ⟨b', List.mem_cons_of_mem _ hb', hf, hbe'⟩
  obtain ⟨b', hb', hf, hbe'⟩ := hfind bands ⟨bands[iA.1], List.getElem_mem iA.2, hendA⟩
  have hb'eq : b' = bands[iA.1] := hall b' hb' hbe'
  exact ⟨b', hb', hf, hbe', fun b hb hbe => (hall b hb hbe).trans hb'eq.symm⟩

theorem findRightTgt_spec {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M) :
    ∃ bB ∈ bands, findRightTgt M bands = some bB ∧ bB.tgtStart + bB.len = M ∧
      ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB := by
  obtain ⟨iB, hiB, huniqB⟩ := hv.tgt_part (M - 1) (by omega)
  have hleB := hv.tgt_le _ (List.getElem_mem iB.2)
  have hiB' := (WeightedBand.inTgt_iff _ _).mp hiB
  simp only [Fin.getElem_fin] at hiB'
  have hendB : bands[iB.1].tgtStart + bands[iB.1].len = M := by omega
  have hall : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bands[iB.1] := by
    intro b hb hbe
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hbp := hv.len_pos _ (List.getElem_mem hj)
    let jFin : Fin bands.length := ⟨j, hj⟩
    have hjin : bands[jFin].inTgt (M - 1) := by
      rw [WeightedBand.inTgt_iff]; simp only [jFin, Fin.getElem_fin]; omega
    have hjeq : jFin = iB := huniqB jFin hjin
    have hjval : j = iB.1 := congrArg Fin.val hjeq
    subst hjval; rfl
  have hfind : ∀ (l : List WeightedBand), (∃ b ∈ l, b.tgtStart + b.len = M) →
      ∃ b ∈ l, findRightTgt M l = some b ∧ b.tgtStart + b.len = M := by
    intro l
    induction l with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons c cs ih =>
      rintro ⟨b, hb, hbe⟩
      simp only [findRightTgt]
      by_cases hc : c.tgtStart + c.len = M
      · exact ⟨c, List.mem_cons_self, by simp [hc], hc⟩
      · simp only [hc, ↓reduceIte]
        rcases List.mem_cons.mp hb with rfl | hbcs
        · exact (hc hbe).elim
        · obtain ⟨b', hb', hf, hbe'⟩ := ih ⟨b, hbcs, hbe⟩
          exact ⟨b', List.mem_cons_of_mem _ hb', hf, hbe'⟩
  obtain ⟨b', hb', hf, hbe'⟩ := hfind bands ⟨bands[iB.1], List.getElem_mem iB.2, hendB⟩
  have hb'eq : b' = bands[iB.1] := hall b' hb' hbe'
  exact ⟨b', hb', hf, hbe', fun b hb hbe => (hall b hb hbe).trans hb'eq.symm⟩

theorem existsUnique_fin_of_cover_disjoint {l : List WeightedBand}
    (P : WeightedBand → Prop) (hcov : ∃ b ∈ l, P b)
    (hdisj : ∀ (i j : Fin l.length), i ≠ j → ¬ (P l[i] ∧ P l[j])) :
    ∃! i : Fin l.length, P l[i] := by
  obtain ⟨b, hb, hPb⟩ := hcov
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  refine ⟨⟨i, hi⟩, hPb, fun j hj => ?_⟩
  by_contra hne
  exact hdisj j ⟨i, hi⟩ hne ⟨hj, hPb⟩

theorem flatMap_disjoint {α β : Type*} (l : List α) (f : α → List β) (P : β → Prop)
    (hself : ∀ a ∈ l, ∀ (i j : Fin (f a).length), i ≠ j → ¬ (P (f a)[i] ∧ P (f a)[j]))
    (hcross : ∀ (i j : Fin l.length), i ≠ j →
      ∀ b₁ ∈ f l[i], ∀ b₂ ∈ f l[j], ¬ (P b₁ ∧ P b₂)) :
    ∀ (i j : Fin (l.flatMap f).length), i ≠ j → ¬ (P (l.flatMap f)[i] ∧ P (l.flatMap f)[j]) := by
  induction l with
  | nil => intro i; exact i.elim0
  | cons a as ih =>
    intro i j hij ⟨hiP, hjP⟩
    have hi_len : i.1 < (f a ++ as.flatMap f).length := by simpa [List.flatMap_cons] using i.2
    have hj_len : j.1 < (f a ++ as.flatMap f).length := by simpa [List.flatMap_cons] using j.2
    have hiP' : P ((f a ++ as.flatMap f)[i.1]'hi_len) := hiP
    have hjP' : P ((f a ++ as.flatMap f)[j.1]'hj_len) := hjP
    by_cases hi : i.1 < (f a).length <;> by_cases hj : j.1 < (f a).length
    · rw [List.getElem_append_left hi] at hiP'
      rw [List.getElem_append_left hj] at hjP'
      exact hself a List.mem_cons_self ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun h => hij (Fin.ext (congrArg (fun k : Fin (f a).length => k.1) h))) ⟨hiP', hjP'⟩
    · rw [List.getElem_append_left hi] at hiP'
      rw [List.getElem_append_right (not_lt.mp hj)] at hjP'
      have hj2 : j.1 - (f a).length < (as.flatMap f).length := by
        rw [List.length_append] at hj_len; omega
      have hmemj : (as.flatMap f)[j.1 - (f a).length]'hj2 ∈ as.flatMap f := List.getElem_mem hj2
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.mp hmemj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      exact hcross ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp)
        _ (List.getElem_mem hi) _ hmem ⟨hiP', hjP'⟩
    · rw [List.getElem_append_right (not_lt.mp hi)] at hiP'
      rw [List.getElem_append_left hj] at hjP'
      have hi2 : i.1 - (f a).length < (as.flatMap f).length := by
        rw [List.length_append] at hi_len; omega
      have hmemi : (as.flatMap f)[i.1 - (f a).length]'hi2 ∈ as.flatMap f := List.getElem_mem hi2
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.mp hmemi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      exact hcross ⟨k + 1, by simp [hk]⟩ ⟨0, by simp⟩ (by simp)
        _ hmem _ (List.getElem_mem hj) ⟨hiP', hjP'⟩
    · rw [List.getElem_append_right (not_lt.mp hi)] at hiP'
      rw [List.getElem_append_right (not_lt.mp hj)] at hjP'
      have hi2 : i.1 - (f a).length < (as.flatMap f).length := by
        rw [List.length_append] at hi_len; omega
      have hj2 : j.1 - (f a).length < (as.flatMap f).length := by
        rw [List.length_append] at hj_len; omega
      have hself' : ∀ x ∈ as, ∀ (p q : Fin (f x).length), p ≠ q → ¬ (P (f x)[p] ∧ P (f x)[q]) :=
        fun x hx => hself x (List.mem_cons_of_mem _ hx)
      have hcross' : ∀ (p q : Fin as.length), p ≠ q →
          ∀ b₁ ∈ f as[p], ∀ b₂ ∈ f as[q], ¬ (P b₁ ∧ P b₂) :=
        fun p q hpq => hcross p.succ q.succ
          (fun h => hpq (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
      exact ih hself' hcross' ⟨i.1 - (f a).length, hi2⟩ ⟨j.1 - (f a).length, hj2⟩
        (by
          intro h; apply hij; apply Fin.ext
          have hval : i.1 - (f a).length = j.1 - (f a).length :=
            congrArg (fun k : Fin (as.flatMap f).length => k.1) h
          omega)
        ⟨hiP', hjP'⟩

theorem flatMap_disjoint_of_length_le_one {α β : Type*} (l : List α) (f : α → List β)
    (P : β → Prop) (hlen : ∀ a ∈ l, (f a).length ≤ 1)
    (hcross : ∀ (i j : Fin l.length), i ≠ j →
      ∀ b₁ ∈ f l[i], ∀ b₂ ∈ f l[j], ¬ (P b₁ ∧ P b₂)) :
    ∀ (i j : Fin (l.flatMap f).length), i ≠ j →
      ¬ (P (l.flatMap f)[i] ∧ P (l.flatMap f)[j]) :=
  flatMap_disjoint l f P
    (fun a ha p q hpq =>
      absurd (Fin.ext (by have := p.isLt; have := q.isLt; have := hlen a ha; omega)) hpq)
    hcross

/-- Multiple steps inside a constant-shift-down band `bA` (`[M - a, M) ↦ [M - a - R, M - R)`). -/
theorem weightedSteps_shift_down {M R : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (hR : R = M - (bA.tgtStart + bA.len)) :
    ∀ s z, (s = 0 ∨ bA.srcStart + (s - 1) * R ≤ z) → z < M →
      weightedSteps bands s z = (z - s * R, s * bA.weight) := by
  intro s
  induction s with
  | zero => intro z _ _; simp
  | succ k ih =>
    intro z hlo hhi
    have hleA := hv.tgt_le bA hbA
    have hlo' : bA.srcStart + k * R ≤ z := by
      rcases hlo with h0 | hge
      · exact absurd h0 (Nat.succ_ne_zero k)
      · simpa using hge
    have hmul : (k + 1) * R = k * R + R := by ring
    have hzin : bA.inSrc z := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
    rw [weightedSteps_succ, weightedStep_eq_of_mem_band hv hbA hzin]
    have hnext : z - bA.srcStart + bA.tgtStart = z - R := by omega
    dsimp only
    have hlo_next : k = 0 ∨ bA.srcStart + (k - 1) * R ≤ z - R := by
      cases k with
      | zero => exact Or.inl rfl
      | succ m =>
        right
        have hm : (m + 1) * R = m * R + R := by ring
        simp only [Nat.add_sub_cancel]
        omega
    rw [hnext, ih (z - R) hlo_next (by omega)]
    ext
    · dsimp only; omega
    · dsimp only; ring

/-- Multiple steps inside a constant-shift-up band `bB` (`[M - S - b, M - S) ↦ [M - b, M)`). -/
theorem weightedSteps_shift_up {M S : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (hS : S = M - (bB.srcStart + bB.len)) :
    ∀ s z, bB.srcStart ≤ z → z + s * S < M →
      weightedSteps bands s z = (z + s * S, s * bB.weight) := by
  intro s
  induction s with
  | zero => intro z _ _; simp
  | succ k ih =>
    intro z hlo hhi
    have hleB := hv.src_le bB hbB
    have hmul : (k + 1) * S = k * S + S := by ring
    have hzin : bB.inSrc z := (WeightedBand.inSrc_iff _ _).mpr ⟨hlo, by omega⟩
    rw [weightedSteps_succ, weightedStep_eq_of_mem_band hv hbB hzin]
    have hnext : z - bB.srcStart + bB.tgtStart = z + S := by omega
    dsimp only
    rw [hnext, ih (z + S) (by omega) (by omega)]
    ext
    · dsimp only; omega
    · dsimp only; ring

/-! ### Move 0, Move 1, and Move 2 Validity & First-Return Proofs -/

private theorem filter_ne_eq_flatMap (l : List WeightedBand) (M : ℕ) :
    l.filter (fun bd => decide (bd.srcStart + bd.len ≠ M)) =
      l.flatMap (fun b => if b.srcStart + b.len = M then [] else [b]) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    by_cases h : c.srcStart + c.len = M
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.nil_append]
      exact ih
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.singleton_append]
      exact congrArg (c :: ·) ih

/-- Validity, first-return property, and length decrease for Move 0 (`bA = bB`). -/
theorem move0_valid {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M) (htA : bA.tgtStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA) :
    let cut := M - bA.len
    let newBands := bands.filter (fun bd => decide (bd.srcStart + bd.len ≠ M))
    IsValidWeightedIET cut newBands ∧ IsFirstReturn bands newBands cut ∧
      newBands.length + 1 = bands.length := by
  intro cut newBands
  have ha_pos := hv.len_pos bA hbA
  have hfilt_eq : newBands =
      bands.flatMap (fun b => if b.srcStart + b.len = M then [] else [b]) :=
    filter_ne_eq_flatMap bands M
  have hmem_new : ∀ b, b ∈ newBands ↔ b ∈ bands ∧ b ≠ bA := by
    intro b
    simp only [newBands, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hb, hne⟩ => ⟨hb, fun h => hne (h ▸ hsA)⟩,
      fun ⟨hb, hne⟩ => ⟨hb, fun h => hne (huniqA b hb h)⟩⟩
  have hother_src : ∀ b ∈ newBands, b.srcStart + b.len ≤ cut := by
    intro b hb
    obtain ⟨hbm, hne⟩ := (hmem_new b).mp hb
    have hpos := hv.len_pos b hbm
    have hle := hv.src_le b hbm
    by_contra hgt; push Not at hgt
    exact hv.src_disjoint_mem hbm hbA hne (x := b.srcStart + b.len - 1)
      ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hother_tgt : ∀ b ∈ newBands, b.tgtStart + b.len ≤ cut := by
    intro b hb
    obtain ⟨hbm, hne⟩ := (hmem_new b).mp hb
    have hpos := hv.len_pos b hbm
    have hle := hv.tgt_le b hbm
    by_contra hgt; push Not at hgt
    exact hv.tgt_disjoint_mem hbm hbA hne (y := b.tgtStart + b.len - 1)
      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hv' : IsValidWeightedIET cut newBands := by
    refine ⟨fun b hb => hv.len_pos b ((hmem_new b).mp hb).1,
      fun b hb => hv.weight_pos b ((hmem_new b).mp hb).1, hother_src, hother_tgt, ?_, ?_⟩
    · intro x hx
      rw [hfilt_eq]
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inSrc x)
      · obtain ⟨j, hj, _⟩ := hv.src_part x (by omega)
        have hj' := (WeightedBand.inSrc_iff _ _).mp hj
        have hjne : bands[j.1] ≠ bA := by
          intro h; simp only [Fin.getElem_fin, h] at hj'; omega
        refine ⟨bands[j.1], ?_, hj⟩
        rw [← hfilt_eq]; exact (hmem_new _).mpr ⟨List.getElem_mem j.2, hjne⟩
      · exact flatMap_disjoint_of_length_le_one bands _ (fun (b : WeightedBand) => b.inSrc x)
          (fun b _ => by split_ifs <;> simp)
          (fun p q hpq b₁ hb₁ b₂ hb₂ => by
            by_cases h1 : bands[p].srcStart + bands[p].len = M
            · simp only [h1, ↓reduceIte, List.not_mem_nil] at hb₁
            · by_cases h2 : bands[q].srcStart + bands[q].len = M
              · simp only [h2, ↓reduceIte, List.not_mem_nil] at hb₂
              · simp only [h1, h2, ↓reduceIte, List.mem_singleton] at hb₁ hb₂
                subst hb₁; subst hb₂; exact hv.src_disjoint hpq)
    · intro y hy
      rw [hfilt_eq]
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inTgt y)
      · obtain ⟨j, hj, _⟩ := hv.tgt_part y (by omega)
        have hj' := (WeightedBand.inTgt_iff _ _).mp hj
        have hjne : bands[j.1] ≠ bA := by
          intro h; simp only [Fin.getElem_fin, h] at hj'; omega
        refine ⟨bands[j.1], ?_, hj⟩
        rw [← hfilt_eq]; exact (hmem_new _).mpr ⟨List.getElem_mem j.2, hjne⟩
      · exact flatMap_disjoint_of_length_le_one bands _ (fun (b : WeightedBand) => b.inTgt y)
          (fun b _ => by split_ifs <;> simp)
          (fun p q hpq b₁ hb₁ b₂ hb₂ => by
            by_cases h1 : bands[p].srcStart + bands[p].len = M
            · simp only [h1, ↓reduceIte, List.not_mem_nil] at hb₁
            · by_cases h2 : bands[q].srcStart + bands[q].len = M
              · simp only [h2, ↓reduceIte, List.not_mem_nil] at hb₂
              · simp only [h1, h2, ↓reduceIte, List.mem_singleton] at hb₁ hb₂
                subst hb₁; subst hb₂; exact hv.tgt_disjoint hpq)
  have hfr : IsFirstReturn bands newBands cut := by
    rw [isFirstReturn_iff]
    intro y hy
    refine ⟨1, le_refl 1, ?_⟩
    rw [weightedSteps_one]
    obtain ⟨j', hj', _⟩ := hv'.src_part y hy
    have hmem : newBands[j'.1] ∈ bands := ((hmem_new _).mp (List.getElem_mem j'.2)).1
    rw [weightedStep_eq_of_mem_band hv' (List.getElem_mem j'.2) hj',
      weightedStep_eq_of_mem_band hv hmem hj']
  have hlen : newBands.length + 1 = bands.length := by
    have hcount : ∀ (l : List WeightedBand), l.Nodup → bA ∈ l →
        (l.filter (fun bd => decide (bd ≠ bA))).length + 1 = l.length := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons d ds ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        simp only [List.filter_cons, List.length_cons]
        by_cases hd : d = bA
        · subst hd
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfilt_id : ds.filter (fun bd => decide (bd ≠ d)) = ds :=
            List.filter_eq_self.mpr fun x hx => by
              simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
                decide_eq_false_iff_not]
              exact fun h => hnd.1 (h ▸ hx)
          rw [hfilt_id]
        · simp only [ne_eq, hd, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
          rcases List.mem_cons.mp hmem with rfl | hds
          · exact (hd rfl).elim
          · have := ih hnd.2 hds; simp only [ne_eq] at this; omega
    have hfeq : newBands = bands.filter (fun bd => decide (bd ≠ bA)) := by
      apply List.filter_congr
      intro b hb
      simp only [ne_eq, decide_eq_decide]
      exact ⟨fun h heq => h (heq ▸ hsA), fun h heq => h (huniqA b hb heq)⟩
    rw [hfeq]
    exact hcount bands hv.nodup hbA
  exact ⟨hv', hfr, hlen⟩

private theorem move1Bands_length_of_forall_ne (l : List WeightedBand) (M R q rem wA : ℕ)
    (h : ∀ b ∈ l, b.srcStart + b.len ≠ M) :
    (move1Bands l M R q rem wA).length = l.length := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [move1Bands, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hd : d.srcStart + d.len ≠ M := h d List.mem_cons_self
    simp only [hd, ↓reduceIte]
    have h1 : (if M - R ≤ d.tgtStart then
        [WeightedBand.mk d.srcStart (d.tgtStart - q * R) d.len (d.weight + q * wA)]
      else [d]).length = 1 := by split_ifs <;> rfl
    rw [h1, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; omega

/-- Validity, first-return property, and length bounds for Move 1 (`a ≥ R > 0`). -/
theorem move1_valid {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (htA_lt : bA.tgtStart + bA.len < M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hRa : M - (bA.tgtStart + bA.len) ≤ bA.len) :
    let R := M - (bA.tgtStart + bA.len)
    let q := bA.len / R
    let rem := bA.len % R
    let cut := M - q * R
    let newBands := move1Bands bands M R q rem bA.weight
    IsValidWeightedIET cut newBands ∧ IsFirstReturn bands newBands cut ∧
      (rem = 0 → newBands.length + 1 = bands.length) ∧
      (0 < rem → newBands.length = bands.length) := by
  intro R q rem cut newBands
  have hR_pos : 0 < R := by omega
  have ha_pos := hv.len_pos bA hbA
  have hwA_pos := hv.weight_pos bA hbA
  have hdiv : q * R + rem = bA.len := by
    dsimp only [q, rem]
    rw [mul_comm]
    exact Nat.div_add_mod bA.len R
  have hrem_lt : rem < R := Nat.mod_lt bA.len hR_pos
  have hq_pos : 0 < q := Nat.div_pos hRa hR_pos
  have hother : ∀ b ∈ bands, b.srcStart + b.len ≠ M →
      b.srcStart + b.len ≤ bA.srcStart ∧
      (b.tgtStart + b.len ≤ bA.tgtStart ∨ M - R ≤ b.tgtStart) := by
    intro b hb hne
    have hbne : b ≠ bA := fun h => hne (h ▸ hsA)
    have hpos := hv.len_pos b hb
    have hsle := hv.src_le b hb
    have hsrc : b.srcStart + b.len ≤ bA.srcStart := by
      by_contra hgt; push Not at hgt
      exact hv.src_disjoint_mem hb hbA hbne (x := b.srcStart + b.len - 1)
        ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
         (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩
    have htgt : b.tgtStart + b.len ≤ bA.tgtStart ∨ M - R ≤ b.tgtStart := by
      by_contra hnot; push Not at hnot
      exact hv.tgt_disjoint_mem hb hbA hbne (y := max b.tgtStart bA.tgtStart)
        ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
         (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
    exact ⟨hsrc, htgt⟩
  have hv' : IsValidWeightedIET cut newBands := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp only [hcs, ↓reduceIte] at hcb
        by_cases hrm : 0 < rem
        · simp only [hrm, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hrm
        · simp [hrm] at hcb
      · simp only [hcs, ↓reduceIte] at hcb
        by_cases hct : M - R ≤ c.tgtStart
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hv.len_pos c hc
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; rcases hcb with rfl
          exact hv.len_pos b hc
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp only [hcs, ↓reduceIte] at hcb
        by_cases hrm : 0 < rem
        · simp only [hrm, ↓reduceIte, List.mem_singleton] at hcb
          subst hcb; exact hv.weight_pos c hc
        · simp [hrm] at hcb
      · simp only [hcs, ↓reduceIte] at hcb
        by_cases hct : M - R ≤ c.tgtStart
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb
          have := hv.weight_pos c hc; dsimp; omega
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb
          rcases hcb with rfl; exact hv.weight_pos b hc
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · have hceq := huniqA c hc hcs; subst hceq
        simp only [hcs, ↓reduceIte] at hcb
        by_cases hrm : 0 < rem
        · simp only [hrm, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
        · simp [hrm] at hcb
      · have hs := (hother c hc hcs).1
        simp only [hcs, ↓reduceIte] at hcb
        by_cases hct : M - R ≤ c.tgtStart
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; omega
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · have hceq := huniqA c hc hcs; subst hceq
        simp only [hcs, ↓reduceIte] at hcb
        by_cases hrm : 0 < rem
        · simp only [hrm, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
        · simp [hrm] at hcb
      · have ht := (hother c hc hcs).2
        have htle := hv.tgt_le c hc
        simp only [hcs, ↓reduceIte] at hcb
        by_cases hct : M - R ≤ c.tgtStart
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
        · simp only [hct, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; omega
    · intro x hx
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inSrc x)
      · obtain ⟨j, hj, _⟩ := hv.src_part x (by omega)
        have hj' := (WeightedBand.inSrc_iff _ _).mp hj
        simp only [Fin.getElem_fin] at hj'
        by_cases hjs : bands[j.1].srcStart + bands[j.1].len = M
        · have hjeq := huniqA _ (List.getElem_mem j.2) hjs
          rw [hjeq] at hj'
          have hrm : 0 < rem := by omega
          let bA' : WeightedBand := { bA with len := rem }
          refine ⟨bA', List.mem_flatMap.mpr ⟨bA, hbA, by simp [hsA, hrm, bA']⟩, ?_⟩
          exact (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bA']; omega⟩
        · by_cases hjt : M - R ≤ bands[j.1].tgtStart
          · let bj := bands[j.1]
            let bj' : WeightedBand :=
              { bj with tgtStart := bj.tgtStart - q * R, weight := bj.weight + q * bA.weight }
            refine ⟨bj', List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2,
              by simp [bj, hjs, hjt, bj']⟩, ?_⟩
            exact (WeightedBand.inSrc_iff _ _).mpr hj'
          · exact ⟨bands[j.1],
              List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, hjt]⟩, hj⟩
      · dsimp only [newBands, move1Bands]
        apply flatMap_disjoint_of_length_le_one bands _ (fun (b : WeightedBand) => b.inSrc x)
        · intro c _; split_ifs <;> simp
        · intro p q' hpq b₁ hb₁ b₂ hb₂ ⟨h1, h2⟩
          have hsub : ∀ (idx : Fin bands.length) (b : WeightedBand),
              b ∈ (if bands[idx].srcStart + bands[idx].len = M then
                    (if 0 < rem then
                      [WeightedBand.mk bands[idx].srcStart bands[idx].tgtStart
                        rem bands[idx].weight]
                    else [])
                  else if M - R ≤ bands[idx].tgtStart then
                    [WeightedBand.mk bands[idx].srcStart (bands[idx].tgtStart - q * R)
                      bands[idx].len (bands[idx].weight + q * bA.weight)]
                  else [bands[idx]]) →
              b.inSrc x → bands[idx].inSrc x := by
            intro idx b hb hbx
            have hbx' := (WeightedBand.inSrc_iff _ _).mp hbx
            by_cases hcs : bands[idx].srcStart + bands[idx].len = M
            · have hceq := huniqA _ (List.getElem_mem idx.2) hcs
              simp only [hcs, ↓reduceIte] at hb
              by_cases hrm : 0 < rem
              · simp only [hrm, ↓reduceIte, List.mem_singleton] at hb
                subst hb; dsimp at hbx'
                rw [WeightedBand.inSrc_iff]
                simp only [Fin.getElem_fin] at hbx' ⊢
                rw [hceq] at hbx' ⊢; omega
              · simp [hrm] at hb
            · simp only [hcs, ↓reduceIte] at hb
              by_cases hct : M - R ≤ bands[idx].tgtStart
              · simp only [hct, ↓reduceIte, List.mem_singleton] at hb
                subst hb; exact (WeightedBand.inSrc_iff _ _).mpr hbx'
              · simp only [hct, ↓reduceIte, List.mem_singleton] at hb
                subst hb; exact (WeightedBand.inSrc_iff _ _).mpr hbx'
          exact hv.src_disjoint hpq ⟨hsub p b₁ hb₁ h1, hsub q' b₂ hb₂ h2⟩
    · intro y hy
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inTgt y)
      · by_cases hy1 : y < bA.tgtStart
        · obtain ⟨j, hj, _⟩ := hv.tgt_part y (by omega)
          have hj' := (WeightedBand.inTgt_iff _ _).mp hj
          simp only [Fin.getElem_fin] at hj'
          have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
            intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
          have hjt : ¬ (M - R ≤ bands[j.1].tgtStart) := by omega
          exact ⟨bands[j.1],
            List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, hjt]⟩, hj⟩
        · by_cases hy2 : y < bA.tgtStart + rem
          · have hrm : 0 < rem := by omega
            let bA' : WeightedBand := { bA with len := rem }
            refine ⟨bA', List.mem_flatMap.mpr ⟨bA, hbA, by simp [hsA, hrm, bA']⟩, ?_⟩
            exact (WeightedBand.inTgt_iff _ _).mpr ⟨by dsimp [bA']; omega, by dsimp [bA']; omega⟩
          · obtain ⟨j, hj, _⟩ := hv.tgt_part (y + q * R) (by omega)
            have hj' := (WeightedBand.inTgt_iff _ _).mp hj
            simp only [Fin.getElem_fin] at hj'
            have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
              intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
            have hjt : M - R ≤ bands[j.1].tgtStart := by
              rcases (hother _ (List.getElem_mem j.2) hjs).2 with hlt | hge
              · omega
              · exact hge
            let bj := bands[j.1]
            let bj' : WeightedBand :=
              { bj with tgtStart := bj.tgtStart - q * R, weight := bj.weight + q * bA.weight }
            refine ⟨bj', List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2,
              by simp [bj, hjs, hjt, bj']⟩, ?_⟩
            exact (WeightedBand.inTgt_iff _ _).mpr ⟨by dsimp [bj', bj]; omega,
              by dsimp [bj', bj]; omega⟩
      · dsimp only [newBands, move1Bands]
        apply flatMap_disjoint_of_length_le_one bands _ (fun (b : WeightedBand) => b.inTgt y)
        · intro c _; split_ifs <;> simp
        · intro p q' hpq b₁ hb₁ b₂ hb₂ ⟨h1, h2⟩
          have hcls : ∀ (idx : Fin bands.length) (b : WeightedBand),
              b ∈ (if bands[idx].srcStart + bands[idx].len = M then
                    (if 0 < rem then
                      [WeightedBand.mk bands[idx].srcStart bands[idx].tgtStart
                        rem bands[idx].weight]
                    else [])
                  else if M - R ≤ bands[idx].tgtStart then
                    [WeightedBand.mk bands[idx].srcStart (bands[idx].tgtStart - q * R)
                      bands[idx].len (bands[idx].weight + q * bA.weight)]
                  else [bands[idx]]) →
              b.inTgt y →
              (y < bA.tgtStart ∧ bands[idx].inTgt y) ∨
              (bA.tgtStart ≤ y ∧ y < bA.tgtStart + rem ∧ bands[idx] = bA) ∨
              (bA.tgtStart + rem ≤ y ∧ bands[idx].inTgt (y + q * R)) := by
            intro idx b hb hby
            have hby' := (WeightedBand.inTgt_iff _ _).mp hby
            by_cases hcs : bands[idx].srcStart + bands[idx].len = M
            · have hceq := huniqA _ (List.getElem_mem idx.2) hcs
              simp only [hcs, ↓reduceIte] at hb
              by_cases hrm : 0 < rem
              · simp only [hrm, ↓reduceIte, List.mem_singleton] at hb
                subst hb; dsimp at hby'
                simp only [Fin.getElem_fin] at hby' ⊢
                rw [hceq] at hby'
                exact Or.inr (Or.inl ⟨hby'.1, hby'.2, hceq⟩)
              · simp [hrm] at hb
            · have ht := (hother _ (List.getElem_mem idx.2) hcs).2
              simp only [hcs, ↓reduceIte] at hb
              by_cases hct : M - R ≤ bands[idx].tgtStart
              · simp only [hct, ↓reduceIte, List.mem_singleton] at hb; subst hb; dsimp at hby'
                simp only [Fin.getElem_fin] at hby' hct
                exact Or.inr (Or.inr ⟨by omega,
                  (WeightedBand.inTgt_iff _ _).mpr ⟨by simp only [Fin.getElem_fin]; omega,
                    by simp only [Fin.getElem_fin]; omega⟩⟩)
              · simp only [hct, ↓reduceIte, List.mem_singleton] at hb; subst hb
                simp only [Fin.getElem_fin] at hby' hct
                have hlt : bands[idx.1].tgtStart + bands[idx.1].len ≤ bA.tgtStart := by omega
                exact Or.inl ⟨by omega,
                  (WeightedBand.inTgt_iff _ _).mpr ⟨hby'.1, hby'.2⟩⟩
          rcases hcls p b₁ hb₁ h1 with ⟨hp1, hpt⟩ | ⟨hp1, hp2, hpA⟩ | ⟨hp1, hpt⟩ <;>
            rcases hcls q' b₂ hb₂ h2 with ⟨hq1, hqt⟩ | ⟨hq1, hq2, hqA⟩ | ⟨hq1, hqt⟩
          · exact hv.tgt_disjoint hpq ⟨hpt, hqt⟩
          · omega
          · omega
          · omega
          · exact hv.src_disjoint hpq (x := bA.srcStart)
              ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by rw [hpA], by rw [hpA]; omega⟩,
               (WeightedBand.inSrc_iff _ _).mpr ⟨by rw [hqA], by rw [hqA]; omega⟩⟩
          · omega
          · omega
          · omega
          · exact hv.tgt_disjoint hpq ⟨hpt, hqt⟩
  have hfr : IsFirstReturn bands newBands cut := by
    rw [isFirstReturn_iff]
    intro y hy
    obtain ⟨j, hj, _⟩ := hv.src_part y (by omega)
    have hj' := (WeightedBand.inSrc_iff _ _).mp hj
    simp only [Fin.getElem_fin] at hj'
    by_cases hjs : bands[j.1].srcStart + bands[j.1].len = M
    · have hjeq := huniqA _ (List.getElem_mem j.2) hjs
      rw [hjeq] at hj'
      have hrm : 0 < rem := by omega
      let bA' : WeightedBand := { bA with len := rem }
      have hmem : bA' ∈ newBands :=
        List.mem_flatMap.mpr ⟨bA, hbA, by simp [hsA, hrm, bA']⟩
      have hkin : bA'.inSrc y := (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bA']; omega⟩
      refine ⟨1, le_refl 1, ?_⟩
      rw [weightedSteps_one, weightedStep_eq_of_mem_band hv hbA
        ((WeightedBand.inSrc_iff _ _).mpr hj'), weightedStep_eq_of_mem_band hv' hmem hkin]
    · by_cases hjt : M - R ≤ bands[j.1].tgtStart
      · let bj := bands[j.1]
        let b' : WeightedBand :=
          { bj with tgtStart := bj.tgtStart - q * R, weight := bj.weight + q * bA.weight }
        have hmem : b' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2, by simp [bj, hjs, hjt, b']⟩
        have hkin : b'.inSrc y := (WeightedBand.inSrc_iff _ _).mpr hj'
        refine ⟨q + 1, by omega, ?_⟩
        rw [weightedSteps_succ, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hkin]
        have htl := hv.tgt_le _ (List.getElem_mem j.2)
        have hqR : (q - 1) * R + R = q * R := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
        have hshift := weightedSteps_shift_down (R := R) hv hbA hsA rfl q
          (y - bands[j.1].srcStart + bands[j.1].tgtStart) (Or.inr (by omega)) (by omega)
        dsimp only [b', bj]
        rw [hshift]
        exact Prod.ext (by dsimp only; omega) rfl
      · have hmem : bands[j.1] ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, hjt]⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hj]
  have hlen0 : rem = 0 → newBands.length + 1 = bands.length := by
    intro hrem0
    have haux : ∀ (l : List WeightedBand), l.Nodup → bA ∈ l →
        (∀ c ∈ l, c.srcStart + c.len = M → c = bA) →
        (move1Bands l M R q rem bA.weight).length + 1 = l.length := by
      intro l
      induction l with
      | nil => intro _ h _; cases h
      | cons c cs ih =>
        intro hnd hmem hu
        rw [List.nodup_cons] at hnd
        simp only [move1Bands, List.flatMap_cons, List.length_append, List.length_cons]
        by_cases hcs : c.srcStart + c.len = M
        · have hceq := hu c List.mem_cons_self hcs; subst hceq
          simp only [hcs, hrem0, lt_self_iff_false, ↓reduceIte, List.length_nil, Nat.zero_add]
          have h1 : ∀ d ∈ cs, d.srcStart + d.len ≠ M := fun d hd heq =>
            hnd.1 (hu d (List.mem_cons_of_mem _ hd) heq ▸ hd)
          have hlen_cs := move1Bands_length_of_forall_ne cs M R q 0 c.weight h1
          dsimp only [move1Bands] at hlen_cs
          simp only [lt_self_iff_false, ↓reduceIte] at hlen_cs
          rw [hlen_cs]
        · have hlen1 : (if M - R ≤ c.tgtStart then
              [WeightedBand.mk c.srcStart (c.tgtStart - q * R) c.len (c.weight + q * bA.weight)]
            else [c]).length = 1 := by
            split_ifs <;> rfl
          simp only [hcs, ↓reduceIte, hlen1]
          rcases List.mem_cons.mp hmem with rfl | hcs'
          · exact (hcs hsA).elim
          · have := ih hnd.2 hcs' (fun d hd => hu d (List.mem_cons_of_mem _ hd))
            dsimp only [move1Bands] at this; omega
    exact haux bands hv.nodup hbA huniqA
  have hlen1 : 0 < rem → newBands.length = bands.length := by
    intro hrm
    have haux : ∀ (l : List WeightedBand),
        (move1Bands l M R q rem bA.weight).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons c cs ih =>
        simp only [move1Bands, List.flatMap_cons, List.length_append, List.length_cons]
        have h1 : (if c.srcStart + c.len = M then
            (if 0 < rem then
              [WeightedBand.mk c.srcStart c.tgtStart rem c.weight] else [])
          else if M - R ≤ c.tgtStart then
            [WeightedBand.mk c.srcStart (c.tgtStart - q * R) c.len
              (c.weight + q * bA.weight)]
          else [c]).length = 1 := by
          split_ifs <;> simp_all
        rw [h1]; dsimp only [move1Bands] at ih; omega
    exact haux bands
  exact ⟨hv', hfr, hlen0, hlen1⟩

/-- Duality identity: `move2Bands` is the source/target flip of `move1Bands`. -/
theorem move2Bands_eq_flip_move1 (bands : List WeightedBand) (M S q rem wB : ℕ) :
    move2Bands bands M S q rem wB =
      (move1Bands (bands.map WeightedBand.flip) M S q rem wB).map WeightedBand.flip := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [move2Bands, move1Bands, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [← ih]
    congr 1
    simp only [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart, WeightedBand.flip_len]
    split_ifs <;> simp [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart,
      WeightedBand.flip_len, WeightedBand.flip_weight, WeightedBand.ext_iff]

/-- Validity, first-return property, and length bounds for Move 2 (`b ≥ S > 0`), proved by duality
with Move 1. -/
theorem move2_valid {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (hsB_lt : bB.srcStart + bB.len < M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hSb : M - (bB.srcStart + bB.len) ≤ bB.len) :
    let S := M - (bB.srcStart + bB.len)
    let q := bB.len / S
    let rem := bB.len % S
    let cut := M - q * S
    let newBands := move2Bands bands M S q rem bB.weight
    IsValidWeightedIET cut newBands ∧ IsFirstReturn bands newBands cut ∧
      (rem = 0 → newBands.length + 1 = bands.length) ∧
      (0 < rem → newBands.length = bands.length) := by
  intro S q rem cut newBands
  have h1 := move1_valid hv.flip (bA := bB.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩)
    (by simp [htB]) (by simp [hsB_lt])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (by simp [hSb])
  obtain ⟨hv1, _, hlen0', hlen1'⟩ := h1
  have hv' : IsValidWeightedIET cut newBands := by
    change IsValidWeightedIET cut (move2Bands bands M S q rem bB.weight)
    rw [move2Bands_eq_flip_move1]
    simpa [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart, WeightedBand.flip_len,
      WeightedBand.flip_weight] using hv1.flip
  have hlen0 : rem = 0 → newBands.length + 1 = bands.length := by
    intro h0
    have := hlen0' (by simpa [WeightedBand.flip_len, WeightedBand.flip_srcStart,
      WeightedBand.flip_tgtStart] using h0)
    dsimp only [newBands]
    rw [move2Bands_eq_flip_move1, List.length_map]
    simpa [List.length_map, WeightedBand.flip_len, WeightedBand.flip_srcStart,
      WeightedBand.flip_tgtStart, WeightedBand.flip_weight] using this
  have hlen1 : 0 < rem → newBands.length = bands.length := by
    intro h0
    have := hlen1' (by simpa [WeightedBand.flip_len, WeightedBand.flip_srcStart,
      WeightedBand.flip_tgtStart] using h0)
    dsimp only [newBands]
    rw [move2Bands_eq_flip_move1, List.length_map]
    simpa [List.length_map, WeightedBand.flip_len, WeightedBand.flip_srcStart,
      WeightedBand.flip_tgtStart, WeightedBand.flip_weight] using this
  have hS_pos : 0 < S := by omega
  have hdiv : q * S + rem = bB.len := by
    dsimp only [q, rem]
    rw [mul_comm]
    exact Nat.div_add_mod bB.len S
  have hother_src : ∀ b ∈ bands, b.tgtStart + b.len ≠ M →
      b.srcStart + b.len ≤ bB.srcStart ∨ M - S ≤ b.srcStart := by
    intro b hb hne
    have hbne : b ≠ bB := fun h => hne (h ▸ htB)
    have hpos := hv.len_pos b hb
    have hleB := hv.src_le bB hbB
    by_contra hnot; push Not at hnot
    exact hv.src_disjoint_mem hb hbB hbne (x := max b.srcStart bB.srcStart)
      ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hfr : IsFirstReturn bands newBands cut := by
    rw [isFirstReturn_iff]
    intro y hy
    by_cases hy1 : y < bB.srcStart
    · obtain ⟨j, hj, _⟩ := hv.src_part y (by omega)
      have hj' := (WeightedBand.inSrc_iff _ _).mp hj
      simp only [Fin.getElem_fin] at hj'
      have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
        intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
      have hjs : ¬ (M - S ≤ bands[j.1].srcStart) := by omega
      have hmem : bands[j.1] ∈ newBands :=
        List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, hjs]⟩
      refine ⟨1, le_refl 1, ?_⟩
      rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
        weightedStep_eq_of_mem_band hv' hmem hj]
    · by_cases hy2 : y < bB.srcStart + rem
      · have hrm : 0 < rem := by omega
        let bB' : WeightedBand := { bB with len := rem }
        have hmem : bB' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bB, hbB, by simp [htB, hrm, bB']⟩
        have hyin : bB.inSrc y := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
        have hkin : bB'.inSrc y := (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bB']; omega,
          by dsimp [bB']; omega⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv hbB hyin,
          weightedStep_eq_of_mem_band hv' hmem hkin]
      · have hyq : y + q * S < M := by omega
        obtain ⟨j, hj, _⟩ := hv.src_part (y + q * S) hyq
        have hj' := (WeightedBand.inSrc_iff _ _).mp hj
        simp only [Fin.getElem_fin] at hj'
        have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
          intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
        have hjs : M - S ≤ bands[j.1].srcStart := by
          rcases hother_src _ (List.getElem_mem j.2) hjt with hlt | hge
          · omega
          · exact hge
        let bj := bands[j.1]
        let b' : WeightedBand :=
          { bj with srcStart := bj.srcStart - q * S, weight := bj.weight + q * bB.weight }
        have hmem : b' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2, by simp [bj, hjt, hjs, b']⟩
        have hq_pos : 0 < q := Nat.div_pos hSb hS_pos
        have hS_le : S ≤ q * S := Nat.le_mul_of_pos_left S hq_pos
        have hkin : b'.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [b', bj]; omega, by dsimp [b', bj]; omega⟩
        refine ⟨q + 1, by omega, ?_⟩
        rw [weightedSteps_succ_right]
        have hshift := weightedSteps_shift_up hv hbB htB rfl q y (by omega) hyq
        rw [hshift]
        dsimp only
        rw [weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hkin]
        ext
        · dsimp only [b', bj]; omega
        · dsimp only [b', bj]; ring
  exact ⟨hv', hfr, hlen0, hlen1⟩

end Papers.arxiv_2206_11413
