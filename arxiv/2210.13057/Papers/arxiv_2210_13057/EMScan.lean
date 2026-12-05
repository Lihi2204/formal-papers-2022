module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.EMModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External-Memory Streaming Primitives (`O(scan)` I/Os)

This module builds verified block-buffered `O(scan)` streaming primitives on top of the
operational Aggarwal–Vitter machine (`EMProg` / `EMProg.Run`) from `EMModel`:

- `emScanFold`: single-stream fold over a `DiskSlice` in `numBlocks B N` I/Os.
- `emScanMap`: single-stream stateful map/filter/fold from `inBase` to `outBase` in
  `numBlocks B N + numBlocks B N_out` I/Os.
- `emGenerate`: stream generator producing `N` elements on disk in `numBlocks B N` I/Os.
- `emReverse`: reverses a `DiskSlice` in `2 * numBlocks B N` I/Os.
- `emExtractRange`: extracts a contiguous subrange `[lo, hi)` of a `DiskSlice` in
  `≤ 2 * numBlocks B (hi - lo) + 2` I/Os (establishing the adjacency-row scanning properties of
  Preliminaries, `main.tex` L112–116).
- `emTwoStream`: synchronized two-stream merge/join/set-op/concatenation primitive in
  `numBlocks B N₁ + numBlocks B N₂ + numBlocks B N_out` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Single-stream fold (`emScanFold`) -/

/-- Control state for a single-stream streaming fold (`emScanFold`) reading `remBlocks` blocks
starting at `base` into RAM frame `0`. -/
@[ext]
structure ScanFoldCtrl (W : ℕ) (S : Type) where
  /-- Whether frame `0` currently holds an unprocessed input block. -/
  loaded : Bool
  /-- Disk base block address of the input slice. -/
  base : Fin W
  /-- Number of input blocks remaining to load. -/
  remBlocks : Fin W
  /-- Offset of the next block to read relative to `base`. -/
  idx : Fin W
  /-- Running fold accumulator. -/
  acc : S

instance instBoundedCtrlScanFold (W : ℕ) (S : Type) [BoundedCtrl W S] :
    BoundedCtrl W (ScanFoldCtrl W S) where
  numStates := 2 * BoundedCtrl.numStates W S
  numRegs := 3 + BoundedCtrl.numRegs W S
  enc :=
    let e := BoundedCtrl.enc (W := W) (Ctrl := Bool × (Fin W × Fin W × Fin W) × S)
    have hns : BoundedCtrl.numStates W (Bool × (Fin W × Fin W × Fin W) × S) =
        2 * BoundedCtrl.numStates W S := by
      change 2 * (1 * (1 * 1) * BoundedCtrl.numStates W S) = 2 * BoundedCtrl.numStates W S
      ring
    have hnr : BoundedCtrl.numRegs W (Bool × (Fin W × Fin W × Fin W) × S) =
        3 + BoundedCtrl.numRegs W S := by
      change 0 + (1 + (1 + 1) + BoundedCtrl.numRegs W S) = 3 + BoundedCtrl.numRegs W S
      omega
    ⟨fun c =>
      let p := e (c.loaded, (c.base, c.remBlocks, c.idx), c.acc)
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.loaded, (c₁.base, c₁.remBlocks, c₁.idx), c₁.acc)).1 =
          (e (c₂.loaded, (c₂.base, c₂.remBlocks, c₂.idx), c₂.acc)).1 :=
        Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.loaded, (c₁.base, c₁.remBlocks, c₁.idx), c₁.acc)).2 =
          (e (c₂.loaded, (c₂.base, c₂.remBlocks, c₂.idx), c₂.acc)).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, ⟨h2, h3, h4⟩, h5⟩
      cases c₁; cases c₂; simp_all⟩

/-- Single-stream external-memory fold over a `DiskSlice`: reads each block into frame `0`, folds
its elements internally (`0` I/Os), and returns the final accumulator `S` in
`numBlocks B N` I/Os. -/
def emScanFold {W M B : ℕ} [NeZero W] (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (f : S → EMElem W → S) :
    EMProg W M B (Fin W × Fin W × S) S where
  Ctrl := ScanFoldCtrl W S
  init inp := ⟨false, inp.1, inp.2.1, ⟨0, NeZero.pos W⟩, inp.2.2⟩
  step c frames :=
    if !c.loaded then
      if c.remBlocks.val = 0 then
        .halt c.acc
      else
        .read (c.base.val + c.idx.val) ⟨0, hF⟩
          ⟨true, c.base, c.remBlocks, c.idx, c.acc⟩
    else
      let acc' := (frames ⟨0, hF⟩).foldl f c.acc
      .internal
        ⟨false, c.base, finOfNat W (c.remBlocks.val - 1), finOfNat W (c.idx.val + 1), acc'⟩
        frames

private theorem emScanFold_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (f : S → EMElem W → S)
    {base : Fin W} {xs : List (EMElem W)}
    (hlenW : numBlocks B xs.length < W)
    {rem idx : ℕ} (hsum : idx + rem = numBlocks B xs.length)
    (acc : S) (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B base.val xs) :
    ∃ frames',
      EMExecFrom (emScanFold (W := W) (M := M) (B := B) hF f)
        (⟨false, base, ⟨rem, by omega⟩, ⟨idx, by omega⟩, acc⟩, cfg)
        ((xs.drop (idx * B)).foldl f acc, ⟨frames', cfg.disk⟩) rem := by
  induction rem generalizing idx acc cfg with
  | zero =>
      refine ⟨cfg.frames, ?_⟩
      have hge : xs.length ≤ idx * B := by
        have h1 := le_numBlocks_mul (B := B) (N := xs.length) hB
        rw [show numBlocks B xs.length = idx by omega] at h1
        exact h1
      rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
      exact EMExecFrom.halt (by simp [emScanFold])
  | succ r ih =>
      have hidx_lt : idx < numBlocks B xs.length := by omega
      have hblk := hslice idx hidx_lt
      let frames₁ := updateAt cfg.frames ⟨0, hF⟩ (cfg.disk (base.val + idx))
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun slot => ?_, hwf.2⟩
        by_cases hs : slot = ⟨0, hF⟩
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 slot]
      let acc₁ := ((xs.drop (idx * B)).take B).foldl f acc
      obtain ⟨frames', hrest⟩ :=
        ih (idx := idx + 1) (by omega) acc₁ ⟨frames₁, cfg.disk⟩ hwf₁ hslice
      refine ⟨frames', ?_⟩
      have hfold : (xs.drop (idx * B)).foldl f acc =
          (xs.drop ((idx + 1) * B)).foldl f acc₁ := by
        have hsplit : xs.drop (idx * B) =
            (xs.drop (idx * B)).take B ++ xs.drop ((idx + 1) * B) := by
          have : (idx + 1) * B = idx * B + B := by ring
          rw [this, ← List.drop_drop, List.take_append_drop]
        rw [hsplit, List.foldl_append]
      rw [hfold]
      have hread : (emScanFold (W := W) (M := M) (B := B) hF f).step
          ⟨false, base, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, acc⟩ cfg.frames =
          .read (base.val + idx) ⟨0, hF⟩
            ⟨true, base, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, acc⟩ := by
        simp [emScanFold]
      have hint : (emScanFold (W := W) (M := M) (B := B) hF f).step
          ⟨true, base, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, acc⟩ frames₁ =
          .internal ⟨false, base, ⟨r, by omega⟩, ⟨idx + 1, by omega⟩, acc₁⟩ frames₁ := by
        simp only [emScanFold, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hf0 : frames₁ ⟨0, hF⟩ = (xs.drop (idx * B)).take B := by
          simp [frames₁, hblk]
        have hr_eq : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ :=
          finOfNat_eq_mk (by omega : r + 1 - 1 < W)
        have hidx_eq : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ :=
          finOfNat_eq_mk (by omega : idx + 1 < W)
        rw [hf0, hr_eq, hidx_eq]
      have hrun := EMExecFrom.of_read hread (EMExecFrom.of_internal hint hwf₁.1 hrest)
      simpa [Nat.add_comm] using hrun

/-- Exact operational specification of `emScanFold`. -/
theorem emScanFold_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (f : S → EMElem W → S)
    {base : Fin W} {xs : List (EMElem W)}
    (hlenW : numBlocks B xs.length < W)
    (initAcc : S) (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B base.val xs) :
    ∃ frames',
      (emScanFold (W := W) (M := M) (B := B) hF f).Run
        (base, ⟨numBlocks B xs.length, hlenW⟩, initAcc) cfg
        (xs.foldl f initAcc) ⟨frames', cfg.disk⟩ (numBlocks B xs.length) := by
  obtain ⟨frames', hexec⟩ := emScanFold_loop_run hB hF f hlenW (idx := 0)
    (rem := numBlocks B xs.length) (by omega) initAcc cfg hwf hslice
  exact ⟨frames', EMProg.run_of_execFrom (by simpa [emScanFold] using hexec)⟩

/-! ### Single-stream map/filter/fold (`emScanMap`) -/

/-- Pure streaming step for `emScanMap`: processes one list and returns `(finalAcc, emitted)`. -/
@[expose]
def stepBlock {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W))
    (s : S) (blk : List (EMElem W)) : S × List (EMElem W) :=
  blk.foldl (fun (st, out) x =>
    match g st x with
    | (st', none) => (st', out)
    | (st', some y) => (st', out ++ [y])) (s, [])

theorem stepBlock_nil {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W)) (s : S) :
    stepBlock g s [] = (s, []) := rfl

theorem stepBlock_singleton {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W))
    (s : S) (x : EMElem W) :
    stepBlock g s [x] = match g s x with
      | (s', none) => (s', [])
      | (s', some y) => (s', [y]) := rfl

theorem stepBlock_append {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W))
    (s : S) (xs ys : List (EMElem W)) :
    let r₁ := stepBlock g s xs
    let r₂ := stepBlock g r₁.1 ys
    stepBlock g s (xs ++ ys) = (r₂.1, r₁.2 ++ r₂.2) := by
  have hgen : ∀ (ys : List (EMElem W)) (s0 : S) (pref : List (EMElem W)),
      ys.foldl (fun (st, out) x =>
        match g st x with
        | (st', none) => (st', out)
        | (st', some y) => (st', out ++ [y])) (s0, pref) =
      ((stepBlock g s0 ys).1, pref ++ (stepBlock g s0 ys).2) := by
    intro ys
    induction ys with
    | nil => intro s0 pref; simp [stepBlock]
    | cons y tl ih =>
        intro s0 pref
        simp only [stepBlock, List.foldl_cons]
        cases hg : g s0 y with
        | mk s1 opt =>
            cases opt with
            | none =>
                rw [ih s1 pref]
                change ((stepBlock g s1 tl).1, pref ++ (stepBlock g s1 tl).2) =
                  ((stepBlock g s1 tl).1, pref ++ (stepBlock g s1 tl).2)
                rfl
            | some z =>
                rw [ih s1 (pref ++ [z])]
                change ((stepBlock g s1 tl).1, (pref ++ [z]) ++ (stepBlock g s1 tl).2) =
                  ((tl.foldl (fun (st, out) x => match g st x with
                    | (st', none) => (st', out)
                    | (st', some y) => (st', out ++ [y])) (s1, [] ++ [z])).1,
                    pref ++ (tl.foldl (fun (st, out) x => match g st x with
                    | (st', none) => (st', out)
                    | (st', some y) => (st', out ++ [y])) (s1, [] ++ [z])).2)
                rw [List.nil_append, ih s1 [z]]
                simp [List.append_assoc]
  dsimp only
  conv_lhs => unfold stepBlock
  rw [List.foldl_append]
  exact hgen ys (stepBlock g s xs).1 (stepBlock g s xs).2

theorem stepBlock_length_le {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W))
    (s : S) (xs : List (EMElem W)) :
    (stepBlock g s xs).2.length ≤ xs.length := by
  induction xs generalizing s with
  | nil => simp [stepBlock]
  | cons x tl ih =>
      have h := stepBlock_append g s [x] tl
      simp only [List.singleton_append] at h
      rw [h]
      simp only [List.length_append, List.length_cons]
      have h1 : (stepBlock g s [x]).2.length ≤ 1 := by
        simp only [stepBlock, List.foldl_cons, List.foldl_nil]
        cases g s x with
        | mk _ opt => cases opt <;> simp
      have h2 := ih (stepBlock g s [x]).1
      omega

/-- Control state for single-stream map/filter (`emScanMap`), using 3 RAM frames (`0`, `1`, `2`). -/
@[ext]
structure ScanMapCtrl (W : ℕ) (S : Type) where
  /-- Execution phase (`0` load, `1` process frame, `2` write full block, `3` halt). -/
  phase : Fin 4
  /-- Disk base block address of the input slice. -/
  inBase : Fin W
  /-- Number of input blocks remaining to read. -/
  remBlocks : Fin W
  /-- Offset of the next input block relative to `inBase`. -/
  inIdx : Fin W
  /-- Disk base block address of the output slice. -/
  outBase : Fin W
  /-- Number of output blocks already written. -/
  outIdx : Fin W
  /-- Total number of output elements emitted so far. -/
  outCount : Fin W
  /-- Running map/filter accumulator. -/
  acc : S

instance instBoundedCtrlScanMap (W : ℕ) (S : Type) [BoundedCtrl W S] :
    BoundedCtrl W (ScanMapCtrl W S) where
  numStates := 4 * BoundedCtrl.numStates W S
  numRegs := 6 + BoundedCtrl.numRegs W S
  enc :=
    let T := Fin 4 × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × S
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 4 * BoundedCtrl.numStates W S := by
      change 4 * (1 * (1 * (1 * (1 * (1 * 1)))) * BoundedCtrl.numStates W S) =
        4 * BoundedCtrl.numStates W S
      ring
    have hnr : BoundedCtrl.numRegs W T = 6 + BoundedCtrl.numRegs W S := by
      change 0 + (1 + (1 + (1 + (1 + (1 + 1)))) + BoundedCtrl.numRegs W S) =
        6 + BoundedCtrl.numRegs W S
      omega
    ⟨fun c =>
      let p := e (c.phase, (c.inBase, c.remBlocks, c.inIdx, c.outBase, c.outIdx, c.outCount), c.acc)
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.inBase, c₁.remBlocks, c₁.inIdx, c₁.outBase, c₁.outIdx,
          c₁.outCount), c₁.acc)).1 =
          (e (c₂.phase, (c₂.inBase, c₂.remBlocks, c₂.inIdx, c₂.outBase, c₂.outIdx,
          c₂.outCount), c₂.acc)).1 := Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.inBase, c₁.remBlocks, c₁.inIdx, c₁.outBase, c₁.outIdx,
          c₁.outCount), c₁.acc)).2 =
          (e (c₂.phase, (c₂.inBase, c₂.remBlocks, c₂.inIdx, c₂.outBase, c₂.outIdx,
          c₂.outCount), c₂.acc)).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, ⟨h2, h3, h4, h5, h6, h7⟩, h8⟩
      cases c₁; cases c₂; simp_all⟩

/-- Core loop of `emScanMap` (expects frame `1` empty initially; wrapped cleanly by `emScanMap`). -/
def emScanMapCore {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B)
    {S : Type} [BoundedCtrl W S] (g : S → EMElem W → S × Option (EMElem W)) :
    EMProg W M B (Fin W × Fin W × Fin W × S) (S × Fin W) where
  Ctrl := ScanMapCtrl W S
  init inp :=
    ⟨0, inp.1, inp.2.1, ⟨0, NeZero.pos W⟩, inp.2.2.1, ⟨0, NeZero.pos W⟩,
      ⟨0, NeZero.pos W⟩, inp.2.2.2⟩
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let f1 : Fin (M / B) := ⟨1, by omega⟩
    let f2 : Fin (M / B) := ⟨2, by omega⟩
    match c.phase.val with
    | 0 =>
        if c.remBlocks.val = 0 then
          if (frames f1).isEmpty then
            .halt (c.acc, c.outCount)
          else
            .write (c.outBase.val + c.outIdx.val) f1
              ⟨3, c.inBase, c.remBlocks, c.inIdx, c.outBase, c.outIdx, c.outCount, c.acc⟩
        else
          .read (c.inBase.val + c.inIdx.val) f0
            ⟨1, c.inBase, c.remBlocks, c.inIdx, c.outBase, c.outIdx, c.outCount, c.acc⟩
    | 1 =>
        let r := stepBlock g c.acc (frames f0)
        let buf := frames f1 ++ r.2
        let newCount := finOfNat W (c.outCount.val + r.2.length)
        if B ≤ buf.length then
          let frames' := updateAt (updateAt frames f2 (buf.take B)) f1 (buf.drop B)
          .internal
            ⟨2, c.inBase, finOfNat W (c.remBlocks.val - 1), finOfNat W (c.inIdx.val + 1),
              c.outBase, c.outIdx, newCount, r.1⟩
            frames'
        else
          let frames' := updateAt frames f1 buf
          .internal
            ⟨0, c.inBase, finOfNat W (c.remBlocks.val - 1), finOfNat W (c.inIdx.val + 1),
              c.outBase, c.outIdx, newCount, r.1⟩
            frames'
    | 2 =>
        .write (c.outBase.val + c.outIdx.val) f2
          ⟨0, c.inBase, c.remBlocks, c.inIdx, c.outBase, finOfNat W (c.outIdx.val + 1),
            c.outCount, c.acc⟩
    | _ =>
        .halt (c.acc, c.outCount)

private theorem emScanMapCore_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {S : Type} [BoundedCtrl W S] (g : S → EMElem W → S × Option (EMElem W))
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {rem idx : ℕ} (hsum : idx + rem = numBlocks B xs.length)
    (acc : S) (emitted : List (EMElem W))
    (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs)
    (hemLen : emitted.length + (stepBlock g acc (xs.drop (idx * B))).2.length ≤ xs.length)
    (hbuf_eq : cfg.frames ⟨1, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    let res := stepBlock g acc (xs.drop (idx * B))
    let totalOut := emitted ++ res.2
    ∃ cfg',
      EMExecFrom (emScanMapCore (W := W) (M := M) (B := B) hF g)
        (⟨0, inBase, ⟨rem, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨idx, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩, outBase,
          ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
          ⟨emitted.length, by omega⟩, acc⟩, cfg)
        ((res.1, ⟨totalOut.length, by
          simp only [totalOut, res, List.length_append]; omega⟩), cfg')
        (rem + (numBlocks B totalOut.length - emitted.length / B)) ∧
      DiskSlice cfg'.disk B outBase.val totalOut ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B totalOut.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  induction rem generalizing idx acc emitted cfg with
  | zero =>
      dsimp only
      have hge : xs.length ≤ idx * B := by
        have h1 := le_numBlocks_mul (B := B) (N := xs.length) hB
        rw [show numBlocks B xs.length = idx by omega] at h1
        exact h1
      have hdrop : xs.drop (idx * B) = [] := List.drop_eq_nil_of_le hge
      simp only [hdrop, stepBlock, List.foldl_nil, List.append_nil]
      by_cases hrem0 : emitted.length % B = 0
      · have hdiv_eq : numBlocks B emitted.length = emitted.length / B :=
          numBlocks_of_mod_zero hB hrem0
        have hbuf_nil : cfg.frames ⟨1, by omega⟩ = [] := by
          rw [hbuf_eq]
          apply List.drop_eq_nil_of_le
          have hd := Nat.div_add_mod emitted.length B
          have hc := Nat.mul_comm B (emitted.length / B)
          omega
        refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
        · rw [hdiv_eq, Nat.sub_self, Nat.zero_add]
          exact EMExecFrom.halt (by simp [emScanMapCore, hbuf_nil])
        · intro j hj; rw [hdiv_eq] at hj; exact hfull j hj
      · have hpos : 0 < emitted.length % B := Nat.pos_of_ne_zero hrem0
        have hdiv_eq : numBlocks B emitted.length = emitted.length / B + 1 :=
          numBlocks_of_mod_pos hB hpos
        have hbuf_ne : (cfg.frames ⟨1, by omega⟩).isEmpty = false := by
          rw [hbuf_eq, List.isEmpty_eq_false_iff_exists_mem]
          have hlt : emitted.length / B * B < emitted.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            omega
          have hlen_pos : 0 < (emitted.drop ((emitted.length / B) * B)).length := by
            simp only [List.length_drop]; omega
          exact List.exists_mem_of_length_pos hlen_pos
        let disk' := updateAt cfg.disk (outBase.val + emitted.length / B)
          (cfg.frames ⟨1, by omega⟩)
        refine ⟨⟨cfg.frames, disk'⟩, ?_, ?_, ?_⟩
        · rw [hdiv_eq, Nat.add_sub_cancel_left, Nat.zero_add]
          have hwr : (emScanMapCore (W := W) (M := M) (B := B) hF g).step
              ⟨0, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                ⟨emitted.length, by omega⟩, acc⟩ cfg.frames =
              .write (outBase.val + emitted.length / B) ⟨1, by omega⟩
                ⟨3, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
                  ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                  ⟨emitted.length, by omega⟩, acc⟩ := by
            simp [emScanMapCore, hbuf_ne]
          simpa using EMExecFrom.of_write hwr (EMExecFrom.halt (by simp [emScanMapCore]))
        · intro j hj
          rw [hdiv_eq] at hj
          by_cases hjeq : j = emitted.length / B
          · subst hjeq
            simp only [disk', updateAt_self, hbuf_eq]
            have hle : (emitted.drop (emitted.length / B * B)).length ≤ B := by
              simp only [List.length_drop]
              have hd := Nat.div_add_mod emitted.length B
              have hlt := Nat.mod_lt emitted.length hB
              have hc := Nat.mul_comm B (emitted.length / B)
              omega
            exact (List.take_of_length_le hle).symm
          · have hlt : j < emitted.length / B := by omega
            have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
            simp only [disk', updateAt_of_ne _ _ hne]
            exact hfull j hlt
        · intro a ha
          rw [hdiv_eq] at ha
          have hne : a ≠ outBase.val + emitted.length / B := by
            rcases ha with ha | ha
            · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) ha)
          simp [disk', hne]
  | succ r ih =>
      dsimp only
      have hidx_lt : idx < numBlocks B xs.length := by omega
      have hblk := hslice idx hidx_lt
      have hsplit : xs.drop (idx * B) =
          (xs.drop (idx * B)).take B ++ xs.drop ((idx + 1) * B) := by
        have : (idx + 1) * B = idx * B + B := by ring
        rw [this, ← List.drop_drop, List.take_append_drop]
      have happ := stepBlock_append g acc ((xs.drop (idx * B)).take B) (xs.drop ((idx + 1) * B))
      rw [← hsplit] at happ
      set r₁ := stepBlock g acc ((xs.drop (idx * B)).take B)
      set r₂ := stepBlock g r₁.1 (xs.drop ((idx + 1) * B))
      have hr₁_len : r₁.2.length ≤ B :=
        (stepBlock_length_le g acc _).trans (List.length_take_le B _)
      have hbuf_len : (cfg.frames ⟨1, by omega⟩).length = emitted.length % B := by
        rw [hbuf_eq, List.length_drop]
        have hd := Nat.div_add_mod emitted.length B
        have hc := Nat.mul_comm B (emitted.length / B)
        omega
      have hbuf_lt : (cfg.frames ⟨1, by omega⟩).length < B := by
        rw [hbuf_len]; exact Nat.mod_lt _ hB
      let f0 : Fin (M / B) := ⟨0, by omega⟩
      let f1 : Fin (M / B) := ⟨1, by omega⟩
      let f2 : Fin (M / B) := ⟨2, by omega⟩
      have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
      have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
      let frames₁ := updateAt cfg.frames f0 (cfg.disk (inBase.val + idx))
      have hf1_eq : frames₁ f1 = cfg.frames f1 := by simp [frames₁, hf01.symm]
      have hf0_eq : frames₁ f0 = (xs.drop (idx * B)).take B := by simp [frames₁, hblk]
      let buf := frames₁ f1 ++ r₁.2
      have hbuf_total_le : buf.length < 2 * B := by
        have hlt1 : (cfg.frames f1).length < B := hbuf_lt
        simp only [buf, List.length_append, hf1_eq]
        omega
      let emitted₁ := emitted ++ r₁.2
      have hem₁_len : emitted₁.length = emitted.length + r₁.2.length := List.length_append
      have hem₁_bound : emitted₁.length + r₂.2.length ≤ xs.length := by
        have htot : (stepBlock g acc (xs.drop (idx * B))).2.length =
            r₁.2.length + r₂.2.length := by
          rw [happ]; exact List.length_append
        omega
      have hread : (emScanMapCore (W := W) (M := M) (B := B) hF g).step
          ⟨0, inBase, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
            ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
            ⟨emitted.length, by omega⟩, acc⟩ cfg.frames =
          .read (inBase.val + idx) f0
            ⟨1, inBase, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
              ⟨emitted.length, by omega⟩, acc⟩ := by
        simp [emScanMapCore, f0]
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun slot => ?_, hwf.2⟩
        by_cases hs : slot = f0
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 slot]
      have hdrop_em₁ : emitted₁.drop ((emitted.length / B) * B) = buf := by
        dsimp only [emitted₁, buf]
        rw [hf1_eq, show cfg.frames f1 = emitted.drop (emitted.length / B * B) from hbuf_eq]
        exact List.drop_append_of_le_length (Nat.div_mul_le_self emitted.length B)
      have htot_eq : emitted ++ (stepBlock g acc (xs.drop (idx * B))).2 = emitted₁ ++ r₂.2 := by
        dsimp only at happ; rw [happ]; simp [emitted₁, r₁, r₂, List.append_assoc]
      have hacc_eq : (stepBlock g acc (xs.drop (idx * B))).1 = r₂.1 := by
        dsimp only at happ; rw [happ]
      by_cases hflush : B ≤ buf.length
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B + 1 := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            have hbl : (frames₁ f1).length = emitted.length % B := by rw [hf1_eq]; exact hbuf_len
            simp only [emitted₁, buf, List.length_append]
            omega
          have hmul : (emitted.length / B + 1) * B = (emitted.length / B) * B + B := by ring
          have h2 : emitted₁.length = B * (emitted.length / B + 1) + (buf.length - B) := by
            have := Nat.mul_comm B (emitted.length / B + 1); omega
          have hltB : buf.length - B < B := by omega
          rw [h2, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hltB, Nat.add_zero]
        let frames₂ := updateAt (updateAt frames₁ f2 (buf.take B)) f1 (buf.drop B)
        let disk₂ := updateAt cfg.disk (outBase.val + emitted.length / B) (buf.take B)
        have hwf₂ : (EMConfig.mk frames₂ disk₂).WellFormed B := by
          refine ⟨fun slot => ?_, fun a => ?_⟩
          · by_cases hs1 : slot = f1
            · subst hs1; simp only [frames₂, updateAt_self, List.length_drop]; omega
            · by_cases hs2 : slot = f2
              · subst hs2; simp only [frames₂, updateAt_of_ne _ _ hs1, updateAt_self]
                exact List.length_take_le B buf
              · simp [frames₂, hs1, hs2, hwf₁.1 slot]
          · by_cases ha : a = outBase.val + emitted.length / B
            · subst ha; simp only [disk₂, updateAt_self]; exact List.length_take_le B buf
            · simp [disk₂, ha, hwf.2 a]
        have hslice₂ : DiskSlice disk₂ B inBase.val xs := by
          apply hslice.updateAt_of_disjoint
          have h2 : (emitted.length / B + 1) * B ≤ xs.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            have hbl : (frames₁ f1).length = emitted.length % B := by rw [hf1_eq]; exact hbuf_len
            have hbuf_eq' : buf.length = emitted.length % B + r₁.2.length := by
              simp only [buf, List.length_append, hbl]
            have hmul : (emitted.length / B + 1) * B = (emitted.length / B) * B + B := by ring
            omega
          have h3 := le_numBlocks_mul (B := B) (N := xs.length) hB
          have hdiv_lt : emitted.length / B < numBlocks B xs.length := by nlinarith
          rcases hdisj with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (h.trans (Nat.le_add_right _ _))
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          rw [hdiv_em₁]; simp only [frames₂, updateAt_self]
          rw [show (emitted.length / B + 1) * B = emitted.length / B * B + B by ring,
            ← List.drop_drop, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            disk₂ (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          by_cases hjeq : j = emitted.length / B
          · subst hjeq; simp only [disk₂, updateAt_self, hdrop_em₁]
          · have hlt : j < emitted.length / B := by omega
            have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
            simp only [disk₂, updateAt_of_ne _ _ hne]
            rw [hfull j hlt]
            have hle : j * B + B ≤ emitted.length := by
              have := Nat.div_mul_le_self emitted.length B; nlinarith
            simp only [emitted₁]
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (idx := idx + 1) (by omega) r₁.1 emitted₁ ⟨frames₂, disk₂⟩ hwf₂ hslice₂
            hem₁_bound hbuf₂ hfull₂
        refine ⟨cfg', ?_, by simpa [htot_eq] using hds', ?_⟩
        · have hio_eq : 1 + (1 + (r + (numBlocks B (emitted₁ ++ r₂.2).length -
              emitted₁.length / B))) =
              r + 1 + (numBlocks B (emitted ++ (stepBlock g acc (xs.drop (idx * B))).2).length -
              emitted.length / B) := by
            rw [htot_eq, hdiv_em₁]
            have h1 := div_le_numBlocks (B := B) (N := (emitted₁ ++ r₂.2).length) hB
            have h2 : emitted₁.length / B ≤ (emitted₁ ++ r₂.2).length / B :=
              Nat.div_le_div_right (by simp)
            omega
          have hint : (emScanMapCore (W := W) (M := M) (B := B) hF g).step
              ⟨1, inBase, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                ⟨emitted.length, by omega⟩, acc⟩ frames₁ =
              .internal
                ⟨2, inBase, ⟨r, by omega⟩, ⟨idx + 1, by omega⟩, outBase,
                  ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                  ⟨emitted₁.length, by omega⟩, r₁.1⟩ frames₂ := by
            dsimp only [emScanMapCore]
            rw [show frames₁ ⟨0, by omega⟩ = (xs.drop (idx * B)).take B from hf0_eq]
            change (if B ≤ buf.length then _ else _) = _
            simp only [hflush, ↓reduceIte]
            have hr_eq : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ :=
              finOfNat_eq_mk (by omega : r + 1 - 1 < W)
            have hidx_eq : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ :=
              finOfNat_eq_mk (by omega : idx + 1 < W)
            have hcnt_eq : finOfNat W (emitted.length + r₁.2.length) =
                ⟨emitted₁.length, by omega⟩ :=
              Fin.ext (by rw [finOfNat_val (by omega)]; exact hem₁_len.symm)
            rw [hr_eq, hidx_eq, hcnt_eq]
          have hwr : (emScanMapCore (W := W) (M := M) (B := B) hF g).step
              ⟨2, inBase, ⟨r, by omega⟩, ⟨idx + 1, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                ⟨emitted₁.length, by omega⟩, r₁.1⟩ frames₂ =
              .write (outBase.val + emitted.length / B) f2
                ⟨0, inBase, ⟨r, by omega⟩, ⟨idx + 1, by omega⟩, outBase,
                  ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩,
                  ⟨emitted₁.length, by omega⟩, r₁.1⟩ := by
            dsimp only [emScanMapCore, f2]
            have hoidx : finOfNat W (emitted.length / B + 1) =
                ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩ := by
              apply Fin.ext; dsimp only
              rw [finOfNat_val (by have := Nat.div_le_self emitted₁.length B; omega), ← hdiv_em₁]
            rw [hoidx]; rfl
          have hf2_eq : frames₂ f2 = buf.take B := by simp [frames₂, hf12.symm]
          have hstep_all : EMExecFrom (emScanMapCore (W := W) (M := M) (B := B) hF g)
              (⟨0, inBase, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                ⟨emitted.length, by omega⟩, acc⟩, cfg)
              ((r₂.1, ⟨(emitted₁ ++ r₂.2).length, by simp [emitted₁]; omega⟩), cfg')
              (1 + (1 + (r + (numBlocks B (emitted₁ ++ r₂.2).length - emitted₁.length / B)))) := by
            exact EMExecFrom.of_read hread
              (EMExecFrom.of_internal hint hwf₂.1
                (EMExecFrom.of_write hwr (by simpa [disk₂, hf2_eq] using hrest)))
          rw [hio_eq] at hstep_all
          simpa [htot_eq, hacc_eq] using hstep_all
        · intro a ha
          rw [htot_eq] at ha
          rw [hout' a ha]
          have h1 := div_le_numBlocks (B := B) (N := (emitted₁ ++ r₂.2).length) hB
          have h2 : emitted₁.length / B ≤ (emitted₁ ++ r₂.2).length / B :=
            Nat.div_le_div_right (by simp)
          have hlt_nb : emitted.length / B < numBlocks B (emitted₁ ++ r₂.2).length := by omega
          have hne : a ≠ outBase.val + emitted.length / B := by
            rcases ha with ha | ha
            · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hlt_nb _) ha)
          simp [disk₂, hne]
      · have hbuf_lt_B : buf.length < B := Nat.lt_of_not_ge hflush
        have hdiv_em₁ : emitted₁.length / B = emitted.length / B := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            have hbl : (frames₁ f1).length = emitted.length % B := by rw [hf1_eq]; exact hbuf_len
            simp only [emitted₁, buf, List.length_append]
            omega
          rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt hbuf_lt_B, Nat.add_zero]
        let frames₂ := updateAt frames₁ f1 buf
        have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
          refine ⟨fun slot => ?_, hwf.2⟩
          by_cases hs1 : slot = f1
          · subst hs1; simp only [frames₂, updateAt_self]; omega
          · simp [frames₂, hs1, hwf₁.1 slot]
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          rw [hdiv_em₁]; simp [frames₂, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            cfg.disk (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          rw [hfull j hj]
          have hle : j * B + B ≤ emitted.length := by
            have := Nat.div_mul_le_self emitted.length B; nlinarith
          simp only [emitted₁]
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (idx := idx + 1) (by omega) r₁.1 emitted₁ ⟨frames₂, cfg.disk⟩ hwf₂ hslice
            hem₁_bound hbuf₂ hfull₂
        refine ⟨cfg', ?_, by simpa [htot_eq] using hds', ?_⟩
        · have hio_eq : 1 + (r + (numBlocks B (emitted₁ ++ r₂.2).length -
              emitted₁.length / B)) =
              r + 1 + (numBlocks B (emitted ++ (stepBlock g acc (xs.drop (idx * B))).2).length -
              emitted.length / B) := by
            rw [htot_eq, hdiv_em₁]; omega
          have hint : (emScanMapCore (W := W) (M := M) (B := B) hF g).step
              ⟨1, inBase, ⟨r + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
                ⟨emitted.length, by omega⟩, acc⟩ frames₁ =
              .internal
                ⟨0, inBase, ⟨r, by omega⟩, ⟨idx + 1, by omega⟩, outBase,
                  ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩,
                  ⟨emitted₁.length, by omega⟩, r₁.1⟩ frames₂ := by
            dsimp only [emScanMapCore]
            rw [show frames₁ ⟨0, by omega⟩ = (xs.drop (idx * B)).take B from hf0_eq]
            change (if B ≤ buf.length then _ else _) = _
            simp only [hflush, ↓reduceIte]
            have hr_eq : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ :=
              finOfNat_eq_mk (by omega : r + 1 - 1 < W)
            have hidx_eq : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ :=
              finOfNat_eq_mk (by omega : idx + 1 < W)
            have hcnt_eq : finOfNat W (emitted.length + r₁.2.length) =
                ⟨emitted₁.length, by omega⟩ :=
              Fin.ext (by rw [finOfNat_val (by omega)]; exact hem₁_len.symm)
            have hdiv_fin : (⟨emitted.length / B, by
                have := Nat.div_le_self emitted.length B; omega⟩ : Fin W) =
                ⟨emitted₁.length / B, by
                have := Nat.div_le_self emitted₁.length B; omega⟩ := Fin.ext hdiv_em₁.symm
            rw [hr_eq, hidx_eq, hcnt_eq, hdiv_fin]
          have hstep_all := EMExecFrom.of_read hread (EMExecFrom.of_internal hint hwf₂.1 hrest)
          rw [hio_eq] at hstep_all
          simpa [htot_eq, hacc_eq] using hstep_all
        · intro a ha; rw [htot_eq] at ha; exact hout' a ha

/-- Single-stream external-memory map/filter/fold: clears frame `1`, then runs `emScanMapCore`. -/
def emScanMap {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B)
    {S : Type} [BoundedCtrl W S] (g : S → EMElem W → S × Option (EMElem W)) :
    EMProg W M B (Fin W × Fin W × Fin W × S) (S × Fin W) :=
  let clearF1 : EMProg W M B (Fin W × Fin W × Fin W × S) (Fin W × Fin W × Fin W × S) :=
    { Ctrl := Bool × (Fin W × Fin W × Fin W × S)
      init x := (false, x)
      step
        | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
        | (true, x), _ => .halt x }
  clearF1.comp (emScanMapCore hF g)

/-- Exact operational specification of `emScanMap`. -/
theorem emScanMap_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {S : Type} [BoundedCtrl W S] (g : S → EMElem W → S × Option (EMElem W))
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    (initAcc : S) (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    let res := stepBlock g initAcc xs
    ∃ cfg',
      (emScanMap (W := W) (M := M) (B := B) hF g).Run
        (inBase, ⟨numBlocks B xs.length, by
          have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩, outBase, initAcc) cfg
        (res.1, ⟨res.2.length, by
          have := stepBlock_length_le g initAcc xs
          change (stepBlock g initAcc xs).2.length < W; omega⟩) cfg'
        (numBlocks B xs.length + numBlocks B res.2.length) ∧
      DiskSlice cfg'.disk B outBase.val res.2 ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B res.2.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  have hnbW : numBlocks B xs.length < W := by
    have := numBlocks_le_self (B := B) (N := xs.length) hB; omega
  let frames0 := updateAt cfg.frames ⟨1, by omega⟩ []
  have hwf0 : (EMConfig.mk frames0 cfg.disk).WellFormed B := by
    refine ⟨fun slot => ?_, hwf.2⟩
    by_cases hs : slot = ⟨1, by omega⟩
    · subst hs; simp [frames0]
    · simp [frames0, hs, hwf.1 slot]
  let inp : Fin W × Fin W × Fin W × S := (inBase, ⟨numBlocks B xs.length, hnbW⟩, outBase, initAcc)
  have hclear : EMProg.Run
      (EMProg.mk (W := W) (M := M) (B := B) (Ctrl := Bool × (Fin W × Fin W × Fin W × S))
        (init := fun x => (false, x))
        (step := fun
          | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
          | (true, x), _ => .halt x))
      inp cfg inp ⟨frames0, cfg.disk⟩ 0 :=
    EMExecFrom.of_internal rfl hwf0.1 (EMExecFrom.halt rfl)
  obtain ⟨cfg', hrun, hds, hout⟩ :=
    emScanMapCore_loop_run hB hF g hxsW hdisj (idx := 0) (rem := numBlocks B xs.length) (by omega)
      initAcc [] ⟨frames0, cfg.disk⟩ hwf0 hslice
      (by simpa using stepBlock_length_le g initAcc xs)
      (by simp [frames0]) (by intro j hj; simp at hj)
  have hrun' : (emScanMapCore (W := W) (M := M) (B := B) hF g).Run inp ⟨frames0, cfg.disk⟩
      ((stepBlock g initAcc xs).1, ⟨(stepBlock g initAcc xs).2.length, by
        have := stepBlock_length_le g initAcc xs; omega⟩) cfg'
      (numBlocks B xs.length + numBlocks B (stepBlock g initAcc xs).2.length) :=
    EMProg.run_of_execFrom (by simpa [emScanMapCore, inp] using hrun)
  refine ⟨cfg', ?_, by simpa using hds, by simpa using hout⟩
  have hcomp := EMProg.run_comp hwf hclear hrun'
  simpa [emScanMap] using hcomp

/-! ### Stream generator (`emGenerate`) -/

/-- Pure iterative generator producing `k` elements from state `s` via
`gen : S → S × EMElem W`. -/
@[expose]
def genList {W : ℕ} {S : Type} (gen : S → S × EMElem W) : ℕ → S → S × List (EMElem W)
  | 0, s => (s, [])
  | k + 1, s =>
      let (s₁, x) := gen s
      let (s₂, xs) := genList gen k s₁
      (s₂, x :: xs)

theorem genList_zero {W : ℕ} {S : Type} (gen : S → S × EMElem W) (s : S) :
    genList gen 0 s = (s, []) := rfl

theorem genList_succ {W : ℕ} {S : Type} (gen : S → S × EMElem W) (k : ℕ) (s : S) :
    genList gen (k + 1) s =
      let (s₁, x) := gen s
      let (s₂, xs) := genList gen k s₁
      (s₂, x :: xs) := rfl

theorem genList_length {W : ℕ} {S : Type} (gen : S → S × EMElem W) (k : ℕ) (s : S) :
    (genList gen k s).2.length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [genList, List.length_cons]
      exact congrArg (· + 1) (ih (gen s).1)

theorem genList_add {W : ℕ} {S : Type} (gen : S → S × EMElem W) (k₁ k₂ : ℕ) (s : S) :
    let r₁ := genList gen k₁ s
    let r₂ := genList gen k₂ r₁.1
    genList gen (k₁ + k₂) s = (r₂.1, r₁.2 ++ r₂.2) := by
  induction k₁ generalizing s with
  | zero => simp [genList]
  | succ k₁ ih =>
      rw [Nat.succ_add]
      simp only [genList]
      rw [ih (gen s).1]
      simp

/-- Control state for generating a `DiskSlice` of `len` elements at `outBase` in
`numBlocks B len` I/Os using RAM frame `0`. -/
@[ext]
structure GenCtrl (W : ℕ) (S : Type) where
  /-- Whether frame `0` holds a generated block ready to write to disk. -/
  ready : Bool
  /-- Disk base block address of the output slice. -/
  outBase : Fin W
  /-- Number of output blocks already written. -/
  outIdx : Fin W
  /-- Number of elements remaining to generate. -/
  rem : Fin W
  /-- Running generator state. -/
  acc : S

instance instBoundedCtrlGen (W : ℕ) (S : Type) [BoundedCtrl W S] :
    BoundedCtrl W (GenCtrl W S) where
  numStates := 2 * BoundedCtrl.numStates W S
  numRegs := 3 + BoundedCtrl.numRegs W S
  enc :=
    let e := BoundedCtrl.enc (W := W) (Ctrl := Bool × (Fin W × Fin W × Fin W) × S)
    have hns : BoundedCtrl.numStates W (Bool × (Fin W × Fin W × Fin W) × S) =
        2 * BoundedCtrl.numStates W S := by
      change 2 * (1 * (1 * 1) * BoundedCtrl.numStates W S) = 2 * BoundedCtrl.numStates W S; ring
    have hnr : BoundedCtrl.numRegs W (Bool × (Fin W × Fin W × Fin W) × S) =
        3 + BoundedCtrl.numRegs W S := by
      change 0 + (1 + (1 + 1) + BoundedCtrl.numRegs W S) = 3 + BoundedCtrl.numRegs W S; omega
    ⟨fun c =>
      let p := e (c.ready, (c.outBase, c.outIdx, c.rem), c.acc)
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.ready, (c₁.outBase, c₁.outIdx, c₁.rem), c₁.acc)).1 =
          (e (c₂.ready, (c₂.outBase, c₂.outIdx, c₂.rem), c₂.acc)).1 :=
        Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.ready, (c₁.outBase, c₁.outIdx, c₁.rem), c₁.acc)).2 =
          (e (c₂.ready, (c₂.outBase, c₂.outIdx, c₂.rem), c₂.acc)).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, ⟨h2, h3, h4⟩, h5⟩
      cases c₁; cases c₂; simp_all⟩

/-- External-memory stream generator: writes `len` elements generated by `gen : S → S × EMElem W`
into `outBase` in `numBlocks B len` I/Os (requiring only `0 < M / B`). -/
def emGenerate {W M B : ℕ} [NeZero W] (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (gen : S → S × EMElem W) :
    EMProg W M B (Fin W × Fin W × S) S where
  Ctrl := GenCtrl W S
  init inp := ⟨false, inp.1, ⟨0, NeZero.pos W⟩, inp.2.1, inp.2.2⟩
  step c frames :=
    if !c.ready then
      if c.rem.val = 0 then
        .halt c.acc
      else
        let chunk := min B c.rem.val
        let r := genList gen chunk c.acc
        .internal
          ⟨true, c.outBase, c.outIdx, finOfNat W (c.rem.val - chunk), r.1⟩
          (updateAt frames ⟨0, hF⟩ r.2)
    else
      .write (c.outBase.val + c.outIdx.val) ⟨0, hF⟩
        ⟨false, c.outBase, finOfNat W (c.outIdx.val + 1), c.rem, c.acc⟩

private theorem emGenerate_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (gen : S → S × EMElem W)
    {outBase : Fin W} (rem idx : ℕ) (hW : idx + numBlocks B rem < W) (hremW : rem < W)
    (acc : S) (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B) :
    let res := genList gen rem acc
    ∃ cfg',
      EMExecFrom (emGenerate (W := W) (M := M) (B := B) hF gen)
        (⟨false, outBase, ⟨idx, by omega⟩, ⟨rem, hremW⟩, acc⟩, cfg)
        (res.1, cfg') (numBlocks B rem) ∧
      DiskSlice cfg'.disk B (outBase.val + idx) res.2 ∧
      (∀ a, a < outBase.val + idx ∨ outBase.val + idx + numBlocks B rem ≤ a →
        cfg'.disk a = cfg.disk a) := by
  induction rem using Nat.strongRecOn generalizing idx acc cfg with
  | ind rem ih =>
      dsimp only
      cases rem with
      | zero =>
          refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
          · rw [numBlocks_zero]; exact EMExecFrom.halt (by simp [emGenerate, genList])
          · exact diskSlice_nil cfg.disk B (outBase.val + idx)
      | succ r =>
          set chunk := min B (r + 1)
          have hchunk_pos : 0 < chunk := lt_min hB (Nat.succ_pos r)
          have hchunk_leB : chunk ≤ B := min_le_left _ _
          have hchunk_le : chunk ≤ r + 1 := min_le_right _ _
          set r₁ := genList gen chunk acc
          set r₂ := genList gen (r + 1 - chunk) r₁.1
          have hgen_eq : genList gen (r + 1) acc = (r₂.1, r₁.2 ++ r₂.2) := by
            have hadd : chunk + (r + 1 - chunk) = r + 1 := by omega
            have h := genList_add gen chunk (r + 1 - chunk) acc
            rwa [hadd] at h
          have hnb_succ : numBlocks B (r + 1) = 1 + numBlocks B (r + 1 - chunk) := by
            by_cases hle : B ≤ r + 1
            · have hck : chunk = B := min_eq_left hle
              rw [hck]
              conv_lhs => rw [show r + 1 = B + (r + 1 - B) by omega]
              exact numBlocks_add_B hB
            · have hck : chunk = r + 1 := min_eq_right (by omega)
              rw [hck, Nat.sub_self, numBlocks_zero, numBlocks_of_pos_le (by omega) (by omega)]
          let frames₁ := updateAt cfg.frames ⟨0, hF⟩ r₁.2
          let disk₁ := updateAt cfg.disk (outBase.val + idx) r₁.2
          have hwf₁ : (EMConfig.mk frames₁ disk₁).WellFormed B := by
            refine ⟨fun slot => ?_, fun a => ?_⟩
            · by_cases hs : slot = ⟨0, hF⟩
              · subst hs; simp only [frames₁, updateAt_self, r₁, genList_length]; exact hchunk_leB
              · simp [frames₁, hs, hwf.1 slot]
            · by_cases ha : a = outBase.val + idx
              · subst ha; simp only [disk₁, updateAt_self, r₁, genList_length]; exact hchunk_leB
              · simp [disk₁, ha, hwf.2 a]
          obtain ⟨cfg', hrest, hds', hout'⟩ :=
            ih (r + 1 - chunk) (by omega) (idx + 1) (by omega) (by omega)
              r₁.1 ⟨frames₁, disk₁⟩ hwf₁
          refine ⟨cfg', ?_, ?_, ?_⟩
          · have hint : (emGenerate (W := W) (M := M) (B := B) hF gen).step
                ⟨false, outBase, ⟨idx, by omega⟩, ⟨r + 1, hremW⟩, acc⟩ cfg.frames =
                .internal
                  ⟨true, outBase, ⟨idx, by omega⟩, ⟨r + 1 - chunk, by omega⟩, r₁.1⟩
                  frames₁ := by
              simp only [emGenerate, Bool.not_false, ↓reduceIte, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              have hrem_eq : finOfNat W (r + 1 - chunk) = ⟨r + 1 - chunk, by omega⟩ :=
                finOfNat_eq_mk (by omega)
              rw [hrem_eq]
            have hwr : (emGenerate (W := W) (M := M) (B := B) hF gen).step
                ⟨true, outBase, ⟨idx, by omega⟩, ⟨r + 1 - chunk, by omega⟩, r₁.1⟩ frames₁ =
                .write (outBase.val + idx) ⟨0, hF⟩
                  ⟨false, outBase, ⟨idx + 1, by omega⟩, ⟨r + 1 - chunk, by omega⟩, r₁.1⟩ := by
              simp only [emGenerate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hidx_eq : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ :=
                finOfNat_eq_mk (by omega)
              rw [hidx_eq]
            have hf0 : frames₁ ⟨0, hF⟩ = r₁.2 := by simp [frames₁]
            have hstep := EMExecFrom.of_internal hint hwf₁.1
              (EMExecFrom.of_write hwr (by simpa [disk₁, hf0] using hrest))
            rw [hgen_eq, hnb_succ]
            exact hstep
          · rw [hgen_eq]
            intro j hj
            have hlen_tot : (r₁.2 ++ r₂.2).length = r + 1 := by
              rw [List.length_append, genList_length, genList_length]; omega
            rw [hlen_tot] at hj
            cases j with
            | zero =>
                simp only [Nat.add_zero, Nat.zero_mul, List.drop_zero]
                rw [hout' (outBase.val + idx) (Or.inl (by omega))]
                simp only [disk₁, updateAt_self]
                by_cases hle : B ≤ r + 1
                · have hck : chunk = B := min_eq_left hle
                  have hl1 : r₁.2.length = B := by rw [genList_length, hck]
                  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                · have hck : chunk = r + 1 := min_eq_right (by omega)
                  have hr2_nil : r₂.2 = [] := by
                    have : r₂.2.length = 0 := by rw [genList_length]; omega
                    exact List.eq_nil_of_length_eq_zero this
                  rw [hr2_nil, List.append_nil,
                    List.take_of_length_le (by rw [genList_length]; omega)]
            | succ j' =>
                have hle : B ≤ r + 1 := by
                  by_contra hlt
                  have hnb1 : numBlocks B (r + 1) = 1 := by
                    rw [hnb_succ]
                    simp only [chunk, min_eq_right (by omega : r + 1 ≤ B), Nat.sub_self,
                      numBlocks_zero]
                  omega
                have hck : chunk = B := min_eq_left hle
                have hl1 : r₁.2.length = B := by rw [genList_length, hck]
                have hj' : j' < numBlocks B r₂.2.length := by
                  rw [genList_length]; omega
                have haddr : outBase.val + idx + (j' + 1) = outBase.val + (idx + 1) + j' := by omega
                rw [haddr, hds' j' hj']
                rw [show (j' + 1) * B = B + j' * B by ring, ← List.drop_drop,
                  List.drop_append, hl1, Nat.sub_self, List.drop_zero,
                  List.drop_eq_nil_of_le hl1.le, List.nil_append]
          · intro a ha
            have ha' : a < outBase.val + (idx + 1) ∨
                outBase.val + (idx + 1) + numBlocks B (r + 1 - chunk) ≤ a := by omega
            rw [hout' a ha']
            have hne : a ≠ outBase.val + idx := by omega
            simp [disk₁, hne]

/-- Exact operational specification of `emGenerate`. -/
theorem emGenerate_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {S : Type} [BoundedCtrl W S] (gen : S → S × EMElem W)
    {outBase : Fin W} {len : ℕ} (hlenW : len < W)
    (initAcc : S) (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B) :
    let res := genList gen len initAcc
    ∃ cfg',
      (emGenerate (W := W) (M := M) (B := B) hF gen).Run
        (outBase, ⟨len, hlenW⟩, initAcc) cfg res.1 cfg' (numBlocks B len) ∧
      DiskSlice cfg'.disk B outBase.val res.2 ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B len ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnbW : 0 + numBlocks B len < W := by
    have := numBlocks_le_self (B := B) (N := len) hB; omega
  obtain ⟨cfg', hexec, hds, hout⟩ :=
    emGenerate_loop_run (outBase := outBase) hB hF gen len 0 hnbW hlenW initAcc cfg hwf
  exact ⟨cfg', EMProg.run_of_execFrom (by simpa [emGenerate] using hexec), hds, hout⟩

/-! ### Synchronized two-stream merge/join/concat (`emTwoStream`) -/

/-- Pure operational reference semantics for a synchronized two-stream merge/join driven by
`step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W)`.
At each step, if either stream is nonempty, `step` consumes from the left (`cL`), the right
(`cR`), or both; whenever one stream is empty, the nonempty stream advances, and when both are
nonempty and both flags are false, the left stream advances. -/
@[expose]
def runTwoStream {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W)) :
    S → List (EMElem W) → List (EMElem W) → S × List (EMElem W)
  | s, [], [] => (s, [])
  | s, [], y :: yt =>
      let (s', _, _, out?) := step s none (some y)
      let (sf, rest) := runTwoStream step s' [] yt
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest)
  | s, x :: xt, [] =>
      let (s', _, _, out?) := step s (some x) none
      let (sf, rest) := runTwoStream step s' xt []
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest)
  | s, x :: xt, y :: yt =>
      let (s', cL, cR, out?) := step s (some x) (some y)
      let xs' := if cL || !cR then xt else x :: xt
      let ys' := if cR then yt else y :: yt
      let (sf, rest) := runTwoStream step s' xs' ys'
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest)
termination_by _ xs ys => xs.length + ys.length
decreasing_by
  · simp
  · simp
  · cases cL <;> cases cR <;> simp; omega

theorem runTwoStream_nil_nil {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (s : S) : runTwoStream step s [] [] = (s, []) := by
  rw [runTwoStream]

theorem runTwoStream_nil_cons {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (s : S) (y : EMElem W) (yt : List (EMElem W)) :
    runTwoStream step s [] (y :: yt) =
      let (s', _, _, out?) := step s none (some y)
      let (sf, rest) := runTwoStream step s' [] yt
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest) := by
  rw [runTwoStream]

theorem runTwoStream_cons_nil {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (s : S) (x : EMElem W) (xt : List (EMElem W)) :
    runTwoStream step s (x :: xt) [] =
      let (s', _, _, out?) := step s (some x) none
      let (sf, rest) := runTwoStream step s' xt []
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest) := by
  rw [runTwoStream]

theorem runTwoStream_cons_cons {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (s : S) (x : EMElem W) (xt : List (EMElem W)) (y : EMElem W) (yt : List (EMElem W)) :
    runTwoStream step s (x :: xt) (y :: yt) =
      let (s', cL, cR, out?) := step s (some x) (some y)
      let xs' := if cL || !cR then xt else x :: xt
      let ys' := if cR then yt else y :: yt
      let (sf, rest) := runTwoStream step s' xs' ys'
      match out? with
      | none => (sf, rest)
      | some z => (sf, z :: rest) := by
  rw [runTwoStream]

theorem runTwoStream_length_le {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (s : S) (xs ys : List (EMElem W)) :
    (runTwoStream step s xs ys).2.length ≤ xs.length + ys.length := by
  induction hn : xs.length + ys.length using Nat.strongRecOn generalizing s xs ys with
  | ind n ih =>
      subst hn
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream]
              dsimp only
              have hih := ih yt.length (by simp) (step s none (some y)).1 [] yt (by simp)
              cases (step s none (some y)).2.2.2 <;> simp <;> omega
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream]
              dsimp only
              have hih := ih xt.length (by simp) (step s (some x) none).1 xt [] (by simp)
              cases (step s (some x) none).2.2.2 <;> simp <;> omega
          | cons y yt =>
              rw [runTwoStream]
              dsimp only
              set r := step s (some x) (some y)
              let xs' := if r.2.1 || !r.2.2.1 then xt else x :: xt
              let ys' := if r.2.2.1 then yt else y :: yt
              have hlt : xs'.length + ys'.length < (x :: xt).length + (y :: yt).length := by
                dsimp only [xs', ys']
                cases r.2.1 <;> cases r.2.2.1 <;> simp; omega
              have hih := ih (xs'.length + ys'.length) hlt r.1 xs' ys' rfl
              change (match r.2.2.2 with
                | none => runTwoStream step r.1 xs' ys'
                | some z => ((runTwoStream step r.1 xs' ys').1,
                    z :: (runTwoStream step r.1 xs' ys').2)).2.length ≤
                  (x :: xt).length + (y :: yt).length
              cases r.2.2.2 <;> (simp only [List.length_cons] at hlt hih ⊢; omega)

/-- Control state for `emTwoStream` using 4 RAM frames (`4 ≤ M / B`):
frame `0` = remaining left block, frame `1` = remaining right block,
frame `2` = pending output buffer (`< B`), frame `3` = full output block (`≤ B`). -/
@[ext]
structure TwoStreamCtrl (W : ℕ) (S : Type) where
  /-- `0` = ensure left/right frames loaded or finish, `1` = step one element internally,
      `2` = write full block in frame `3`, `3` = halt after final partial flush. -/
  phase : Fin 4
  /-- Disk base block address of the left input slice. -/
  baseL : Fin W
  /-- Number of left input blocks remaining to load. -/
  remL : Fin W
  /-- Offset of the next left block relative to `baseL`. -/
  idxL : Fin W
  /-- Disk base block address of the right input slice. -/
  baseR : Fin W
  /-- Number of right input blocks remaining to load. -/
  remR : Fin W
  /-- Offset of the next right block relative to `baseR`. -/
  idxR : Fin W
  /-- Disk base block address of the output slice. -/
  outBase : Fin W
  /-- Number of output blocks already written. -/
  outIdx : Fin W
  /-- Total number of output elements emitted so far. -/
  outCount : Fin W
  /-- Running two-stream merge/join accumulator. -/
  acc : S

instance instBoundedCtrlTwoStream (W : ℕ) (S : Type) [BoundedCtrl W S] :
    BoundedCtrl W (TwoStreamCtrl W S) where
  numStates := 4 * BoundedCtrl.numStates W S
  numRegs := 9 + BoundedCtrl.numRegs W S
  enc :=
    let T := Fin 4 ×
      (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × S
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 4 * BoundedCtrl.numStates W S := by
      change 4 * (1 * (1 * (1 * (1 * (1 * (1 * (1 * (1 * 1))))))) *
        BoundedCtrl.numStates W S) = 4 * BoundedCtrl.numStates W S
      ring
    have hnr : BoundedCtrl.numRegs W T = 9 + BoundedCtrl.numRegs W S := by
      change 0 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) +
        BoundedCtrl.numRegs W S) = 9 + BoundedCtrl.numRegs W S
      omega
    ⟨fun c =>
      let p := e (c.phase,
        (c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR, c.outBase, c.outIdx, c.outCount), c.acc)
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.baseL, c₁.remL, c₁.idxL, c₁.baseR, c₁.remR, c₁.idxR,
          c₁.outBase, c₁.outIdx, c₁.outCount), c₁.acc)).1 =
          (e (c₂.phase, (c₂.baseL, c₂.remL, c₂.idxL, c₂.baseR, c₂.remR, c₂.idxR,
          c₂.outBase, c₂.outIdx, c₂.outCount), c₂.acc)).1 :=
        Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.baseL, c₁.remL, c₁.idxL, c₁.baseR, c₁.remR, c₁.idxR,
          c₁.outBase, c₁.outIdx, c₁.outCount), c₁.acc)).2 =
          (e (c₂.phase, (c₂.baseL, c₂.remL, c₂.idxL, c₂.baseR, c₂.remR, c₂.idxR,
          c₂.outBase, c₂.outIdx, c₂.outCount), c₂.acc)).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11⟩
      cases c₁; cases c₂; simp_all⟩

/-- Core synchronized two-stream merge/join/concatenation program (requires `4 ≤ M / B`). -/
@[expose]
def emTwoStreamCore {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W)) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × S) (S × Fin W) where
  Ctrl := TwoStreamCtrl W S
  init inp :=
    ⟨0, inp.1, inp.2.1, ⟨0, NeZero.pos W⟩, inp.2.2.1, inp.2.2.2.1, ⟨0, NeZero.pos W⟩,
      inp.2.2.2.2.1, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, inp.2.2.2.2.2⟩
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let f1 : Fin (M / B) := ⟨1, by omega⟩
    let f2 : Fin (M / B) := ⟨2, by omega⟩
    let f3 : Fin (M / B) := ⟨3, by omega⟩
    match c.phase.val with
    | 0 =>
        if (frames f0).isEmpty && c.remL.val > 0 then
          .read (c.baseL.val + c.idxL.val) f0
            ⟨0, c.baseL, finOfNat W (c.remL.val - 1), finOfNat W (c.idxL.val + 1),
              c.baseR, c.remR, c.idxR, c.outBase, c.outIdx, c.outCount, c.acc⟩
        else if (frames f1).isEmpty && c.remR.val > 0 then
          .read (c.baseR.val + c.idxR.val) f1
            ⟨0, c.baseL, c.remL, c.idxL,
              c.baseR, finOfNat W (c.remR.val - 1), finOfNat W (c.idxR.val + 1),
              c.outBase, c.outIdx, c.outCount, c.acc⟩
        else if (frames f0).isEmpty && (frames f1).isEmpty then
          if (frames f2).isEmpty then
            .halt (c.acc, c.outCount)
          else
            .write (c.outBase.val + c.outIdx.val) f2
              ⟨3, c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR,
                c.outBase, c.outIdx, c.outCount, c.acc⟩
        else
          let (s', cL, cR, out?) := step c.acc (frames f0).head? (frames f1).head?
          let xs' := if !(frames f0).isEmpty && (cL || !cR || (frames f1).isEmpty) then
            (frames f0).tail else frames f0
          let ys' := if !(frames f1).isEmpty && (cR || (frames f0).isEmpty) then
            (frames f1).tail else frames f1
          let frames₁ := updateAt (updateAt frames f0 xs') f1 ys'
          match out? with
          | none =>
              .internal
                ⟨0, c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR,
                  c.outBase, c.outIdx, c.outCount, s'⟩
                frames₁
          | some z =>
              let buf := frames f2 ++ [z]
              let newCount := finOfNat W (c.outCount.val + 1)
              if B ≤ buf.length then
                .internal
                  ⟨2, c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR,
                    c.outBase, c.outIdx, newCount, s'⟩
                  (updateAt (updateAt frames₁ f3 buf) f2 [])
              else
                .internal
                  ⟨0, c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR,
                    c.outBase, c.outIdx, newCount, s'⟩
                  (updateAt frames₁ f2 buf)
    | 2 =>
        .write (c.outBase.val + c.outIdx.val) f3
          ⟨0, c.baseL, c.remL, c.idxL, c.baseR, c.remR, c.idxR,
            c.outBase, finOfNat W (c.outIdx.val + 1), c.outCount, c.acc⟩
    | _ =>
        .halt (c.acc, c.outCount)

/-- Clean wrapper for `emTwoStreamCore` that clears frames `0, 1, 2` before running. -/
@[expose]
def emTwoStream {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W)) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × S) (S × Fin W) :=
  let clear012 : EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × S)
      (Fin W × Fin W × Fin W × Fin W × Fin W × S) :=
    { Ctrl := Bool × (Fin W × Fin W × Fin W × Fin W × Fin W × S)
      init x := (false, x)
      step
        | (false, x), frames =>
            .internal (true, x)
              (updateAt (updateAt (updateAt frames ⟨0, by omega⟩ []) ⟨1, by omega⟩ [])
                ⟨2, by omega⟩ [])
        | (true, x), _ => .halt x }
  clear012.comp (emTwoStreamCore hF step)

theorem emTwoStreamCore_step_phase0_halt {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL idxL baseR idxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W))
    (h0 : frames ⟨0, by omega⟩ = []) (h1 : frames ⟨1, by omega⟩ = [])
    (h2 : frames ⟨2, by omega⟩ = []) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, ⟨0, NeZero.pos W⟩, idxL, baseR, ⟨0, NeZero.pos W⟩, idxR,
        outBase, outIdx, outCount, acc⟩ frames =
    .halt (acc, outCount) := by
  dsimp only [emTwoStreamCore]; simp [h0, h1, h2]

theorem emTwoStreamCore_step_phase0_flush {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL idxL baseR idxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W))
    (h0 : frames ⟨0, by omega⟩ = []) (h1 : frames ⟨1, by omega⟩ = [])
    (h2 : (frames ⟨2, by omega⟩).isEmpty = false) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, ⟨0, NeZero.pos W⟩, idxL, baseR, ⟨0, NeZero.pos W⟩, idxR,
        outBase, outIdx, outCount, acc⟩ frames =
    .write (outBase.val + outIdx.val) ⟨2, by omega⟩
      ⟨3, baseL, ⟨0, NeZero.pos W⟩, idxL, baseR, ⟨0, NeZero.pos W⟩, idxR,
        outBase, outIdx, outCount, acc⟩ := by
  dsimp only [emTwoStreamCore]; simp [h0, h1, h2]

theorem emTwoStreamCore_step_phase3 {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL idxL baseR remR idxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W)) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨3, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    .halt (acc, outCount) := rfl

theorem emTwoStreamCore_step_phase2 {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL idxL baseR remR idxR outBase outIdx nextOutIdx outCount : Fin W) (acc : S)
    (hnext : outIdx.val + 1 = nextOutIdx.val)
    (frames : Fin (M / B) → List (EMElem W)) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨2, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    .write (outBase.val + outIdx.val) ⟨3, by omega⟩
      ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, nextOutIdx, outCount, acc⟩ := by
  dsimp only [emTwoStreamCore]
  simp only [show (2 : Fin 4).val = 2 from rfl]
  rw [show finOfNat W (outIdx.val + 1) = nextOutIdx from
    Fin.ext (by rw [finOfNat_val (by omega), hnext])]

theorem emTwoStreamCore_step_phase0_readL {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL nextRemL idxL nextIdxL baseR remR idxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W))
    (h0 : frames ⟨0, by omega⟩ = []) (hpos : 0 < remL.val)
    (hrem : remL.val - 1 = nextRemL.val) (hidx : idxL.val + 1 = nextIdxL.val) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    .read (baseL.val + idxL.val) ⟨0, by omega⟩
      ⟨0, baseL, nextRemL, nextIdxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ := by
  dsimp only [emTwoStreamCore]
  simp only [Fin.val_zero, show ((frames ⟨0, by omega⟩).isEmpty && decide (remL.val > 0)) = true by
    simp [h0, hpos], ↓reduceIte]
  rw [show finOfNat W (remL.val - 1) = nextRemL from
      Fin.ext (by rw [finOfNat_val (by omega), hrem]),
    show finOfNat W (idxL.val + 1) = nextIdxL from
      Fin.ext (by rw [finOfNat_val (by omega), hidx])]

theorem emTwoStreamCore_step_phase0_readR {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL idxL baseR remR nextRemR idxR nextIdxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W))
    (hloadL : ((frames ⟨0, by omega⟩).isEmpty && decide (remL.val > 0)) = false)
    (h1 : frames ⟨1, by omega⟩ = []) (hpos : 0 < remR.val)
    (hrem : remR.val - 1 = nextRemR.val) (hidx : idxR.val + 1 = nextIdxR.val) :
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    .read (baseR.val + idxR.val) ⟨1, by omega⟩
      ⟨0, baseL, remL, idxL, baseR, nextRemR, nextIdxR, outBase, outIdx, outCount, acc⟩ := by
  dsimp only [emTwoStreamCore]
  simp only [Fin.val_zero, hloadL, Bool.false_eq_true, ↓reduceIte,
    show ((frames ⟨1, by omega⟩).isEmpty && decide (remR.val > 0)) = true by simp [h1, hpos]]
  rw [show finOfNat W (remR.val - 1) = nextRemR from
      Fin.ext (by rw [finOfNat_val (by omega), hrem]),
    show finOfNat W (idxR.val + 1) = nextIdxR from
      Fin.ext (by rw [finOfNat_val (by omega), hidx])]

theorem emTwoStreamCore_step_phase0_none {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL idxL baseR remR idxR outBase outIdx outCount : Fin W) (acc : S)
    (frames : Fin (M / B) → List (EMElem W))
    (hloadL : ((frames ⟨0, by omega⟩).isEmpty && decide (remL.val > 0)) = false)
    (hloadR : ((frames ⟨1, by omega⟩).isEmpty && decide (remR.val > 0)) = false)
    (hdone : ((frames ⟨0, by omega⟩).isEmpty && (frames ⟨1, by omega⟩).isEmpty) = false)
    (hout : (step acc (frames ⟨0, by omega⟩).head? (frames ⟨1, by omega⟩).head?).2.2.2 = none) :
    let r := step acc (frames ⟨0, by omega⟩).head? (frames ⟨1, by omega⟩).head?
    let xs' := if !(frames ⟨0, by omega⟩).isEmpty &&
        (r.2.1 || !r.2.2.1 || (frames ⟨1, by omega⟩).isEmpty) then
      (frames ⟨0, by omega⟩).tail else frames ⟨0, by omega⟩
    let ys' := if !(frames ⟨1, by omega⟩).isEmpty &&
        (r.2.2.1 || (frames ⟨0, by omega⟩).isEmpty) then
      (frames ⟨1, by omega⟩).tail else frames ⟨1, by omega⟩
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    .internal ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, r.1⟩
      (updateAt (updateAt frames ⟨0, by omega⟩ xs') ⟨1, by omega⟩ ys') := by
  dsimp only [emTwoStreamCore]
  simp only [Fin.val_zero, hloadL, hloadR, hdone, Bool.false_eq_true, ↓reduceIte]
  rw [hout]

theorem emTwoStreamCore_step_phase0_some {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (baseL remL idxL baseR remR idxR outBase outIdx outCount nextCount : Fin W) (acc : S)
    (hcnt : outCount.val + 1 = nextCount.val)
    (frames : Fin (M / B) → List (EMElem W))
    (hloadL : ((frames ⟨0, by omega⟩).isEmpty && decide (remL.val > 0)) = false)
    (hloadR : ((frames ⟨1, by omega⟩).isEmpty && decide (remR.val > 0)) = false)
    (hdone : ((frames ⟨0, by omega⟩).isEmpty && (frames ⟨1, by omega⟩).isEmpty) = false)
    {z : EMElem W}
    (hout : (step acc (frames ⟨0, by omega⟩).head? (frames ⟨1, by omega⟩).head?).2.2.2 = some z) :
    let r := step acc (frames ⟨0, by omega⟩).head? (frames ⟨1, by omega⟩).head?
    let xs' := if !(frames ⟨0, by omega⟩).isEmpty &&
        (r.2.1 || !r.2.2.1 || (frames ⟨1, by omega⟩).isEmpty) then
      (frames ⟨0, by omega⟩).tail else frames ⟨0, by omega⟩
    let ys' := if !(frames ⟨1, by omega⟩).isEmpty &&
        (r.2.2.1 || (frames ⟨0, by omega⟩).isEmpty) then
      (frames ⟨1, by omega⟩).tail else frames ⟨1, by omega⟩
    let frames₁ := updateAt (updateAt frames ⟨0, by omega⟩ xs') ⟨1, by omega⟩ ys'
    let buf := frames ⟨2, by omega⟩ ++ [z]
    (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
      ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, outCount, acc⟩ frames =
    if B ≤ buf.length then
      .internal ⟨2, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, nextCount, r.1⟩
        (updateAt (updateAt frames₁ ⟨3, by omega⟩ buf) ⟨2, by omega⟩ [])
    else
      .internal ⟨0, baseL, remL, idxL, baseR, remR, idxR, outBase, outIdx, nextCount, r.1⟩
        (updateAt frames₁ ⟨2, by omega⟩ buf) := by
  dsimp only [emTwoStreamCore]
  simp only [Fin.val_zero, hloadL, hloadR, hdone, Bool.false_eq_true, ↓reduceIte]
  rw [hout, show finOfNat W (outCount.val + 1) = nextCount from
    Fin.ext (by rw [finOfNat_val (by omega), hcnt])]

theorem emTwoStream_run_of_core_exec {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    {baseL remL baseR remR outBase : Fin W} {initAcc : S}
    {cfg cfg' : EMConfig W (M / B)} {out : S × Fin W} {io : ℕ}
    (hwf : cfg.WellFormed B)
    (hcore : EMExecFrom (emTwoStreamCore (W := W) (M := M) (B := B) hF step)
      (⟨0, baseL, remL, ⟨0, NeZero.pos W⟩, baseR, remR, ⟨0, NeZero.pos W⟩,
        outBase, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, initAcc⟩,
        ⟨updateAt (updateAt (updateAt cfg.frames ⟨0, by omega⟩ []) ⟨1, by omega⟩ [])
          ⟨2, by omega⟩ [], cfg.disk⟩)
      (out, cfg') io) :
    (emTwoStream (W := W) (M := M) (B := B) hF step).Run
      (baseL, remL, baseR, remR, outBase, initAcc) cfg out cfg' io := by
  let frames0 := updateAt (updateAt (updateAt cfg.frames ⟨0, by omega⟩ []) ⟨1, by omega⟩ [])
    ⟨2, by omega⟩ []
  have hwf0 : ∀ s : Fin (M / B), (frames0 s).length ≤ B := fun s => by
    dsimp only [frames0]
    by_cases h2 : s = ⟨2, by omega⟩
    · subst h2; simp
    · by_cases h1 : s = ⟨1, by omega⟩
      · subst h1; simp [h2]
      · by_cases h0 : s = ⟨0, by omega⟩
        · subst h0; simp [h1, h2]
        · simp [h0, h1, h2, hwf.1 s]
  rw [← Nat.zero_add io]
  dsimp only [emTwoStream]
  exact EMProg.run_comp hwf (EMExecFrom.of_internal rfl hwf0 (EMExecFrom.halt rfl))
    (EMProg.run_of_execFrom hcore)

end Papers.arxiv_2210_13057
