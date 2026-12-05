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

public import Papers.arxiv_2210_13057.EMScan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contiguous External-Memory Range Extraction (`emExtractRange`)

This module proves the exact operational specification and `O(scan(len))` I/O bound for
`emExtractRange`, extracting a contiguous subrange `(xs.drop lo).take len` from a `DiskSlice`
in at most `3 * scanIO B len` I/Os (`O(1 + len / B)`), independent of the total array length
`xs.length`. This directly implements Preliminaries properties (i) and (ii) (`main.tex` L112–116)
for adjacency-array graph layouts.
-/

public section

namespace Papers.arxiv_2210_13057

/-- Control state for extracting `(xs.drop lo).take len` from `inBase` into `outBase` using
3 RAM frames (`3 ≤ M / B`), reading ONLY blocks `lo / B .. (lo + len - 1) / B`! -/
@[ext]
structure ExtractCtrl (W : ℕ) where
  /-- Execution phase (`0` load next block, `1` process frame, `2` flush full block, `3` halt). -/
  phase : Fin 4
  /-- Disk base block address of the input array. -/
  inBase : Fin W
  /-- Current input block offset relative to `inBase`. -/
  curBlk : Fin W
  /-- Number of input blocks remaining to read. -/
  remBlks : Fin W
  /-- Number of leading elements to skip in the first read block (`lo % B`). -/
  skipFirst : Fin W
  /-- Number of elements remaining to copy into the output slice. -/
  remTake : Fin W
  /-- Disk base block address of the output slice. -/
  outBase : Fin W
  /-- Number of output blocks already written. -/
  outIdx : Fin W

instance instBoundedCtrlExtract (W : ℕ) : BoundedCtrl W (ExtractCtrl W) where
  numStates := 4
  numRegs := 7
  enc :=
    let T := Fin 4 × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 4 := by
      change 4 * (1 * (1 * (1 * (1 * (1 * (1 * 1)))))) = 4; rfl
    have hnr : BoundedCtrl.numRegs W T = 7 := by
      change 0 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) = 7; rfl
    ⟨fun c =>
      let p := e (c.phase, (c.inBase, c.curBlk, c.remBlks, c.skipFirst, c.remTake,
        c.outBase, c.outIdx))
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.inBase, c₁.curBlk, c₁.remBlks, c₁.skipFirst, c₁.remTake,
          c₁.outBase, c₁.outIdx))).1 =
          (e (c₂.phase, (c₂.inBase, c₂.curBlk, c₂.remBlks, c₂.skipFirst, c₂.remTake,
          c₂.outBase, c₂.outIdx))).1 := Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.inBase, c₁.curBlk, c₁.remBlks, c₁.skipFirst, c₁.remTake,
          c₁.outBase, c₁.outIdx))).2 =
          (e (c₂.phase, (c₂.inBase, c₂.curBlk, c₂.remBlks, c₂.skipFirst, c₂.remTake,
          c₂.outBase, c₂.outIdx))).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      cases c₁; cases c₂; simp_all⟩

/-- Core of `emExtractRange`: extracts `len` elements starting at offset `lo` of a `DiskSlice`
into `outBase`, reading ONLY the blocks overlapping `[lo, lo + len)`. -/
@[expose]
def emExtractRangeCore {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit where
  Ctrl := ExtractCtrl W
  init inp :=
    let inBase := inp.1; let lo := inp.2.1; let len := inp.2.2.1; let outBase := inp.2.2.2
    let startBlk := lo.val / B
    let numRead := if len.val = 0 then 0 else (lo.val + len.val - 1) / B - startBlk + 1
    ⟨0, inBase, finOfNat W startBlk, finOfNat W numRead,
      finOfNat W (lo.val % B), len, outBase, ⟨0, NeZero.pos W⟩⟩
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let f1 : Fin (M / B) := ⟨1, by omega⟩
    let f2 : Fin (M / B) := ⟨2, by omega⟩
    match c.phase.val with
    | 0 =>
        if c.remBlks.val = 0 then
          if (frames f1).isEmpty then .halt ()
          else .write (c.outBase.val + c.outIdx.val) f1
            ⟨3, c.inBase, c.curBlk, c.remBlks, c.skipFirst, c.remTake, c.outBase, c.outIdx⟩
        else
          .read (c.inBase.val + c.curBlk.val) f0
            ⟨1, c.inBase, c.curBlk, c.remBlks, c.skipFirst, c.remTake, c.outBase, c.outIdx⟩
    | 1 =>
        let piece := ((frames f0).drop c.skipFirst.val).take c.remTake.val
        let buf := frames f1 ++ piece
        let nextRemTake := finOfNat W (c.remTake.val - piece.length)
        if B ≤ buf.length then
          .internal
            ⟨2, c.inBase, finOfNat W (c.curBlk.val + 1), finOfNat W (c.remBlks.val - 1),
              ⟨0, NeZero.pos W⟩, nextRemTake, c.outBase, c.outIdx⟩
            (updateAt (updateAt frames f2 (buf.take B)) f1 (buf.drop B))
        else
          .internal
            ⟨0, c.inBase, finOfNat W (c.curBlk.val + 1), finOfNat W (c.remBlks.val - 1),
              ⟨0, NeZero.pos W⟩, nextRemTake, c.outBase, c.outIdx⟩
            (updateAt frames f1 buf)
    | 2 =>
        .write (c.outBase.val + c.outIdx.val) f2
          ⟨0, c.inBase, c.curBlk, c.remBlks, c.skipFirst, c.remTake, c.outBase,
            finOfNat W (c.outIdx.val + 1)⟩
    | _ => .halt ()

/-- Clean wrapper for `emExtractRangeCore` clearing frame `1` first. -/
@[expose]
def emExtractRange {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
  let clearF1 : EMProg W M B (Fin W × Fin W × Fin W × Fin W) (Fin W × Fin W × Fin W × Fin W) :=
    { Ctrl := Bool × (Fin W × Fin W × Fin W × Fin W)
      init x := (false, x)
      step
        | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
        | (true, x), _ => .halt x }
  clearF1.comp (emExtractRangeCore hF)

private theorem emExtractRange_base_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase outBase : Fin W} {curBlk skip : ℕ}
    (hcurW : curBlk < W) (hskipW : skip < W)
    (emitted : List (EMElem W)) (hemW : emitted.length < W)
    (cfg : EMConfig W (M / B))
    (hbuf_eq : cfg.frames ⟨1, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    ∃ cfg',
      EMExecFrom (emExtractRangeCore (W := W) (M := M) (B := B) hF)
        (⟨0, inBase, ⟨curBlk, hcurW⟩, ⟨0, NeZero.pos W⟩, ⟨skip, hskipW⟩,
          ⟨0, NeZero.pos W⟩, outBase,
          ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩, cfg)
        ((), cfg')
        (numBlocks B emitted.length - emitted.length / B) ∧
      DiskSlice cfg'.disk B outBase.val emitted ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B emitted.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  by_cases hmod0 : emitted.length % B = 0
  · have hdiv_eq := numBlocks_of_mod_zero hB hmod0
    have hbuf_nil : cfg.frames ⟨1, by omega⟩ = [] := by
      rw [hbuf_eq]; apply List.drop_eq_nil_of_le
      have hdm := Nat.div_add_mod emitted.length B
      rw [Nat.mul_comm, hmod0, Nat.add_zero] at hdm; omega
    refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
    · rw [hdiv_eq, Nat.sub_self]
      exact EMExecFrom.halt (by
        dsimp only [emExtractRangeCore]; simp [hbuf_nil])
    · intro j hj; rw [hdiv_eq] at hj; exact hfull j hj
  · have hpos : 0 < emitted.length % B := Nat.pos_of_ne_zero hmod0
    have hdiv_eq := numBlocks_of_mod_pos hB hpos
    have hbuf_ne : (cfg.frames ⟨1, by omega⟩).isEmpty = false := by
      rw [hbuf_eq, List.isEmpty_eq_false_iff_exists_mem]
      have hlt : emitted.length / B * B < emitted.length := by
        have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm; omega
      exact List.exists_mem_of_length_pos (by simp only [List.length_drop]; omega)
    let disk' := updateAt cfg.disk (outBase.val + emitted.length / B) (cfg.frames ⟨1, by omega⟩)
    refine ⟨⟨cfg.frames, disk'⟩, ?_, ?_, ?_⟩
    · rw [hdiv_eq, Nat.add_sub_cancel_left]
      have hwr : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
          ⟨0, inBase, ⟨curBlk, hcurW⟩, ⟨0, NeZero.pos W⟩, ⟨skip, hskipW⟩, ⟨0, NeZero.pos W⟩,
            outBase, ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
          cfg.frames =
          .write (outBase.val + emitted.length / B) ⟨1, by omega⟩
            ⟨3, inBase, ⟨curBlk, hcurW⟩, ⟨0, NeZero.pos W⟩, ⟨skip, hskipW⟩, ⟨0, NeZero.pos W⟩,
              outBase, ⟨emitted.length / B, by
                have := Nat.div_le_self emitted.length B; omega⟩⟩ := by
        dsimp only [emExtractRangeCore]; simp [hbuf_ne]
      have hhalt : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
          ⟨3, inBase, ⟨curBlk, hcurW⟩, ⟨0, NeZero.pos W⟩, ⟨skip, hskipW⟩, ⟨0, NeZero.pos W⟩,
            outBase, ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
          cfg.frames = .halt () := by
        dsimp only [emExtractRangeCore]; rfl
      simpa using EMExecFrom.of_write hwr (EMExecFrom.halt hhalt)
    · intro j hj
      rw [hdiv_eq] at hj
      by_cases hjeq : j = emitted.length / B
      · subst hjeq; simp only [disk', updateAt_self, hbuf_eq]
        have hle : (emitted.drop (emitted.length / B * B)).length ≤ B := by
          simp only [List.length_drop]
          have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
          have := Nat.mod_lt emitted.length hB
          omega
        exact (List.take_of_length_le hle).symm
      · simp [disk', hjeq, hfull j (by omega)]
    · intro a ha
      rw [hdiv_eq] at ha
      have hne : a ≠ outBase.val + emitted.length / B := by
        rcases ha with ha | ha
        · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
        · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) ha)
      simp [disk', hne]

private theorem extract_piece_split {α : Type*} {B curBlk skip remTake : ℕ}
    {xs : List α} (hskip : skip < B) :
    let p1 := (((xs.drop (curBlk * B)).take B).drop skip).take remTake
    p1 = (xs.drop (curBlk * B + skip)).take (min (B - skip) remTake) ∧
      (xs.drop (curBlk * B + skip)).take remTake =
        p1 ++ (xs.drop ((curBlk + 1) * B + 0)).take (remTake - min (B - skip) remTake) := by
  have hp1 : (((xs.drop (curBlk * B)).take B).drop skip).take remTake =
      (xs.drop (curBlk * B + skip)).take (min (B - skip) remTake) := by
    simp only [List.drop_take, List.take_take, List.drop_drop, Nat.add_comm]
    rw [Nat.min_comm]
  refine ⟨hp1, ?_⟩
  rw [hp1]
  by_cases hle : B - skip ≤ remTake
  · have hmin : min (B - skip) remTake = B - skip := min_eq_left hle
    rw [hmin, Nat.add_zero]
    have hys := List.take_append_drop (B - skip) ((xs.drop (curBlk * B + skip)).take remTake)
    rw [List.take_take, Nat.min_eq_left hle, List.drop_take, List.drop_drop] at hys
    have haddr : (curBlk + 1) * B = curBlk * B + skip + (B - skip) := by
      have : (curBlk + 1) * B = curBlk * B + B := by ring
      omega
    rw [← haddr] at hys
    exact hys.symm
  · have hmin : min (B - skip) remTake = remTake := min_eq_right (by omega)
    rw [hmin, Nat.sub_self, List.take_zero, List.append_nil]

private theorem emExtractRangeCore_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {curBlk remBlks skip remTake : ℕ}
    (hskip_lt : skip < B) (hskipW : skip < W)
    (hcur_le : curBlk ≤ numBlocks B xs.length)
    (hbound : 0 < remTake → curBlk * B + skip + remTake ≤ xs.length)
    (hrem_eq : remBlks = if remTake = 0 then 0
      else (curBlk * B + skip + remTake - 1) / B - curBlk + 1)
    (emitted : List (EMElem W))
    (hemLen : emitted.length + remTake ≤ xs.length)
    (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs)
    (hbuf_eq : cfg.frames ⟨1, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    let piece := (xs.drop (curBlk * B + skip)).take remTake
    let totalOut := emitted ++ piece
    ∃ cfg',
      EMExecFrom (emExtractRangeCore (W := W) (M := M) (B := B) hF)
        (⟨0, inBase, ⟨curBlk, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨remBlks, by
            have hnb := numBlocks_le_self (B := B) (N := xs.length) hB
            by_cases hrt0 : remTake = 0
            · simp only [hrt0, ↓reduceIte] at hrem_eq; omega
            · have hb := hbound (Nat.pos_of_ne_zero hrt0)
              have hdiv : (curBlk * B + skip + remTake - 1) / B < numBlocks B xs.length :=
                div_lt_numBlocks hB (by omega)
              have hsub := Nat.sub_le ((curBlk * B + skip + remTake - 1) / B) curBlk
              simp only [hrt0, ↓reduceIte] at hrem_eq; omega⟩,
          ⟨skip, hskipW⟩, ⟨remTake, by omega⟩, outBase,
          ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩, cfg)
        ((), cfg')
        (remBlks + (numBlocks B totalOut.length - emitted.length / B)) ∧
      DiskSlice cfg'.disk B outBase.val totalOut ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B totalOut.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  induction remBlks generalizing curBlk skip remTake emitted cfg with
  | zero =>
      dsimp only
      have hrt0 : remTake = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hrem_eq; omega
      subst hrt0
      simp only [List.take_zero, List.append_nil, Nat.zero_add]
      exact emExtractRange_base_run hB hF (by omega) hskipW emitted (by omega) cfg hbuf_eq hfull
  | succ r ih =>
      dsimp only
      have hrt_pos : 0 < remTake := by
        by_contra h0
        have h0' : remTake = 0 := by omega
        simp only [h0', ↓reduceIte] at hrem_eq; omega
      have hbd := hbound hrt_pos
      have hcur_lt : curBlk < numBlocks B xs.length := by
        have h1 : curBlk * B < xs.length := by omega
        have h2 := le_numBlocks_mul (B := B) (N := xs.length) hB
        nlinarith
      have hblk := hslice curBlk hcur_lt
      let f0 : Fin (M / B) := ⟨0, by omega⟩
      let f1 : Fin (M / B) := ⟨1, by omega⟩
      let f2 : Fin (M / B) := ⟨2, by omega⟩
      have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
      have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
      let frames₁ := updateAt cfg.frames f0 (cfg.disk (inBase.val + curBlk))
      have hf0_eq : frames₁ f0 = (xs.drop (curBlk * B)).take B := by simp [frames₁, hblk]
      have hf1_eq : frames₁ f1 = cfg.frames f1 := by simp [frames₁, hf01.symm]
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun slot => ?_, hwf.2⟩
        by_cases hs : slot = f0
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 slot]
      let p1 := ((frames₁ f0).drop skip).take remTake
      have hps := extract_piece_split (xs := xs) (curBlk := curBlk) (remTake := remTake) hskip_lt
      have hp1_eq : p1 = (xs.drop (curBlk * B + skip)).take (min (B - skip) remTake) := by
        simpa only [p1, hf0_eq] using hps.1
      have hp1_len : p1.length = min (B - skip) remTake := by
        rw [hp1_eq, List.length_take, List.length_drop]; omega
      have hp1_leB : p1.length ≤ B := by omega
      let remTake₁ := remTake - p1.length
      have hsplit_piece : (xs.drop (curBlk * B + skip)).take remTake =
          p1 ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁ := by
        have h2 := hps.2
        rw [← hf0_eq, ← hp1_len] at h2
        exact h2
      have hbound₁ : 0 < remTake₁ → (curBlk + 1) * B + 0 + remTake₁ ≤ xs.length := by
        intro hpos1
        have hle : B - skip ≤ remTake := by
          by_contra hlt
          have hmin : min (B - skip) remTake = remTake := min_eq_right (by omega)
          simp only [remTake₁, hp1_len, hmin] at hpos1; omega
        have hp1_val : p1.length = B - skip := by rw [hp1_len, min_eq_left hle]
        have hmul : (curBlk + 1) * B = curBlk * B + B := by ring
        omega
      have hrem_eq₁ : r = if remTake₁ = 0 then 0
          else ((curBlk + 1) * B + 0 + remTake₁ - 1) / B - (curBlk + 1) + 1 := by
        simp only [show remTake ≠ 0 by omega, ↓reduceIte] at hrem_eq
        by_cases hrt1 : remTake₁ = 0
        · simp only [hrt1, ↓reduceIte]
          have hle_rem : remTake ≤ B - skip := by
            by_contra hgt
            have hmin : min (B - skip) remTake = B - skip := min_eq_left (by omega)
            simp only [remTake₁, hp1_len, hmin] at hrt1; omega
          have hdiv_eq : (curBlk * B + skip + remTake - 1) / B = curBlk := by
            have h1 : curBlk * B + skip + remTake - 1 = curBlk * B + (skip + remTake - 1) := by
              omega
            rw [h1, Nat.mul_comm curBlk B, Nat.mul_add_div hB,
              Nat.div_eq_of_lt (by omega : skip + remTake - 1 < B), Nat.add_zero]
          rw [hdiv_eq] at hrem_eq; omega
        · simp only [hrt1, ↓reduceIte]
          have hgt : B - skip < remTake := by
            by_contra hle
            have hmin : min (B - skip) remTake = remTake := min_eq_right (by omega)
            simp only [remTake₁, hp1_len, hmin] at hrt1; omega
          have hp1_val : p1.length = B - skip := by rw [hp1_len, min_eq_left (by omega)]
          have hmul : (curBlk + 1) * B = curBlk * B + B := by ring
          have hsame : (curBlk + 1) * B + 0 + remTake₁ - 1 = curBlk * B + skip + remTake - 1 := by
            omega
          have hge_div : curBlk + 1 ≤ (curBlk * B + skip + remTake - 1) / B := by
            have h1 : (curBlk + 1) * B ≤ curBlk * B + skip + remTake - 1 := by omega
            have h2 := Nat.div_le_div_right (c := B) h1
            rwa [Nat.mul_div_cancel _ hB] at h2
          rw [hsame]; omega
      let buf := frames₁ f1 ++ p1
      let emitted₁ := emitted ++ p1
      have hbuf_len0 : (frames₁ f1).length = emitted.length % B := by
        rw [hf1_eq, hbuf_eq, List.length_drop]
        have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm; omega
      have hbuf_lt0 : (frames₁ f1).length < B := by rw [hbuf_len0]; exact Nat.mod_lt _ hB
      have hbuf_lt2B : buf.length < 2 * B := by simp only [buf, List.length_append]; omega
      have hdrop_em₁ : emitted₁.drop ((emitted.length / B) * B) = buf := by
        simp only [emitted₁, buf, hf1_eq, f1, hbuf_eq]
        rw [List.drop_append_of_le_length (Nat.div_mul_le_self emitted.length B)]
      have htot_eq : emitted ++ (xs.drop (curBlk * B + skip)).take remTake =
          emitted₁ ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁ := by
        rw [hsplit_piece, ← List.append_assoc]
      have htot_len : (emitted₁ ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁).length =
          (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length := by
        rw [← htot_eq]
      have hr1W : r + 1 < W := by
        simp only [show remTake ≠ 0 by omega, ↓reduceIte] at hrem_eq
        have hlt_nb : (curBlk * B + skip + remTake - 1) / B < numBlocks B xs.length :=
          div_lt_numBlocks hB (by omega)
        have hsub := Nat.sub_le ((curBlk * B + skip + remTake - 1) / B) curBlk
        omega
      have hem₁_len_le : emitted₁.length ≤ xs.length := by
        simp only [emitted₁, List.length_append]; omega
      have hdiv_em₁_leW : emitted₁.length / B < W := by
        have := Nat.div_le_self emitted₁.length B; omega
      have hread_step : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
          ⟨0, inBase, ⟨curBlk, by omega⟩, ⟨r + 1, hr1W⟩,
            ⟨skip, hskipW⟩, ⟨remTake, by omega⟩, outBase,
            ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
          cfg.frames =
          .read (inBase.val + curBlk) f0
            ⟨1, inBase, ⟨curBlk, by omega⟩, ⟨r + 1, hr1W⟩,
              ⟨skip, hskipW⟩, ⟨remTake, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩ := by
        dsimp only [emExtractRangeCore, f0]; simp
      have hcb_fin : finOfNat W (curBlk + 1) = ⟨curBlk + 1, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      have hr_fin : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      have hrt1_fin : finOfNat W (remTake - p1.length) = ⟨remTake₁, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      by_cases hflush : B ≤ buf.length
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B + 1 := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
            simp only [emitted₁, buf, List.length_append, hbuf_len0]; omega
          have h2 : buf.length = B + (buf.length - B) := by omega
          rw [h1, h2, ← Nat.add_assoc, show (emitted.length / B) * B + B =
            (emitted.length / B + 1) * B by ring,
            Nat.mul_comm (emitted.length / B + 1) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (by omega : buf.length - B < B), Nat.add_zero]
        have hdiv_lt_tot : emitted.length / B < numBlocks B xs.length := by
          have h1 : (emitted.length / B + 1) * B ≤ emitted₁.length := by
            rw [← hdiv_em₁]; exact Nat.div_mul_le_self emitted₁.length B
          have h3 := le_numBlocks_mul (B := B) (N := xs.length) hB
          nlinarith
        let frames₂ := updateAt (updateAt frames₁ f2 (buf.take B)) f1 (buf.drop B)
        let disk₂ := updateAt cfg.disk (outBase.val + emitted.length / B) (buf.take B)
        have hwf₂ : (EMConfig.mk frames₂ disk₂).WellFormed B := by
          refine ⟨fun slot => ?_, fun a => ?_⟩
          · by_cases hs1 : slot = f1
            · subst hs1; simp only [frames₂, updateAt_self, List.length_drop]; omega
            · by_cases hs2 : slot = f2
              · subst hs2; simp only [frames₂, updateAt_of_ne _ _ hs1, updateAt_self,
                  List.length_take]; omega
              · simp [frames₂, hs1, hs2, hwf₁.1 slot]
          · by_cases ha : a = outBase.val + emitted.length / B
            · subst ha; simp only [disk₂, updateAt_self, List.length_take]; omega
            · simp [disk₂, ha, hwf.2 a]
        have hslice₂ : DiskSlice disk₂ B inBase.val xs :=
          hslice.updateAt_of_disjoint (by
            rcases hdisj with h | h
            · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hdiv_lt_tot _) h)
            · exact Or.inr (h.trans (Nat.le_add_right _ _)))
        have hbuf₂ : frames₂ ⟨1, by omega⟩ = emitted₁.drop ((emitted₁.length / B) * B) := by
          simp only [frames₂, f1, updateAt_self, hdiv_em₁,
            show (emitted.length / B + 1) * B = emitted.length / B * B + B by ring,
            ← List.drop_drop, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            disk₂ (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          by_cases hjeq : j = emitted.length / B
          · subst hjeq; simp only [disk₂, updateAt_self, hdrop_em₁]
          · have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
            simp only [disk₂, updateAt_of_ne _ _ hne, hfull j (by omega)]
            have hle : j * B + B ≤ emitted.length := by
              have h1 : (j + 1) * B ≤ (emitted.length / B) * B :=
                Nat.mul_le_mul_right B (by omega)
              have h2 := Nat.div_mul_le_self emitted.length B
              nlinarith
            simp only [emitted₁]
            rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
              simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (curBlk := curBlk + 1) (skip := 0) (remTake := remTake₁)
            (by omega) (NeZero.pos W) (by omega) hbound₁ hrem_eq₁ emitted₁
            (by simp only [emitted₁, List.length_append]; omega)
            ⟨frames₂, disk₂⟩ hwf₂ hslice₂ hbuf₂ hfull₂
        have hint : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
            ⟨1, inBase, ⟨curBlk, by omega⟩, ⟨r + 1, hr1W⟩,
              ⟨skip, hskipW⟩, ⟨remTake, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₁ =
            .internal
              ⟨2, inBase, ⟨curBlk + 1, by omega⟩, ⟨r, by omega⟩,
                ⟨0, NeZero.pos W⟩, ⟨remTake₁, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
              frames₂ := by
          change (if B ≤ buf.length then
            EMAction.internal
              (ExtractCtrl.mk 2 inBase (finOfNat W (curBlk + 1)) (finOfNat W (r + 1 - 1))
                ⟨0, NeZero.pos W⟩ (finOfNat W (remTake - p1.length)) outBase
                ⟨emitted.length / B, _⟩)
              frames₂
            else _) = _
          simp only [hflush, ↓reduceIte]
          rw [hcb_fin, hr_fin, hrt1_fin]; rfl
        have hwr : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
            ⟨2, inBase, ⟨curBlk + 1, by omega⟩, ⟨r, by omega⟩,
              ⟨0, NeZero.pos W⟩, ⟨remTake₁, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₂ =
            .write (outBase.val + emitted.length / B) f2
              ⟨0, inBase, ⟨curBlk + 1, by omega⟩, ⟨r, by omega⟩,
                ⟨0, NeZero.pos W⟩, ⟨remTake₁, by omega⟩, outBase,
                ⟨emitted₁.length / B, hdiv_em₁_leW⟩⟩ := by
          change EMAction.write (outBase.val + emitted.length / B) f2
            (ExtractCtrl.mk 0 inBase ⟨curBlk + 1, _⟩ ⟨r, _⟩ ⟨0, _⟩ ⟨remTake₁, _⟩ outBase
              (finOfNat W (emitted.length / B + 1))) = _
          have hoidx : finOfNat W (emitted.length / B + 1) = ⟨emitted₁.length / B, hdiv_em₁_leW⟩ :=
            by ext; dsimp only; rw [finOfNat_val (by omega), hdiv_em₁]
          rw [hoidx]; rfl
        have hframes₂_f2 : frames₂ f2 = buf.take B := by
          simp only [frames₂, updateAt_of_ne _ _ hf12.symm, updateAt_self]
        have hstep2 : EMExecFrom (emExtractRangeCore (W := W) (M := M) (B := B) hF)
            (⟨2, inBase, ⟨curBlk + 1, by omega⟩, ⟨r, by omega⟩,
              ⟨0, NeZero.pos W⟩, ⟨remTake₁, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩,
              ⟨frames₂, cfg.disk⟩)
            ((), cfg')
            (1 + (r + (numBlocks B (emitted₁ ++ (xs.drop ((curBlk + 1) * B +
              0)).take remTake₁).length -
              emitted₁.length / B))) :=
          EMExecFrom.of_write hwr (by simpa [disk₂, hframes₂_f2] using hrest)
        have hstep1 := EMExecFrom.of_internal hint hwf₂.1 hstep2
        have hstep0 := EMExecFrom.of_read hread_step hstep1
        have hle_nb : emitted₁.length / B ≤
            numBlocks B (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length := by
          have h1 : emitted₁.length / B ≤ numBlocks B emitted₁.length := div_le_numBlocks hB
          have h2 : emitted₁.length ≤
              (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length := by
            calc emitted₁.length
                ≤ emitted₁.length + ((xs.drop ((curBlk + 1) * B + 0)).take remTake₁).length :=
                  Nat.le_add_right _ _
              _ = (emitted₁ ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁).length :=
                  List.length_append.symm
              _ = (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length := htot_len
          exact h1.trans (numBlocks_mono h2)
        have hio_eq : 1 + (1 + (r +
            (numBlocks B (emitted₁ ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁).length -
              emitted₁.length / B))) =
            r + 1 + (numBlocks B (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length -
              emitted.length / B) := by
          rw [htot_len, hdiv_em₁]; omega
        refine ⟨cfg', ?_, by rwa [htot_eq], fun a ha => ?_⟩
        · rw [hio_eq] at hstep0; exact hstep0
        · rw [htot_len] at hout'
          have hne : a ≠ outBase.val + emitted.length / B := by
            have hlt_nb : emitted.length / B <
                numBlocks B (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length := by
              omega
            rcases ha with ha | ha
            · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hlt_nb _) ha)
          rw [hout' a ha]; simp [disk₂, hne]
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
            simp only [emitted₁, buf, List.length_append, hbuf_len0]; omega
          rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (by omega : buf.length < B), Nat.add_zero]
        let frames₂ := updateAt frames₁ f1 buf
        have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
          refine ⟨fun slot => ?_, hwf.2⟩
          by_cases hs1 : slot = f1
          · subst hs1; simp only [frames₂, updateAt_self]; omega
          · simp [frames₂, hs1, hwf₁.1 slot]
        have hbuf₂ : frames₂ ⟨1, by omega⟩ = emitted₁.drop ((emitted₁.length / B) * B) := by
          simp only [frames₂, f1, updateAt_self, hdiv_em₁, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            cfg.disk (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          rw [hfull j hj]
          have hle : j * B + B ≤ emitted.length := by
            have h1 : (j + 1) * B ≤ (emitted.length / B) * B := Nat.mul_le_mul_right B (by omega)
            have h2 := Nat.div_mul_le_self emitted.length B
            nlinarith
          simp only [emitted₁]
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
            simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (curBlk := curBlk + 1) (skip := 0) (remTake := remTake₁)
            (by omega) (NeZero.pos W) (by omega) hbound₁ hrem_eq₁ emitted₁
            (by simp only [emitted₁, List.length_append]; omega)
            ⟨frames₂, cfg.disk⟩ hwf₂ hslice hbuf₂ hfull₂
        have hint : (emExtractRangeCore (W := W) (M := M) (B := B) hF).step
            ⟨1, inBase, ⟨curBlk, by omega⟩, ⟨r + 1, hr1W⟩,
              ⟨skip, hskipW⟩, ⟨remTake, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₁ =
            .internal
              ⟨0, inBase, ⟨curBlk + 1, by omega⟩, ⟨r, by omega⟩,
                ⟨0, NeZero.pos W⟩, ⟨remTake₁, by omega⟩, outBase,
                ⟨emitted₁.length / B, hdiv_em₁_leW⟩⟩
              frames₂ := by
          change (if B ≤ buf.length then _ else
            EMAction.internal
              (ExtractCtrl.mk 0 inBase (finOfNat W (curBlk + 1)) (finOfNat W (r + 1 - 1))
                ⟨0, NeZero.pos W⟩ (finOfNat W (remTake - p1.length)) outBase
                ⟨emitted.length / B, _⟩)
              frames₂) = _
          simp only [hflush, ↓reduceIte]
          have hdiv_fin : (⟨emitted.length / B, by
              have := Nat.div_le_self emitted.length B; omega⟩ : Fin W) =
              ⟨emitted₁.length / B, hdiv_em₁_leW⟩ := Fin.ext hdiv_em₁.symm
          rw [hcb_fin, hr_fin, hrt1_fin, hdiv_fin]; rfl
        have hstep1 := EMExecFrom.of_internal hint hwf₂.1 hrest
        have hstep0 := EMExecFrom.of_read hread_step hstep1
        have hio_eq : 1 + (r +
            (numBlocks B (emitted₁ ++ (xs.drop ((curBlk + 1) * B + 0)).take remTake₁).length -
              emitted₁.length / B)) =
            r + 1 + (numBlocks B (emitted ++ (xs.drop (curBlk * B + skip)).take remTake).length -
              emitted.length / B) := by
          rw [htot_len, hdiv_em₁]; omega
        refine ⟨cfg', ?_, by rwa [htot_eq], fun a ha => ?_⟩
        · rw [hio_eq] at hstep0; exact hstep0
        · rw [htot_len] at hout'; exact hout' a ha

/-- **Preliminaries (i) & (ii) I/O Theorem (`emExtractRange_run`)**: extracting any contiguous
slice `(xs.drop lo).take len` from `inBase` into a disjoint `outBase` uses at most
`3 * scanIO B len` I/Os (`O(1 + len / B)`), independent of the total array size `xs.length`! -/
theorem emExtractRange_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase lo len outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W) (hlo : lo.val + len.val ≤ xs.length)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    let out := (xs.drop lo.val).take len.val
    ∃ cfg' io,
      (emExtractRange (W := W) (M := M) (B := B) hF).Run (inBase, lo, len, outBase) cfg () cfg' io ∧
      io ≤ 3 * scanIO B len.val ∧
      DiskSlice cfg'.disk B outBase.val out ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B out.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  let frames0 := updateAt cfg.frames ⟨1, by omega⟩ []
  have hwf0 : (EMConfig.mk frames0 cfg.disk).WellFormed B := by
    refine ⟨fun slot => ?_, hwf.2⟩
    by_cases hs : slot = ⟨1, by omega⟩
    · subst hs; simp [frames0]
    · simp [frames0, hs, hwf.1 slot]
  let startBlk := lo.val / B
  let skip := lo.val % B
  let numRead := if len.val = 0 then 0 else (lo.val + len.val - 1) / B - startBlk + 1
  have hlo_eq : startBlk * B + skip = lo.val := by
    have hdm := Nat.div_add_mod lo.val B; rw [Nat.mul_comm] at hdm
    simp only [startBlk, skip]; omega
  have hstart_le : startBlk ≤ numBlocks B xs.length := by
    calc startBlk = lo.val / B := rfl
      _ ≤ xs.length / B := Nat.div_le_div_right (by omega)
      _ ≤ numBlocks B xs.length := div_le_numBlocks hB
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  have hnumReadW : numRead < W := by
    by_cases hlen0 : len.val = 0
    · simp [numRead, hlen0, NeZero.pos W]
    · have hlt_nb : (lo.val + len.val - 1) / B < numBlocks B xs.length :=
        div_lt_numBlocks hB (by omega)
      have hsub_le : (lo.val + len.val - 1) / B - startBlk ≤ (lo.val + len.val - 1) / B :=
        Nat.sub_le _ _
      simp only [numRead, hlen0, ↓reduceIte]; omega
  obtain ⟨cfg', hcore, hds, hout⟩ :=
    emExtractRangeCore_loop_run (W := W) (M := M) (B := B) hB hF hxsW hdisj
      (curBlk := startBlk) (remBlks := numRead) (skip := skip) (remTake := len.val)
      (Nat.mod_lt _ hB) (by have := Nat.mod_le lo.val B; omega) hstart_le
      (fun _ => by rw [hlo_eq]; exact hlo)
      (by simp only [numRead, hlo_eq]) [] (by simp; omega)
      ⟨frames0, cfg.disk⟩ hwf0 hslice (by simp [frames0]) (by intro j hj; simp at hj)
  have hcore_init : EMExecFrom (emExtractRangeCore (W := W) (M := M) (B := B) hF)
      ((emExtractRangeCore (W := W) (M := M) (B := B) hF).init (inBase, lo, len, outBase),
        ⟨frames0, cfg.disk⟩)
      ((), cfg')
      (numRead + numBlocks B ((xs.drop lo.val).take len.val).length) := by
    have hinit_eq : (emExtractRangeCore (W := W) (M := M) (B := B) hF).init
        (inBase, lo, len, outBase) =
        ⟨0, inBase, ⟨startBlk, by omega⟩, ⟨numRead, hnumReadW⟩,
          ⟨skip, by have := Nat.mod_le lo.val B; omega⟩, len, outBase, ⟨0, NeZero.pos W⟩⟩ := by
      have hstart_fin : finOfNat W startBlk = ⟨startBlk, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      have hrem_fin : finOfNat W numRead = ⟨numRead, hnumReadW⟩ := by
        ext; exact finOfNat_val hnumReadW
      have hskip_fin : finOfNat W skip = ⟨skip, by have := Nat.mod_le lo.val B; omega⟩ := by
        ext; exact finOfNat_val (by have := Nat.mod_le lo.val B; omega)
      dsimp only [emExtractRangeCore]
      change ExtractCtrl.mk 0 inBase (finOfNat W startBlk) (finOfNat W numRead)
        (finOfNat W skip) len outBase ⟨0, NeZero.pos W⟩ = _
      rw [hstart_fin, hrem_fin, hskip_fin]
    rw [hinit_eq]
    simpa [hlo_eq] using hcore
  have hclear : EMProg.Run
      ({ Ctrl := Bool × (Fin W × Fin W × Fin W × Fin W)
         init := fun x => (false, x)
         step := fun
           | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
           | (true, x), _ => .halt x } : EMProg W M B _ _)
      (inBase, lo, len, outBase) cfg
      (inBase, lo, len, outBase) ⟨frames0, cfg.disk⟩ 0 :=
    EMExecFrom.of_internal rfl hwf0.1 (EMExecFrom.halt rfl)
  have hrun := EMProg.run_comp hwf hclear hcore_init
  have hout_len : ((xs.drop lo.val).take len.val).length = len.val := by
    simp only [List.length_take, List.length_drop]; omega
  have hnumRead_le : numRead ≤ numBlocks B len.val + 1 := by
    by_cases hlen0 : len.val = 0
    · simp [numRead, hlen0]
    · simp only [numRead, hlen0, ↓reduceIte]
      have h1 : len.val ≤ numBlocks B len.val * B := le_numBlocks_mul hB
      have h2 : lo.val < (startBlk + 1) * B := by
        have hdm := Nat.div_add_mod lo.val B; rw [Nat.mul_comm] at hdm
        have := Nat.mod_lt lo.val hB
        have hmul : (startBlk + 1) * B = startBlk * B + B := by ring
        simp only [startBlk] at hmul ⊢; omega
      have h3 : lo.val + len.val - 1 < (startBlk + numBlocks B len.val + 1) * B := by
        have hmul : (startBlk + numBlocks B len.val + 1) * B =
            (startBlk + 1) * B + numBlocks B len.val * B := by ring
        omega
      have h4 : (lo.val + len.val - 1) / B < startBlk + numBlocks B len.val + 1 :=
        (Nat.div_lt_iff_lt_mul hB).mpr h3
      omega
  refine ⟨cfg', numRead + numBlocks B ((xs.drop lo.val).take len.val).length,
    by simpa [emExtractRange] using hrun, ?_, by simpa [hlo_eq] using hds,
      by simpa [hlo_eq] using hout⟩
  rw [hout_len]
  have hle1 : 1 ≤ scanIO B len.val := le_max_left _ _
  have hle2 : numBlocks B len.val ≤ scanIO B len.val := le_max_right _ _
  omega

end Papers.arxiv_2210_13057
