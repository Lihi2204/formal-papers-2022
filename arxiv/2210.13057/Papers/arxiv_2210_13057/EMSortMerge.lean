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

public import Papers.arxiv_2210_13057.EMSortCore

import Mathlib.Tactic.Ring

/-!
# External-Memory `k`-Way Merge Group (`emMergeGroup`)

This module defines the pure `k`-way merge-pass specification (`groupRuns`, `mergePassList`) and
the operational `k`-way group merger `emMergeGroup` (`k = mergeK M B = (M / B - 1) / 2 ≥ 2` for
`6 ≤ M / B`), using `k` input frames, `1` output frame, and `k` single-element cursor frames so
that control state stays strictly `O(1)` scalar registers, proving `emMergeGroup_run` in exact
`2 * gBlks` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-- Merge fan-out `k = (M / B - 1) / 2` reserving `k` input frames, `1` output frame, and `k`
single-element cursor frames inside `M / B` RAM frames. -/
@[expose]
def mergeK (M B : ℕ) : ℕ :=
  (M / B - 1) / 2

theorem two_le_mergeK {M B : ℕ} (hF6 : 6 ≤ M / B) : 2 ≤ mergeK M B := by
  unfold mergeK; omega

theorem two_mul_mergeK_add_one_le {M B : ℕ} (hF6 : 6 ≤ M / B) :
    2 * mergeK M B + 1 ≤ M / B := by
  unfold mergeK; omega

theorem mergeK_lt_div {M B : ℕ} (hF6 : 6 ≤ M / B) : mergeK M B < M / B := by
  unfold mergeK; omega

/-! ### Pure `k`-way merge pass specification -/

/-- The `k` aligned runs of length `runLen` inside group `g` of `xs`. -/
@[expose]
def groupRuns {α : Type*} (runLen k : ℕ) (xs : List α) (g : ℕ) : List (List α) :=
  (List.range k).map fun i => (xs.drop ((g * k + i) * runLen)).take runLen

theorem groupRuns_eq_map {α : Type*} (runLen k : ℕ) (xs : List α) (g : ℕ) :
    groupRuns runLen k xs g =
      (List.range k).map fun i => (xs.drop ((g * k + i) * runLen)).take runLen := rfl

private theorem flatMap_range_aligned {α : Type*} (runLen : ℕ) (xs : List α) (a k : ℕ) :
    ((List.range k).flatMap fun i => (xs.drop ((a + i) * runLen)).take runLen) =
      (xs.drop (a * runLen)).take (k * runLen) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      have h1 : (m + 1) * runLen = m * runLen + runLen := by ring
      have h2 : (a + m) * runLen = a * runLen + m * runLen := by ring
      rw [h1, h2]
      have hys := List.take_append_drop (m * runLen)
        ((xs.drop (a * runLen)).take (m * runLen + runLen))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
        List.drop_drop] at hys
      simpa [Nat.add_comm] using hys

theorem groupRuns_flatten {α : Type*} (runLen k : ℕ) (xs : List α) (g : ℕ) :
    (groupRuns runLen k xs g).flatten = (xs.drop (g * (k * runLen))).take (k * runLen) := by
  unfold groupRuns
  rw [← List.flatMap_def, flatMap_range_aligned,
    show g * k * runLen = g * (k * runLen) by ring]

/-- Pure specification of one `k`-way merge pass multiplying sorted run length by `k`. -/
@[expose]
def mergePassList {α : Type*} (le : α → α → Bool) (k runLen : ℕ) (xs : List α) : List α :=
  if k = 0 ∨ runLen = 0 then xs
  else
    let groupLen := k * runLen
    (List.range (numBlocks groupLen xs.length)).flatMap fun g =>
      kMerge le (groupRuns runLen k xs g)

theorem mergePassList_of_pos {α : Type*} (le : α → α → Bool) {k runLen : ℕ}
    (hk : k ≠ 0) (hr : runLen ≠ 0) (xs : List α) :
    mergePassList le k runLen xs =
      (List.range (numBlocks (k * runLen) xs.length)).flatMap fun g =>
        kMerge le (groupRuns runLen k xs g) := by
  unfold mergePassList; simp [hk, hr]

private theorem flatMap_perm_congr {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, (f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons]
      exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

theorem mergePassList_perm {α : Type*} (le : α → α → Bool) (k runLen : ℕ) (xs : List α) :
    (mergePassList le k runLen xs).Perm xs := by
  unfold mergePassList
  split_ifs with h0
  · exact List.Perm.refl _
  · have hpos : 1 ≤ k * runLen := by
      have hk : 1 ≤ k := by omega
      have hr : 1 ≤ runLen := by omega
      exact Nat.mul_pos hk hr
    refine (flatMap_perm_congr _ _ (fun g => (xs.drop (g * (k * runLen))).take (k * runLen))
      (fun g _ => by
        rw [← groupRuns_flatten]; exact kMerge_perm le _)).trans ?_
    rw [flatMap_chunks_all hpos xs]

theorem mergePassList_length {α : Type*} (le : α → α → Bool) (k runLen : ℕ) (xs : List α) :
    (mergePassList le k runLen xs).length = xs.length :=
  (mergePassList_perm le k runLen xs).length_eq

theorem mergePassList_sortedRuns {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {k runLen : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ runLen) {xs : List α}
    (hxs : SortedRuns le runLen xs) :
    SortedRuns le (k * runLen) (mergePassList le k runLen xs) := by
  intro g
  unfold mergePassList
  have hne : ¬ (k = 0 ∨ runLen = 0) := by omega
  simp only [hne, ↓reduceIte]
  have hgl_pos : 1 ≤ k * runLen := Nat.mul_pos hk hr
  have hdt := drop_take_flatMap_chunks (chunkLen := k * runLen)
    (n := numBlocks (k * runLen) xs.length)
    (f := fun r => kMerge le (groupRuns runLen k xs r))
    (fun i _ hi1 => by
      rw [(kMerge_perm le _).length_eq, groupRuns_flatten, List.length_take, List.length_drop]
      have hgt : (i + 1) * (k * runLen) < xs.length := by
        by_contra hle; push Not at hle
        have hnb := numBlocks_mono (B := k * runLen) hle
        rw [numBlocks_of_mod_zero hgl_pos (Nat.mul_mod_left _ _),
          Nat.mul_div_cancel _ hgl_pos] at hnb
        omega
      have : (i + 1) * (k * runLen) = i * (k * runLen) + k * runLen := by ring
      omega)
    (fun i _ => by
      rw [(kMerge_perm le _).length_eq, groupRuns_flatten]
      exact List.length_take_le _ _) g
  rw [hdt]
  split_ifs
  · apply kMerge_pairwise htrans htotal
    intro q hq
    simp only [groupRuns, List.mem_map] at hq
    obtain ⟨j, _, rfl⟩ := hq
    exact hxs (g * k + j)
  · exact List.Pairwise.nil

/-! ### Operational `k`-way merge of one group (`emMergeGroup`) -/

/-- Control state for `emMergeGroup` (8 scalar `Fin W` registers, `5` phases). -/
@[ext]
structure MergeGroupCtrl (W : ℕ) where
  /-- Execution phase (`0` init load, `1` merge step, `2` flush output, `3` refill, `4` halt). -/
  phase : Fin 5
  /-- Disk base block address of the input runs slice. -/
  inBase : Fin W
  /-- Disk base block address of the merged output slice. -/
  outBase : Fin W
  /-- Starting block offset of the active merge group within `inBase`. -/
  groupStart : Fin W
  /-- Total number of blocks in the active merge group. -/
  groupBlks : Fin W
  /-- Number of blocks per input run in this merge pass. -/
  runBlks : Fin W
  /-- Number of merged output blocks written for the active group. -/
  outOff : Fin W
  /-- RAM frame index currently awaiting a block refill from disk. -/
  pendingSlot : Fin W
  /-- Block offset to load into `pendingSlot`. -/
  pendingOff : Fin W

instance instBoundedCtrlMergeGroup (W : ℕ) : BoundedCtrl W (MergeGroupCtrl W) where
  numStates := 5
  numRegs := 8
  enc :=
    let T := Fin 5 × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 5 := by
      change 5 * (1 * (1 * (1 * (1 * (1 * (1 * (1 * 1))))))) = 5; rfl
    have hnr : BoundedCtrl.numRegs W T = 8 := by
      change 0 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) = 8; rfl
    ⟨fun c =>
      let p := e (c.phase, (c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
        c.outOff, c.pendingSlot, c.pendingOff))
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.inBase, c₁.outBase, c₁.groupStart, c₁.groupBlks, c₁.runBlks,
          c₁.outOff, c₁.pendingSlot, c₁.pendingOff))).1 =
          (e (c₂.phase, (c₂.inBase, c₂.outBase, c₂.groupStart, c₂.groupBlks, c₂.runBlks,
          c₂.outOff, c₂.pendingSlot, c₂.pendingOff))).1 :=
        Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.inBase, c₁.outBase, c₁.groupStart, c₁.groupBlks, c₁.runBlks,
          c₁.outOff, c₁.pendingSlot, c₁.pendingOff))).2 =
          (e (c₂.phase, (c₂.inBase, c₂.outBase, c₂.groupStart, c₂.groupBlks, c₂.runBlks,
          c₂.outOff, c₂.pendingSlot, c₂.pendingOff))).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq; simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      cases c₁; cases c₂; simp_all⟩

/-- Read `(curBlk, remBlks)` from a single-element cursor frame. -/
@[expose]
def readCursor {W : ℕ} (blk : List (EMElem W)) : ℕ × ℕ :=
  match blk with
  | e :: _ => (e.f0.val, e.f1.val)
  | [] => (0, 0)

/-- Find the first run `i < k` whose input frame `frames i` is empty while its cursor frame
`frames (k + 1 + i)` still has `remBlks > 0`. -/
@[expose]
def findRefillSlot {W F : ℕ} (k : ℕ) (hk : 2 * k + 1 ≤ F)
    (frames : Fin F → List (EMElem W)) : Option (Fin k) :=
  (List.finRange k).find? fun i =>
    (frames ⟨i.val, by omega⟩).isEmpty &&
      0 < (readCursor (frames ⟨k + 1 + i.val, by omega⟩)).2

/-- Operational `k`-way merge of one group of `groupBlks` blocks (`runBlks` per run) from `inBase`
into `outBase`, where `k = mergeK M B`. Input: `(inBase, outBase, groupStart, groupBlks,
runBlks)`. -/
@[expose]
def emMergeGroup {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) Unit where
  Ctrl := MergeGroupCtrl W
  init inp :=
    ⟨0, inp.1, inp.2.1, inp.2.2.1, inp.2.2.2.1, inp.2.2.2.2,
      ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
  step c frames :=
    if hk : 2 * mergeK M B + 1 ≤ M / B ∧ 1 ≤ mergeK M B then
      match c.phase.val with
      | 0 =>
          let frames' : Fin (M / B) → List (EMElem W) := fun slot =>
            if slot.val ≤ mergeK M B then []
            else if slot.val < 2 * mergeK M B + 1 then
              let i := slot.val - (mergeK M B + 1)
              let gs := c.groupStart.val
              let ge := gs + c.groupBlks.val
              let s := min ge (gs + i * c.runBlks.val)
              let e := min ge (gs + (i + 1) * c.runBlks.val)
              [mkElem W s (e - s) 0 0]
            else frames slot
          .internal ⟨1, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
            ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ frames'
      | 1 =>
          match findRefillSlot (mergeK M B) hk.1 frames with
          | some i =>
              let (cur, rem) := readCursor (frames ⟨mergeK M B + 1 + i.val, by omega⟩)
              let frames' := updateAt frames ⟨mergeK M B + 1 + i.val, by omega⟩
                [mkElem W (cur + 1) (rem - 1) 0 0]
              .internal ⟨2, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
                c.outOff, finOfNat W i.val, finOfNat W cur⟩ frames'
          | none =>
              if (frames ⟨mergeK M B, by omega⟩).length = B then
                .write (c.outBase.val + c.groupStart.val + c.outOff.val) ⟨mergeK M B, by omega⟩
                  ⟨3, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
                    finOfNat W (c.outOff.val + 1), ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
              else
                let qs := (List.finRange (mergeK M B)).map fun i => frames ⟨i.val, by omega⟩
                match findMinHead le qs with
                | some idx =>
                    if hidx : idx < mergeK M B then
                      match frames ⟨idx, by omega⟩ with
                      | [] => .halt ()
                      | x :: xt =>
                          let frames₁ := updateAt frames ⟨idx, by omega⟩ xt
                          let frames₂ := updateAt frames₁ ⟨mergeK M B, by omega⟩
                            (frames ⟨mergeK M B, by omega⟩ ++ [x])
                          .internal c frames₂
                    else .halt ()
                | none =>
                    if (frames ⟨mergeK M B, by omega⟩).isEmpty then .halt ()
                    else
                      .write (c.outBase.val + c.groupStart.val + c.outOff.val)
                        ⟨mergeK M B, by omega⟩
                        ⟨4, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
                          c.outOff, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
      | 2 =>
          if hs : c.pendingSlot.val < mergeK M B then
            .read (c.inBase.val + c.pendingOff.val) ⟨c.pendingSlot.val, by omega⟩
              ⟨1, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
                c.outOff, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
          else .halt ()
      | 3 =>
          .internal ⟨1, c.inBase, c.outBase, c.groupStart, c.groupBlks, c.runBlks,
            c.outOff, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
            (updateAt frames ⟨mergeK M B, by omega⟩ [])
      | _ => .halt ()
    else .halt ()

/-! ### Helper lemmas for `emMergeGroup_run` -/

private theorem numBlocks_of_pos_lt {B L : ℕ} (h1 : 1 ≤ L) (h2 : L < B) :
    numBlocks B L = 1 :=
  numBlocks_of_pos_le h1 h2.le

private theorem numBlocks_exact_group {B : ℕ} (hB : 1 ≤ B) {N gStart gBlks : ℕ}
    (hle : gStart + gBlks ≤ numBlocks B N) :
    numBlocks B (min (gBlks * B) (N - gStart * B)) = gBlks := by
  cases gBlks with
  | zero => simp [numBlocks_zero]
  | succ m =>
      have hlt_prev : (gStart + m) * B < N := by
        by_contra hge; push Not at hge
        have hnb := numBlocks_mono (B := B) hge
        rw [numBlocks_of_mod_zero hB (Nat.mul_mod_left _ B), Nat.mul_div_cancel _ hB] at hnb
        omega
      have hmul1 : (gStart + m) * B = gStart * B + m * B := by ring
      have hmul2 : (m + 1) * B = m * B + B := by ring
      have hlo : m * B < min ((m + 1) * B) (N - gStart * B) := by omega
      have hhi : min ((m + 1) * B) (N - gStart * B) ≤ (m + 1) * B := min_le_left _ _
      have h1 : numBlocks B (min ((m + 1) * B) (N - gStart * B)) ≤ m + 1 := by
        have := numBlocks_mono (B := B) hhi
        rwa [numBlocks_of_mod_zero hB (Nat.mul_mod_left _ B), Nat.mul_div_cancel _ hB] at this
      have h2 : m + 1 ≤ numBlocks B (min ((m + 1) * B) (N - gStart * B)) := by
        have h3 : m * B + 1 ≤ min ((m + 1) * B) (N - gStart * B) := by omega
        have := numBlocks_mono (B := B) h3
        rwa [numBlocks_mul_add_one hB] at this
      omega

private theorem sum_finRange_update (k : ℕ) (f g : Fin k → ℕ) (i : Fin k)
    (heq : ∀ j : Fin k, j ≠ i → g j = f j) (hi : g i + 1 = f i) :
    ((List.finRange k).map g).sum + 1 = ((List.finRange k).map f).sum := by
  have hsum : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
      (l.map g).sum + 1 = (l.map f).sum := by
    intro l hnd hmem
    induction l with
    | nil => simp at hmem
    | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.mem_cons] at hmem
        simp only [List.map_cons, List.sum_cons]
        rcases hmem with rfl | htl
        · have htl_eq : tl.map g = tl.map f :=
            List.map_congr_left fun b hb => heq b (fun hab => hnd.1 (hab ▸ hb))
          rw [htl_eq]; omega
        · have hne : a ≠ i := fun hab => hnd.1 (hab ▸ htl)
          rw [heq a hne]
          have := ih hnd.2 htl
          omega
  exact hsum (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)

private theorem sum_finRange_telescope (k gs ge rB : ℕ) :
    ((List.finRange k).map fun i =>
        min ge (gs + (i.val + 1) * rB) - min ge (gs + i.val * rB)).sum =
      min ge (gs + k * rB) - min ge gs := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_map]
      have hprev : ((List.finRange m).map
            ((fun i : Fin (m + 1) =>
              min ge (gs + (i.val + 1) * rB) - min ge (gs + i.val * rB)) ∘ Fin.castSucc)).sum =
          min ge (gs + m * rB) - min ge gs := ih
      rw [hprev]
      simp only [Fin.val_last]
      have h1 : min ge gs ≤ min ge (gs + m * rB) := min_le_min_left ge (Nat.le_add_right _ _)
      have h2 : min ge (gs + m * rB) ≤ min ge (gs + (m + 1) * rB) :=
        min_le_min_left ge (Nat.add_le_add_left (Nat.mul_le_mul_right rB (Nat.le_succ m)) gs)
      omega

private theorem fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

private theorem numBlocks_mul_add {B : ℕ} (hB : 1 ≤ B) (m L : ℕ) :
    numBlocks B (m * B + L) = m + numBlocks B L := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hmul : (k + 1) * B + L = B + (k * B + L) := by ring
      rw [hmul, numBlocks_add_B hB, ih]
      omega

/-- Remaining runs across the `mergeK M B` input streams from frames and unread disk suffixes. -/
private def mgRemRuns {W M B : ℕ} (hF6 : 6 ≤ M / B) (xs : List (EMElem W))
    (frames : Fin (M / B) → List (EMElem W)) : List (List (EMElem W)) :=
  (List.finRange (mergeK M B)).map fun i =>
    let p := readCursor
      (frames ⟨mergeK M B + 1 + i.val, by have := two_mul_mergeK_add_one_le hF6; omega⟩)
    frames ⟨i.val, by have := two_mul_mergeK_add_one_le hF6; omega⟩ ++
      (xs.drop (p.1 * B)).take (p.2 * B)

/-- Total remaining unread disk blocks across all `mergeK M B` cursor frames. -/
private def mgRemReads {W M B : ℕ} (hF6 : 6 ≤ M / B)
    (frames : Fin (M / B) → List (EMElem W)) : ℕ :=
  ((List.finRange (mergeK M B)).map fun i =>
    (readCursor
      (frames ⟨mergeK M B + 1 + i.val, by have := two_mul_mergeK_add_one_le hF6; omega⟩)).2).sum

private theorem emMergeGroup_phase1_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (hkW : mergeK M B < W)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {gStart gBlks rBlks : ℕ}
    (hgStartW : gStart < W) (hgBlksW : gBlks < W) (hrBlksW : rBlks < W)
    {xs : List (EMElem W)} (hxsW : xs.length < W)
    (hgEnd : gStart + gBlks ≤ numBlocks B xs.length)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    (targetOut : List (EMElem W))
    (htargetLen : targetOut.length = ((xs.drop (gStart * B)).take (gBlks * B)).length)
    (outOff : ℕ) (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hsliceIn : DiskSlice cfg.disk B inBase.val xs)
    (houtOff_le : outOff * B ≤ targetOut.length)
    (hdiskOut : ∀ j < outOff, cfg.disk (outBase.val + gStart + j) = (targetOut.drop (j * B)).take B)
    (hcur : ∀ i : Fin (mergeK M B),
      ∃ cur rem,
        cfg.frames ⟨mergeK M B + 1 + i.val, by have := two_mul_mergeK_add_one_le hF6; omega⟩ =
          [mkElem W cur rem 0 0] ∧
        cur + rem ≤ gStart + gBlks)
    (hinv : targetOut.take (outOff * B) ++
        cfg.frames ⟨mergeK M B, by have := two_mul_mergeK_add_one_le hF6; omega⟩ ++
        kMerge le (mgRemRuns hF6 xs cfg.frames) = targetOut) :
    let remReads := mgRemReads hF6 cfg.frames
    let remWrites := numBlocks B
      ((cfg.frames ⟨mergeK M B, by have := two_mul_mergeK_add_one_le hF6; omega⟩).length +
        (kMerge le (mgRemRuns hF6 xs cfg.frames)).length)
    ∃ cfg',
      EMExecFrom (emMergeGroup (W := W) (M := M) (B := B) le)
        (⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
          ⟨outOff, by
            have htl : targetOut.length ≤ gBlks * B := by
              rw [htargetLen]; exact List.length_take_le _ _
            have : outOff ≤ gBlks := by
              by_contra hgt; push Not at hgt
              have h1 : (gBlks + 1) * B ≤ outOff * B := Nat.mul_le_mul_right B hgt
              have h2 : (gBlks + 1) * B = gBlks * B + B := by ring
              omega
            omega⟩,
          ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩, cfg)
        ((), cfg') (remReads + remWrites) ∧
      (∀ j < numBlocks B targetOut.length,
        cfg'.disk (outBase.val + gStart + j) = (targetOut.drop (j * B)).take B) ∧
      (∀ a, a < outBase.val + gStart + outOff ∨
          outBase.val + gStart + numBlocks B targetOut.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hk_ge2 : 2 ≤ mergeK M B := two_le_mergeK hF6
  have hk_bound : 2 * mergeK M B + 1 ≤ M / B := two_mul_mergeK_add_one_le hF6
  have hkf : 2 * mergeK M B + 1 ≤ M / B ∧ 1 ≤ mergeK M B := ⟨hk_bound, by omega⟩
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  generalize hmeas :
      3 * mgRemReads hF6 cfg.frames +
      2 * (kMerge le (mgRemRuns hF6 xs cfg.frames)).length +
      (if (cfg.frames ⟨mergeK M B, by omega⟩).length = 0 then 0 else 1) = meas
  induction meas using Nat.strongRecOn generalizing outOff cfg with
  | ind meas ih =>
      dsimp only
      have hlenEq : outOff * B + (cfg.frames ⟨mergeK M B, by omega⟩).length +
          (kMerge le (mgRemRuns hF6 xs cfg.frames)).length = targetOut.length := by
        have h := congrArg List.length hinv
        simp only [List.length_append, List.length_take, Nat.min_eq_left houtOff_le] at h
        exact h
      have hnumBlksEq : numBlocks B targetOut.length =
          outOff + numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
            (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by
        have h1 : targetOut.length =
            outOff * B + ((cfg.frames ⟨mergeK M B, by omega⟩).length +
              (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by omega
        rw [h1, numBlocks_mul_add hB]
      have houtOffW : outOff < W := by
        have htl : targetOut.length ≤ gBlks * B := by
          rw [htargetLen]; exact List.length_take_le _ _
        have : outOff ≤ gBlks := by
          by_contra hgt; push Not at hgt
          have h1 : (gBlks + 1) * B ≤ outOff * B := Nat.mul_le_mul_right B hgt
          have h2 : (gBlks + 1) * B = gBlks * B + B := by ring
          omega
        omega
      cases hfind : findRefillSlot (mergeK M B) hk_bound cfg.frames with
      | some i =>
          have hmem_find := List.find?_some hfind
          simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hmem_find
          rcases hmem_find with ⟨hempty, hrem_pos⟩
          obtain ⟨cur, rem, hcur_eq, hcur_le⟩ := hcur i
          have hcurW : cur < W := by omega
          have hremW : rem < W := by omega
          have hrc_i : readCursor (cfg.frames ⟨mergeK M B + 1 + i.val, by omega⟩) = (cur, rem) := by
            rw [hcur_eq]; simp [readCursor, finOfNat_val hcurW, finOfNat_val hremW]
          rw [hrc_i] at hrem_pos
          dsimp only at hrem_pos
          have hcur1W : cur + 1 < W := by omega
          have hrem1W : rem - 1 < W := by omega
          let frames₁ := updateAt cfg.frames ⟨mergeK M B + 1 + i.val, by omega⟩
            [mkElem W (cur + 1) (rem - 1) 0 0]
          let frames₂ := updateAt frames₁ ⟨i.val, by omega⟩ (cfg.disk (inBase.val + cur))
          have hwf₁ : ∀ f : Fin (M / B), (frames₁ f).length ≤ B := by
            intro f
            by_cases hf : f = ⟨mergeK M B + 1 + i.val, by omega⟩
            · subst hf; simp only [frames₁, updateAt_self, List.length_singleton]; exact hB
            · simp only [frames₁, updateAt_of_ne _ _ hf]; exact hwf.1 f
          have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
            refine ⟨fun f => ?_, hwf.2⟩
            by_cases hf : f = ⟨i.val, by omega⟩
            · subst hf; simp only [frames₂, updateAt_self]; exact hwf.2 _
            · simp only [frames₂, updateAt_of_ne _ _ hf]; exact hwf₁ f
          have hstep1 : (emMergeGroup (W := W) (M := M) (B := B) le).step
              ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
              .internal ⟨2, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                ⟨outOff, houtOffW⟩, ⟨i.val, by omega⟩, ⟨cur, hcurW⟩⟩ frames₁ := by
            dsimp only [emMergeGroup]
            simp only [hkf, and_self, ↓reduceDIte, show (1 : Fin 5).val = 1 from rfl, hfind, hrc_i]
            have h1 : finOfNat W i.val = ⟨i.val, by omega⟩ := by ext; exact finOfNat_val (by omega)
            have h2 : finOfNat W cur = ⟨cur, hcurW⟩ := by ext; exact finOfNat_val hcurW
            rw [h1, h2]
          have hstep2 : (emMergeGroup (W := W) (M := M) (B := B) le).step
              ⟨2, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                ⟨outOff, houtOffW⟩, ⟨i.val, by omega⟩, ⟨cur, hcurW⟩⟩ frames₁ =
              .read (inBase.val + cur) ⟨i.val, by omega⟩
                ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                  ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ := by
            dsimp only [emMergeGroup]
            simp only [hkf, and_self, ↓reduceDIte, show (2 : Fin 5).val = 2 from rfl, i.isLt]
          have hcur₂ : ∀ j : Fin (mergeK M B), ∃ c' r',
              frames₂ ⟨mergeK M B + 1 + j.val, by omega⟩ = [mkElem W c' r' 0 0] ∧
              c' + r' ≤ gStart + gBlks := by
            intro j
            have hne1 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠ ⟨i.val, by omega⟩ :=
              fin_mk_ne _ _ (by omega)
            simp only [frames₂, updateAt_of_ne _ _ hne1]
            by_cases hji : j = i
            · subst hji
              refine ⟨cur + 1, rem - 1, ?_, by omega⟩
              simp only [frames₁, updateAt_self]
            · have hne2 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B + 1 + i.val, by omega⟩ :=
                fin_mk_ne _ _ (by intro h; exact hji (Fin.ext (by omega)))
              simp only [frames₁, updateAt_of_ne _ _ hne2]
              exact hcur j
          have hfk_eq : frames₂ ⟨mergeK M B, by omega⟩ = cfg.frames ⟨mergeK M B, by omega⟩ := by
            have hne1 : (⟨mergeK M B, by omega⟩ : Fin (M / B)) ≠ ⟨i.val, by omega⟩ :=
              fin_mk_ne _ _ (by omega)
            have hne2 : (⟨mergeK M B, by omega⟩ : Fin (M / B)) ≠
                ⟨mergeK M B + 1 + i.val, by omega⟩ := fin_mk_ne _ _ (by omega)
            simp only [frames₂, frames₁, updateAt_of_ne _ _ hne1, updateAt_of_ne _ _ hne2]
          have hremRuns_eq : mgRemRuns hF6 xs frames₂ = mgRemRuns hF6 xs cfg.frames := by
            unfold mgRemRuns
            apply List.map_congr_left
            intro j _
            have hne_ci : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                ⟨i.val, by omega⟩ := fin_mk_ne _ _ (by omega)
            by_cases hji : j = i
            · subst hji
              have hrc2 : readCursor (frames₂ ⟨mergeK M B + 1 + j.val, by omega⟩) =
                  (cur + 1, rem - 1) := by
                simp only [frames₂, updateAt_of_ne _ _ hne_ci, frames₁, updateAt_self,
                  readCursor, mkElem_f0, mkElem_f1, finOfNat_val hcur1W, finOfNat_val hrem1W]
              rw [hrc2, hrc_i]
              simp only [frames₂, updateAt_self, hempty, List.nil_append]
              rw [hsliceIn cur (by omega)]
              have hmul1 : rem * B = B + (rem - 1) * B := by
                cases rem with
                | zero => omega
                | succ r' => simp only [Nat.add_sub_cancel]; ring
              have hmul2 : (cur + 1) * B = cur * B + B := by ring
              rw [hmul1, hmul2]
              have hys := List.take_append_drop B ((xs.drop (cur * B)).take (B + (rem - 1) * B))
              rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
                List.drop_drop, Nat.add_sub_cancel_left] at hys
              simpa only [Nat.add_comm] using hys
            · have hne_f1 : (⟨j.val, by omega⟩ : Fin (M / B)) ≠ ⟨i.val, by omega⟩ :=
                fin_mk_ne _ _ (fun h => hji (Fin.ext h))
              have hne_f2 : (⟨j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B + 1 + i.val, by omega⟩ := fin_mk_ne _ _ (by omega)
              have hne_c2 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B + 1 + i.val, by omega⟩ :=
                fin_mk_ne _ _ (fun h => hji (Fin.ext (by omega)))
              simp only [frames₂, frames₁, updateAt_of_ne _ _ hne_ci, updateAt_of_ne _ _ hne_c2,
                updateAt_of_ne _ _ hne_f1, updateAt_of_ne _ _ hne_f2]
          have hremReads_drop : mgRemReads hF6 frames₂ + 1 = mgRemReads hF6 cfg.frames := by
            unfold mgRemReads
            apply sum_finRange_update (mergeK M B)
              (fun j => (readCursor (cfg.frames ⟨mergeK M B + 1 + j.val, by omega⟩)).2)
              (fun j => (readCursor (frames₂ ⟨mergeK M B + 1 + j.val, by omega⟩)).2) i
            · intro j hji
              have hne1 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨i.val, by omega⟩ := fin_mk_ne _ _ (by omega)
              have hne2 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B + 1 + i.val, by omega⟩ :=
                fin_mk_ne _ _ (fun h => hji (Fin.ext (by omega)))
              simp only [frames₂, frames₁, updateAt_of_ne _ _ hne1, updateAt_of_ne _ _ hne2]
            · have hne1 : (⟨mergeK M B + 1 + i.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨i.val, by omega⟩ := fin_mk_ne _ _ (by omega)
              simp only [frames₂, frames₁, updateAt_of_ne _ _ hne1, updateAt_self, hcur_eq,
                readCursor, mkElem_f0, mkElem_f1, finOfNat_val hcur1W, finOfNat_val hrem1W,
                finOfNat_val hcurW, finOfNat_val hremW]
              omega
          have hinv₂ : targetOut.take (outOff * B) ++ frames₂ ⟨mergeK M B, by omega⟩ ++
              kMerge le (mgRemRuns hF6 xs frames₂) = targetOut := by
            rw [hfk_eq, hremRuns_eq]; exact hinv
          obtain ⟨cfg', hrest, hds', hout'⟩ := ih _ (by
            simp only [hfk_eq, hremRuns_eq]; omega) outOff ⟨frames₂, cfg.disk⟩ hwf₂ hsliceIn
            houtOff_le hdiskOut hcur₂ hinv₂ rfl
          have hio : 1 + (mgRemReads hF6 frames₂ +
              numBlocks B ((frames₂ ⟨mergeK M B, by omega⟩).length +
                (kMerge le (mgRemRuns hF6 xs frames₂)).length)) =
              mgRemReads hF6 cfg.frames +
              numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by
            rw [hfk_eq, hremRuns_eq]; omega
          have hexec := EMExecFrom.of_internal hstep1 hwf₁ (EMExecFrom.of_read hstep2 hrest)
          rw [hio] at hexec
          exact ⟨cfg', hexec, hds', hout'⟩
      | none =>
          have hall_ready : ∀ i : Fin (mergeK M B), cfg.frames ⟨i.val, by omega⟩ ≠ [] ∨
              (readCursor (cfg.frames ⟨mergeK M B + 1 + i.val, by omega⟩)).2 = 0 := by
            intro i
            have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
            simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_and] at hfalse
            by_cases he : cfg.frames ⟨i.val, by omega⟩ = []
            · right; have := hfalse he; omega
            · left; exact he
          by_cases hfull : (cfg.frames ⟨mergeK M B, by omega⟩).length = B
          · have hout1_le : (outOff + 1) * B ≤ targetOut.length := by
              have hmul : (outOff + 1) * B = outOff * B + B := by ring
              omega
            have hout1W : outOff + 1 < W := by
              have htl : targetOut.length ≤ gBlks * B := by
                rw [htargetLen]; exact List.length_take_le _ _
              have : outOff + 1 ≤ gBlks := by
                by_contra hgt; push Not at hgt
                have h1 : (gBlks + 1) * B ≤ (outOff + 1) * B := Nat.mul_le_mul_right B hgt
                have h2 : (gBlks + 1) * B = gBlks * B + B := by ring
                omega
              omega
            let disk₁ := updateAt cfg.disk (outBase.val + gStart + outOff)
              (cfg.frames ⟨mergeK M B, by omega⟩)
            let frames₁ := updateAt cfg.frames ⟨mergeK M B, by omega⟩ []
            have hwf₁ : (EMConfig.mk frames₁ disk₁).WellFormed B := by
              refine ⟨fun f => ?_, fun a => ?_⟩
              · by_cases hf : f = ⟨mergeK M B, by omega⟩
                · subst hf; simp only [frames₁, updateAt_self, List.length_nil]; omega
                · simp only [frames₁, updateAt_of_ne _ _ hf]; exact hwf.1 f
              · by_cases ha : a = outBase.val + gStart + outOff
                · subst ha; simp only [disk₁, updateAt_self]; exact hwf.1 _
                · simp only [disk₁, updateAt_of_ne _ _ ha]; exact hwf.2 a
            have hsliceIn₁ : DiskSlice disk₁ B inBase.val xs := by
              refine hsliceIn.frame_unchanged fun j hj => ?_
              have hne : inBase.val + j ≠ outBase.val + gStart + outOff := by
                have hlt_blk : outOff < gBlks := by
                  have htl : targetOut.length ≤ gBlks * B := by
                    rw [htargetLen]; exact List.length_take_le _ _
                  have h1 : (outOff + 1) * B = outOff * B + B := by ring
                  by_contra hge; push Not at hge
                  have h2 : gBlks * B ≤ outOff * B := Nat.mul_le_mul_right B hge
                  omega
                rcases hdisj with h0 | h0 <;> omega
              simp only [disk₁, updateAt_of_ne _ _ hne]
            have hblk_eq : cfg.frames ⟨mergeK M B, by omega⟩ =
                (targetOut.drop (outOff * B)).take B := by
              have h1 := congrArg (fun l => (l.drop (outOff * B)).take B) hinv
              rw [List.append_assoc, List.drop_append,
                List.length_take, Nat.min_eq_left houtOff_le,
                List.drop_eq_nil_of_le (by rw [List.length_take, Nat.min_eq_left houtOff_le]),
                List.nil_append, Nat.sub_self, List.drop_zero,
                List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)] at h1
              exact h1
            have hdiskOut₁ : ∀ j < outOff + 1,
                disk₁ (outBase.val + gStart + j) = (targetOut.drop (j * B)).take B := by
              intro j hj
              by_cases hjeq : j = outOff
              · subst hjeq; simp only [disk₁, updateAt_self]; exact hblk_eq
              · have hne : outBase.val + gStart + j ≠ outBase.val + gStart + outOff := by omega
                simp only [disk₁, updateAt_of_ne _ _ hne]
                exact hdiskOut j (by omega)
            have hcur₁ : ∀ j : Fin (mergeK M B), ∃ c' r',
                frames₁ ⟨mergeK M B + 1 + j.val, by omega⟩ = [mkElem W c' r' 0 0] ∧
                c' + r' ≤ gStart + gBlks := by
              intro j
              have hne : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
              simp only [frames₁, updateAt_of_ne _ _ hne]; exact hcur j
            have hremRuns₁ : mgRemRuns hF6 xs frames₁ = mgRemRuns hF6 xs cfg.frames := by
              unfold mgRemRuns; apply List.map_congr_left; intro j _
              have hne1 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
              have hne2 : (⟨j.val, by omega⟩ : Fin (M / B)) ≠ ⟨mergeK M B, by omega⟩ :=
                fin_mk_ne _ _ (by omega)
              simp only [frames₁, updateAt_of_ne _ _ hne1, updateAt_of_ne _ _ hne2]
            have hremReads₁ : mgRemReads hF6 frames₁ = mgRemReads hF6 cfg.frames := by
              unfold mgRemReads; congr 1; apply List.map_congr_left; intro j _
              have hne : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                  ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
              simp only [frames₁, updateAt_of_ne _ _ hne]
            have htake_next : targetOut.take ((outOff + 1) * B) =
                targetOut.take (outOff * B) ++ cfg.frames ⟨mergeK M B, by omega⟩ := by
              have hmul : (outOff + 1) * B = outOff * B + B := by ring
              rw [hmul, hblk_eq]
              have hys := List.take_append_drop (outOff * B) (targetOut.take (outOff * B + B))
              rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
                Nat.add_sub_cancel_left] at hys
              exact hys.symm
            have hinv₁ : targetOut.take ((outOff + 1) * B) ++ frames₁ ⟨mergeK M B, by omega⟩ ++
                kMerge le (mgRemRuns hF6 xs frames₁) = targetOut := by
              rw [htake_next, hremRuns₁]
              simp only [frames₁, updateAt_self, List.append_nil]
              exact hinv
            have hstepW : (emMergeGroup (W := W) (M := M) (B := B) le).step
                ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                  ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                .write (outBase.val + gStart + outOff) ⟨mergeK M B, by omega⟩
                  ⟨3, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                    ⟨outOff + 1, hout1W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ := by
              dsimp only [emMergeGroup]
              simp only [hkf, and_self, ↓reduceDIte, show (1 : Fin 5).val = 1 from rfl, hfind,
                hfull, ↓reduceIte]
              have hfn : finOfNat W (outOff + 1) = ⟨outOff + 1, hout1W⟩ := by
                ext; exact finOfNat_val hout1W
              rw [hfn]
            have hstepClr : (emMergeGroup (W := W) (M := M) (B := B) le).step
                ⟨3, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                  ⟨outOff + 1, hout1W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                .internal ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩,
                  ⟨rBlks, hrBlksW⟩, ⟨outOff + 1, hout1W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
                  frames₁ := by
              dsimp only [emMergeGroup]
              simp only [hkf, and_self, ↓reduceDIte, show (3 : Fin 5).val = 3 from rfl]; rfl
            obtain ⟨cfg', hrest, hds', hout'⟩ := ih _ (by
              rw [hremReads₁, hremRuns₁]
              simp only [frames₁, updateAt_self, List.length_nil, ↓reduceIte]
              have hne0 : (cfg.frames ⟨mergeK M B, by omega⟩).length ≠ 0 := by omega
              simp only [hne0, ↓reduceIte] at hmeas
              omega) (outOff + 1) ⟨frames₁, disk₁⟩ hwf₁ hsliceIn₁ hout1_le
              hdiskOut₁ hcur₁ hinv₁ rfl
            have hio : 1 + (mgRemReads hF6 frames₁ +
                numBlocks B ((frames₁ ⟨mergeK M B, by omega⟩).length +
                  (kMerge le (mgRemRuns hF6 xs frames₁)).length)) =
                mgRemReads hF6 cfg.frames +
                numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                  (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by
              rw [hremReads₁, hremRuns₁]
              simp only [frames₁, updateAt_self, List.length_nil, Nat.zero_add]
              rw [hfull, numBlocks_add_B hB]
              omega
            have hexec := EMExecFrom.of_write hstepW (EMExecFrom.of_internal hstepClr hwf₁.1 hrest)
            rw [hio] at hexec
            refine ⟨cfg', hexec, hds', fun a ha => ?_⟩
            rw [hout' a (by rcases ha with ha | ha <;> [left; right] <;> omega)]
            have hne : a ≠ outBase.val + gStart + outOff := by
              have hlt_w : 1 ≤ numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                  (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by
                rw [hfull, numBlocks_add_B hB]; omega
              rcases ha with ha | ha <;> omega
            simp only [disk₁, updateAt_of_ne _ _ hne]
          · have hltB : (cfg.frames ⟨mergeK M B, by omega⟩).length < B := by
              have := hwf.1 ⟨mergeK M B, by omega⟩; omega
            let qsFrames := (List.finRange (mergeK M B)).map fun i => cfg.frames ⟨i.val, by omega⟩
            have hheads : qsFrames.map List.head? = (mgRemRuns hF6 xs cfg.frames).map List.head? :=
              by
              dsimp only [qsFrames]; unfold mgRemRuns
              rw [List.map_map, List.map_map]
              apply List.map_congr_left
              intro i _
              simp only [Function.comp_apply]
              rcases hall_ready i with hne | hr0
              · cases hfi : cfg.frames ⟨i.val, by omega⟩ with
                | nil => exact absurd hfi hne
                | cons a tl => rfl
              · rw [hr0]; simp
            have hfm_eq : findMinHead le qsFrames = findMinHead le (mgRemRuns hF6 xs cfg.frames) :=
              findMinHead_eq_of_map_head? le hheads
            cases hmin : findMinHead le qsFrames with
            | some idx =>
                obtain ⟨hidx_len, x, xt, hqi⟩ := findMinHead_some_mem hmin
                have hidx : idx < mergeK M B := by
                  dsimp only [qsFrames] at hidx_len; simpa using hidx_len
                have hfi : cfg.frames ⟨idx, by omega⟩ = x :: xt := by
                  dsimp only [qsFrames] at hqi; simpa [List.getElem_map] using hqi
                have hfm_rem : findMinHead le (mgRemRuns hF6 xs cfg.frames) = some idx :=
                  hfm_eq.symm.trans hmin
                have hrem_i : (mgRemRuns hF6 xs cfg.frames)[idx]'(by
                    unfold mgRemRuns; simpa using hidx) =
                    x :: (xt ++ (xs.drop
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).1 * B)).take
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).2 * B)) := by
                  unfold mgRemRuns
                  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
                  rw [hfi, List.cons_append]
                let frames₁ := updateAt cfg.frames ⟨idx, by omega⟩ xt
                let frames₂ := updateAt frames₁ ⟨mergeK M B, by omega⟩
                  (cfg.frames ⟨mergeK M B, by omega⟩ ++ [x])
                have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
                  refine ⟨fun f => ?_, hwf.2⟩
                  by_cases hfk : f = ⟨mergeK M B, by omega⟩
                  · subst hfk; simp only [frames₂, updateAt_self, List.length_append,
                      List.length_singleton]; omega
                  · simp only [frames₂, updateAt_of_ne _ _ hfk]
                    by_cases hfi' : f = ⟨idx, by omega⟩
                    · subst hfi'
                      have hleB := hwf.1 ⟨idx, by omega⟩
                      rw [hfi, List.length_cons] at hleB
                      simp only [frames₁, updateAt_self]; omega
                    · simp only [frames₁, updateAt_of_ne _ _ hfi']; exact hwf.1 f
                have hstepPop : (emMergeGroup (W := W) (M := M) (B := B) le).step
                    ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                      ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                    .internal ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩,
                      ⟨rBlks, hrBlksW⟩, ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
                      frames₂ := by
                  dsimp only [emMergeGroup]
                  simp only [hkf, and_self, ↓reduceDIte, show (1 : Fin 5).val = 1 from rfl, hfind,
                    hfull, ↓reduceIte]
                  dsimp only [qsFrames] at hmin
                  rw [hmin]
                  simp only [hidx, ↓reduceDIte, hfi]; rfl
                have hcur₂ : ∀ j : Fin (mergeK M B), ∃ c' r',
                    frames₂ ⟨mergeK M B + 1 + j.val, by omega⟩ = [mkElem W c' r' 0 0] ∧
                    c' + r' ≤ gStart + gBlks := by
                  intro j
                  have hne1 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                      ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
                  have hne2 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                      ⟨idx, by omega⟩ := fin_mk_ne _ _ (by omega)
                  simp only [frames₂, frames₁, updateAt_of_ne _ _ hne1, updateAt_of_ne _ _ hne2]
                  exact hcur j
                have hremReads₂ : mgRemReads hF6 frames₂ = mgRemReads hF6 cfg.frames := by
                  unfold mgRemReads; congr 1; apply List.map_congr_left; intro j _
                  have hne1 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                      ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
                  have hne2 : (⟨mergeK M B + 1 + j.val, by omega⟩ : Fin (M / B)) ≠
                      ⟨idx, by omega⟩ := fin_mk_ne _ _ (by omega)
                  simp only [frames₂, frames₁, updateAt_of_ne _ _ hne1, updateAt_of_ne _ _ hne2]
                have hremRuns₂ : mgRemRuns hF6 xs frames₂ =
                    (mgRemRuns hF6 xs cfg.frames).set idx (xt ++ (xs.drop
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).1 * B)).take
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).2 * B)) := by
                  apply List.ext_getElem
                  · unfold mgRemRuns; simp
                  · intro j hj1 hj2
                    have hjk : j < mergeK M B := by unfold mgRemRuns at hj1; simpa using hj1
                    have hne_ck : (⟨mergeK M B + 1 + j, by omega⟩ : Fin (M / B)) ≠
                        ⟨mergeK M B, by omega⟩ := fin_mk_ne _ _ (by omega)
                    have hne_ci : (⟨mergeK M B + 1 + j, by omega⟩ : Fin (M / B)) ≠
                        ⟨idx, by omega⟩ := fin_mk_ne _ _ (by omega)
                    have hne_jk : (⟨j, by omega⟩ : Fin (M / B)) ≠ ⟨mergeK M B, by omega⟩ :=
                      fin_mk_ne _ _ (by omega)
                    by_cases hjeq : j = idx
                    · subst hjeq
                      unfold mgRemRuns at hj1 hj2 ⊢
                      simp only [List.getElem_set_self, List.getElem_map, List.getElem_finRange,
                        Fin.val_cast]
                      simp only [frames₂, frames₁, updateAt_of_ne _ _ hne_ck,
                        updateAt_of_ne _ _ hne_ci, updateAt_of_ne _ _ hne_jk, updateAt_self]
                    · have hne_ji : (⟨j, by omega⟩ : Fin (M / B)) ≠ ⟨idx, by omega⟩ :=
                        fin_mk_ne _ _ hjeq
                      unfold mgRemRuns at hj1 hj2 ⊢
                      simp only [List.getElem_set_ne (Ne.symm hjeq), List.getElem_map,
                        List.getElem_finRange, Fin.val_cast]
                      simp only [frames₂, frames₁, updateAt_of_ne _ _ hne_ck,
                        updateAt_of_ne _ _ hne_ci, updateAt_of_ne _ _ hne_jk,
                        updateAt_of_ne _ _ hne_ji]
                have hkMerge_unfold : kMerge le (mgRemRuns hF6 xs cfg.frames) =
                    x :: kMerge le ((mgRemRuns hF6 xs cfg.frames).set idx (xt ++ (xs.drop
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).1 * B)).take
                      ((readCursor (cfg.frames ⟨mergeK M B + 1 + idx, by omega⟩)).2 * B))) :=
                  kMerge_of_some le _ hfm_rem (by unfold mgRemRuns; simpa using hidx) hrem_i
                have hinv₂ : targetOut.take (outOff * B) ++ frames₂ ⟨mergeK M B, by omega⟩ ++
                    kMerge le (mgRemRuns hF6 xs frames₂) = targetOut := by
                  rw [hremRuns₂]
                  simp only [frames₂, updateAt_self, List.append_assoc, List.singleton_append]
                  rw [← hkMerge_unfold]
                  simpa only [List.append_assoc] using hinv
                have hkm_len : (kMerge le (mgRemRuns hF6 xs frames₂)).length + 1 =
                    (kMerge le (mgRemRuns hF6 xs cfg.frames)).length := by
                  rw [hremRuns₂, hkMerge_unfold, List.length_cons]
                obtain ⟨cfg', hrest, hds', hout'⟩ := ih _ (by
                  dsimp only; rw [hremReads₂]; split_ifs <;> omega) outOff ⟨frames₂, cfg.disk⟩ hwf₂
                  hsliceIn houtOff_le hdiskOut hcur₂ hinv₂ rfl
                have hio : mgRemReads hF6 frames₂ +
                    numBlocks B ((frames₂ ⟨mergeK M B, by omega⟩).length +
                      (kMerge le (mgRemRuns hF6 xs frames₂)).length) =
                    mgRemReads hF6 cfg.frames +
                    numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                      (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by
                  rw [hremReads₂]
                  simp only [frames₂, updateAt_self, List.length_append, List.length_singleton]
                  have hsum : (cfg.frames ⟨mergeK M B, by omega⟩).length + 1 +
                      (kMerge le (mgRemRuns hF6 xs frames₂)).length =
                      (cfg.frames ⟨mergeK M B, by omega⟩).length +
                      (kMerge le (mgRemRuns hF6 xs cfg.frames)).length := by omega
                  rw [hsum]
                have hexec := EMExecFrom.of_internal hstepPop hwf₂.1 hrest
                rw [hio] at hexec
                exact ⟨cfg', hexec, hds', hout'⟩
            | none =>
                have hfm_rem : findMinHead le (mgRemRuns hF6 xs cfg.frames) = none :=
                  hfm_eq.symm.trans hmin
                have hall_nil : ∀ q ∈ qsFrames, q = [] := (findMinHead_eq_none_iff le _).mp hmin
                have hremReads0 : mgRemReads hF6 cfg.frames = 0 := by
                  unfold mgRemReads
                  rw [List.sum_eq_zero_iff]
                  intro x hx
                  simp only [List.mem_map] at hx
                  obtain ⟨i, _, rfl⟩ := hx
                  have hfi0 : cfg.frames ⟨i.val, by omega⟩ = [] :=
                    hall_nil _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
                  rcases hall_ready i with hne | hr0
                  · exact absurd hfi0 hne
                  · exact hr0
                have hkm0 : kMerge le (mgRemRuns hF6 xs cfg.frames) = [] :=
                  kMerge_of_none le _ hfm_rem
                rw [hkm0, List.append_nil] at hinv
                by_cases hfk0 : cfg.frames ⟨mergeK M B, by omega⟩ = []
                · have hrw0 : numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                      (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) = 0 := by
                    rw [hfk0, hkm0]; simp [numBlocks_zero]
                  have hnb_eq : numBlocks B targetOut.length = outOff := by omega
                  have hhalt : (emMergeGroup (W := W) (M := M) (B := B) le).step
                      ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                        ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                      .halt () := by
                    dsimp only [emMergeGroup]
                    simp only [hkf, and_self, ↓reduceDIte, show (1 : Fin 5).val = 1 from rfl, hfind,
                      hfull, ↓reduceIte]
                    dsimp only [qsFrames] at hmin
                    rw [hmin, hfk0]; rfl
                  refine ⟨cfg, ?_, fun j hj => hdiskOut j (by omega), fun _ _ => rfl⟩
                  rw [hremReads0, hrw0]; exact EMExecFrom.halt hhalt
                · have hfk_pos : 1 ≤ (cfg.frames ⟨mergeK M B, by omega⟩).length :=
                    List.length_pos_of_ne_nil hfk0
                  have hrw1 : numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                      (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) = 1 := by
                    rw [hkm0, List.length_nil, Nat.add_zero]
                    exact numBlocks_of_pos_lt hfk_pos hltB
                  have hnb_eq : numBlocks B targetOut.length = outOff + 1 := by omega
                  have hblk_eq : cfg.frames ⟨mergeK M B, by omega⟩ =
                      (targetOut.drop (outOff * B)).take B := by
                    have h1 := congrArg (fun l => (l.drop (outOff * B)).take B) hinv
                    rw [List.drop_append, List.length_take, Nat.min_eq_left houtOff_le,
                      List.drop_eq_nil_of_le (by rw [List.length_take, Nat.min_eq_left houtOff_le]),
                      List.nil_append, Nat.sub_self, List.drop_zero,
                      List.take_of_length_le (by omega)] at h1
                    exact h1
                  have hstepW : (emMergeGroup (W := W) (M := M) (B := B) le).step
                      ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                        ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                      .write (outBase.val + gStart + outOff) ⟨mergeK M B, by omega⟩
                        ⟨4, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩,
                          ⟨rBlks, hrBlksW⟩, ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩,
                          ⟨0, NeZero.pos W⟩⟩ := by
                    dsimp only [emMergeGroup]
                    simp only [hkf, and_self, ↓reduceDIte, show (1 : Fin 5).val = 1 from rfl, hfind,
                      hfull, ↓reduceIte]
                    dsimp only [qsFrames] at hmin
                    rw [hmin]
                    have hise : (cfg.frames ⟨mergeK M B, by omega⟩).isEmpty = false := by
                      cases h : cfg.frames ⟨mergeK M B, by omega⟩ with
                      | nil => exact absurd h hfk0
                      | cons _ _ => rfl
                    simp only [hise, Bool.false_eq_true, ↓reduceIte]
                  have hhalt4 : (emMergeGroup (W := W) (M := M) (B := B) le).step
                      ⟨4, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
                        ⟨outOff, houtOffW⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
                      .halt () := by
                    dsimp only [emMergeGroup]
                    simp only [hkf, and_self, ↓reduceDIte, show (4 : Fin 5).val = 4 from rfl]
                  let disk₁ := updateAt cfg.disk (outBase.val + gStart + outOff)
                    (cfg.frames ⟨mergeK M B, by omega⟩)
                  have hexec := EMExecFrom.of_write (disk := cfg.disk) hstepW
                    (EMExecFrom.halt (cfg := ⟨cfg.frames, disk₁⟩) hhalt4)
                  have hio : 1 + 0 = mgRemReads hF6 cfg.frames +
                      numBlocks B ((cfg.frames ⟨mergeK M B, by omega⟩).length +
                        (kMerge le (mgRemRuns hF6 xs cfg.frames)).length) := by omega
                  rw [hio] at hexec
                  refine ⟨⟨cfg.frames, disk₁⟩, hexec, fun j hj => ?_, fun a ha => ?_⟩
                  · by_cases hjeq : j = outOff
                    · subst hjeq; simp only [disk₁, updateAt_self]; exact hblk_eq
                    · have hne : outBase.val + gStart + j ≠ outBase.val + gStart + outOff := by
                        omega
                      simp only [disk₁, updateAt_of_ne _ _ hne]; exact hdiskOut j (by omega)
                  · have hne : a ≠ outBase.val + gStart + outOff := by
                      rcases ha with ha | ha <;> omega
                    simp only [disk₁, updateAt_of_ne _ _ hne]

/-- **Operational `k`-way group merge theorem (`emMergeGroup_run`)**: merges `k = mergeK M B`
aligned runs of `rBlks` blocks covering `[gStart, gStart + gBlks)` at `inBase` into `outBase` in
exact `2 * gBlks` I/Os! -/
theorem emMergeGroup_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (hkW : mergeK M B < W)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {gStart gBlks rBlks : ℕ}
    (hgStartW : gStart < W) (hgBlksW : gBlks < W) (hrBlksW : rBlks < W)
    {xs : List (EMElem W)} (hxsW : xs.length < W)
    (hgEnd : gStart + gBlks ≤ numBlocks B xs.length)
    (hgCover : gBlks ≤ mergeK M B * rBlks)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hsliceIn : DiskSlice cfg.disk B inBase.val xs) :
    let runs := (List.range (mergeK M B)).map fun i =>
      let s := min (gStart + gBlks) (gStart + i * rBlks)
      let e := min (gStart + gBlks) (gStart + (i + 1) * rBlks)
      (xs.drop (s * B)).take ((e - s) * B)
    let out := kMerge le runs
    ∃ cfg',
      (emMergeGroup (W := W) (M := M) (B := B) le).Run
        (inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩)
        cfg () cfg' (2 * gBlks) ∧
      (∀ j < gBlks, cfg'.disk (outBase.val + gStart + j) = (out.drop (j * B)).take B) ∧
      (∀ a, a < outBase.val + gStart ∨ outBase.val + gStart + gBlks ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  have hk_ge2 : 2 ≤ mergeK M B := two_le_mergeK hF6
  have hk_bound : 2 * mergeK M B + 1 ≤ M / B := two_mul_mergeK_add_one_le hF6
  have hkf : 2 * mergeK M B + 1 ≤ M / B ∧ 1 ≤ mergeK M B := ⟨hk_bound, by omega⟩
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  let frames0 : Fin (M / B) → List (EMElem W) := fun slot =>
    if slot.val ≤ mergeK M B then []
    else if slot.val < 2 * mergeK M B + 1 then
      let i := slot.val - (mergeK M B + 1)
      let s := min (gStart + gBlks) (gStart + i * rBlks)
      let e := min (gStart + gBlks) (gStart + (i + 1) * rBlks)
      [mkElem W s (e - s) 0 0]
    else cfg.frames slot
  have hwf0 : (EMConfig.mk frames0 cfg.disk).WellFormed B := by
    refine ⟨fun slot => ?_, hwf.2⟩
    dsimp only [frames0]
    split_ifs
    · simp
    · simp only [List.length_singleton]; exact hB
    · exact hwf.1 slot
  have hstep0 : (emMergeGroup (W := W) (M := M) (B := B) le).step
      ⟨0, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
        ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
      .internal ⟨1, inBase, outBase, ⟨gStart, hgStartW⟩, ⟨gBlks, hgBlksW⟩, ⟨rBlks, hrBlksW⟩,
        ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ frames0 := by
    dsimp only [emMergeGroup]
    simp only [hkf, and_self, ↓reduceDIte, Fin.val_zero]; rfl
  let runs := (List.range (mergeK M B)).map fun i =>
    let s := min (gStart + gBlks) (gStart + i * rBlks)
    let e := min (gStart + gBlks) (gStart + (i + 1) * rBlks)
    (xs.drop (s * B)).take ((e - s) * B)
  have hruns_flat : runs.flatten = (xs.drop (gStart * B)).take (gBlks * B) := by
    dsimp only [runs]
    rw [← List.flatMap_def]
    have htele : ∀ m : ℕ, ((List.range m).flatMap fun i =>
        let s := min (gStart + gBlks) (gStart + i * rBlks)
        let e := min (gStart + gBlks) (gStart + (i + 1) * rBlks)
        (xs.drop (s * B)).take ((e - s) * B)) =
        (xs.drop (gStart * B)).take ((min (gStart + gBlks) (gStart + m * rBlks) - gStart) * B) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
          dsimp only
          set s := min (gStart + gBlks) (gStart + m' * rBlks)
          set e := min (gStart + gBlks) (gStart + (m' + 1) * rBlks)
          have hgs_le_s : gStart ≤ s := le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have hs_le_e : s ≤ e :=
            min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right rBlks (Nat.le_succ m')) _)
          have h1 : (e - gStart) * B = (s - gStart) * B + (e - s) * B := by
            rw [← Nat.add_mul]; congr 1; omega
          have h2 : s * B = gStart * B + (s - gStart) * B := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [h1, h2]
          have hys := List.take_append_drop ((s - gStart) * B)
            ((xs.drop (gStart * B)).take ((s - gStart) * B + (e - s) * B))
          rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
            List.drop_drop, Nat.add_sub_cancel_left] at hys
          simpa only [Nat.add_comm] using hys
    rw [htele (mergeK M B)]
    have hmin : min (gStart + gBlks) (gStart + mergeK M B * rBlks) = gStart + gBlks :=
      min_eq_left (by omega)
    rw [hmin, Nat.add_sub_cancel_left]
  have hout_len : (kMerge le runs).length = ((xs.drop (gStart * B)).take (gBlks * B)).length := by
    rw [(kMerge_perm le runs).length_eq, hruns_flat]
  have hnb_out : numBlocks B (kMerge le runs).length = gBlks := by
    rw [hout_len, List.length_take, List.length_drop]
    exact numBlocks_exact_group hB hgEnd
  have hcur0 : ∀ i : Fin (mergeK M B), ∃ cur rem,
      frames0 ⟨mergeK M B + 1 + i.val, by omega⟩ = [mkElem W cur rem 0 0] ∧
      cur + rem ≤ gStart + gBlks := by
    intro i
    refine ⟨min (gStart + gBlks) (gStart + i.val * rBlks),
      min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) -
        min (gStart + gBlks) (gStart + i.val * rBlks), ?_, ?_⟩
    · dsimp only [frames0]
      have h1 : ¬ (mergeK M B + 1 + i.val ≤ mergeK M B) := by omega
      have h2 : mergeK M B + 1 + i.val < 2 * mergeK M B + 1 := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    · have hle : min (gStart + gBlks) (gStart + i.val * rBlks) ≤
          min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) :=
        min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right rBlks (Nat.le_succ _)) _)
      have hle2 : min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) ≤ gStart + gBlks :=
        min_le_left _ _
      omega
  have hrc0 : ∀ i : Fin (mergeK M B),
      readCursor (frames0 ⟨mergeK M B + 1 + i.val, by omega⟩) =
        (min (gStart + gBlks) (gStart + i.val * rBlks),
         min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) -
           min (gStart + gBlks) (gStart + i.val * rBlks)) := by
    intro i
    dsimp only [frames0]
    have h1 : ¬ (mergeK M B + 1 + i.val ≤ mergeK M B) := by omega
    have h2 : mergeK M B + 1 + i.val < 2 * mergeK M B + 1 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, readCursor, mkElem_f0, mkElem_f1]
    have hsW : min (gStart + gBlks) (gStart + i.val * rBlks) < W := by
      have : min (gStart + gBlks) (gStart + i.val * rBlks) ≤ gStart + gBlks := min_le_left _ _
      omega
    have hrW : min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) -
        min (gStart + gBlks) (gStart + i.val * rBlks) < W := by
      have : min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) ≤ gStart + gBlks := min_le_left _ _
      omega
    simp only [finOfNat_val hsW, finOfNat_val hrW]
  have hremRuns0 : mgRemRuns hF6 xs frames0 = runs := by
    unfold mgRemRuns; dsimp only [runs]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hjk : j < mergeK M B := by simpa using hj1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
      rw [hrc0 ⟨j, hjk⟩]
      have hfi0 : frames0 ⟨j, by omega⟩ = [] := by
        dsimp only [frames0]; simp only [show j ≤ mergeK M B by omega, ↓reduceIte]
      rw [hfi0, List.nil_append]
  have hremReads0 : mgRemReads hF6 frames0 = gBlks := by
    unfold mgRemReads
    have heq : ((List.finRange (mergeK M B)).map fun i =>
        (readCursor (frames0 ⟨mergeK M B + 1 + i.val, by omega⟩)).2) =
        ((List.finRange (mergeK M B)).map fun i =>
          min (gStart + gBlks) (gStart + (i.val + 1) * rBlks) -
            min (gStart + gBlks) (gStart + i.val * rBlks)) := by
      apply List.map_congr_left; intro i _; rw [hrc0 i]
    rw [heq, sum_finRange_telescope,
      min_eq_left (by omega : gStart + gBlks ≤ gStart + mergeK M B * rBlks),
      min_eq_right (Nat.le_add_right gStart gBlks), Nat.add_sub_cancel_left]
  have hfk0 : frames0 ⟨mergeK M B, by omega⟩ = [] := by
    dsimp only [frames0]; simp
  obtain ⟨cfg', hrest, hds', hout'⟩ :=
    emMergeGroup_phase1_run hB hF6 hkW le hgStartW hgBlksW hrBlksW
      hxsW hgEnd hdisj (kMerge le runs) hout_len 0 ⟨frames0, cfg.disk⟩ hwf0 hsliceIn (by simp)
      (by intro j hj; omega) hcur0 (by dsimp only; rw [hfk0, hremRuns0]; simp)
  have hio : mgRemReads hF6 frames0 +
      numBlocks B ((frames0 ⟨mergeK M B, by omega⟩).length +
        (kMerge le (mgRemRuns hF6 xs frames0)).length) = 2 * gBlks := by
    rw [hremReads0, hfk0, hremRuns0, List.length_nil, Nat.zero_add, hnb_out]; omega
  rw [hio] at hrest
  have hexec := EMExecFrom.of_internal hstep0 hwf0.1 hrest
  refine ⟨cfg', hexec, fun j hj => hds' j (by omega), fun a ha => hout' a (by
    rcases ha with ha | ha <;> [left; right] <;> omega)⟩

end Papers.arxiv_2210_13057
