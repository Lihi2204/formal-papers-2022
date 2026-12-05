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

public import Papers.arxiv_2210_13057.EMMonoSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External-Memory Monotone Coloring: Single-Chunk Step (`emMonoColorRec_split_step`)

This module isolates the single-chunk inductive step (`j → j + 1`) for the split branch of
`emMonoColorRec`, factored cleanly into two halves:
- `emMonoColorRec_split_stage12`: compacts bucket `j` via `emCompact` and runs the recursive child
  `emMonoColorRec d'`, producing `childOut` at `childOutBase` and colors for chunk `j`.
- `emMonoColorRec_split_step`: distributes `childOut` into buckets `> j` and `rawOutBase` via
  `emDistributeK`, re-establishing `SplitLoopInv` for `j + 1`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Recursive specification and loop invariant -/

/-- Inductive property for `emMonoColorRec` at depth `d'`. -/
abbrev MonoRecSpec {W M B N : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hNW : N < W)
    (next : Fin N → Option (Fin N)) (d' : ℕ) : Prop :=
  ∀ (lo len arcBase inMsgBase colOutBase outMsgBase scrBase : Fin W)
    (inMsgs : List (EMElem W)) (cfg : EMConfig W (M / B)),
    lo.val + len.val ≤ N →
    numBlocks B len.val ≤ (monoK M B) ^ (d' + 1) →
    arcBase.val + numBlocks B len.val < W →
    colOutBase.val + numBlocks B len.val < W →
    outMsgBase.val + numBlocks B len.val < W →
    scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) < W →
    (colOutBase.val + numBlocks B len.val ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ colOutBase.val) →
    (outMsgBase.val + numBlocks B len.val ≤ colOutBase.val ∨
      colOutBase.val + numBlocks B len.val ≤ outMsgBase.val) →
    (scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ scrBase.val) →
    (scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) ≤ inMsgBase.val ∨
      inMsgBase.val + numBlocks B inMsgs.length ≤ scrBase.val) →
    (scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) ≤ colOutBase.val ∨
      colOutBase.val + numBlocks B len.val ≤ scrBase.val) →
    (scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) ≤ outMsgBase.val ∨
      outMsgBase.val + numBlocks B len.val ≤ scrBase.val) →
    cfg.WellFormed B →
    ∀ (hin : IsExactMsgs W next 0 lo.val lo.val (lo.val + len.val) inMsgs),
    DiskSlice cfg.disk B arcBase.val (arcSlice W next lo.val len.val) →
    DiskSlice cfg.disk B inMsgBase.val inMsgs →
    let inMsgBlks : Fin W := ⟨numBlocks B inMsgs.length, by
      have h1 : inMsgs.length ≤ len.val := by
        have := isExactMsgs_length_le_dst hNW hin; omega
      have h2 := numBlocks_le_self (B := B) (N := inMsgs.length) hB; omega⟩
    ∃ (outMsgs : List (EMElem W)) (cfg' : EMConfig W (M / B)) (io : ℕ)
      (hout_ex : IsExactMsgs W next lo.val (lo.val + len.val) (lo.val + len.val) N outMsgs),
      (emMonoColorRec (W := W) (M := M) (B := B) hF8 d').Run
        ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase)) cfg
        ⟨numBlocks B outMsgs.length, by
          have h1 : outMsgs.length ≤ len.val := by
            have := isExactMsgs_length_le_src hout_ex; omega
          have h2 := numBlocks_le_self (B := B) (N := outMsgs.length) hB; omega⟩
        cfg' io ∧
      io ≤ (16 * min d' (Nat.log (monoK M B) (numBlocks B len.val)) + 4) * numBlocks B len.val ∧
      DiskSlice cfg'.disk B colOutBase.val (colorSlice W next lo.val len.val) ∧
      DiskSlice cfg'.disk B outMsgBase.val outMsgs ∧
      (∀ a,
        (a < colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ a) →
        (a < outMsgBase.val ∨ outMsgBase.val + numBlocks B outMsgs.length ≤ a) →
        (a < scrBase.val ∨
          scrBase.val + monoScrNeed (monoK M B) d' (numBlocks B len.val) ≤ a) →
        cfg'.disk a = cfg.disk a)

/-- Loop invariant after `j` completed chunks in the split branch of `emMonoColorRec (d' + 1)`. -/
structure SplitLoopInv {W M B N : ℕ} [NeZero W] (next : Fin N → Option (Fin N))
    (d' : ℕ) (lo len arcBase colOutBase outMsgBase scrBase : Fin W)
    (cfg : EMConfig W (M / B)) (hc_le : numBlocks ((monoK M B) ^ (d' + 1) * B) len.val ≤ monoK M B)
    (j : ℕ) (bBlks : Fin (monoK M B + 1) → Fin W) (cfgJ : EMConfig W (M / B)) : Prop where
  wf : cfgJ.WellFormed B
  arcs : DiskSlice cfgJ.disk B arcBase.val (arcSlice W next lo.val len.val)
  cols : ∀ i < j,
    DiskSlice cfgJ.disk B (colOutBase.val + i * (monoK M B) ^ (d' + 1))
      (colorSlice W next (lo.val + i * ((monoK M B) ^ (d' + 1) * B))
        (min ((monoK M B) ^ (d' + 1) * B) (len.val - i * ((monoK M B) ^ (d' + 1) * B))))
  lt_slot : ∀ b : Fin (monoK M B + 1), b.val < j →
    (bBlks b).val ≤ (monoK M B) ^ (d' + 1) + numBlocks ((monoK M B) ^ (d' + 1) * B) len.val
  buck : ∀ b : Fin (monoK M B + 1), j ≤ b.val →
    b.val < numBlocks ((monoK M B) ^ (d' + 1) * B) len.val →
    let step := (monoK M B) ^ (d' + 1) * B
    let slotSz := (monoK M B) ^ (d' + 1) + numBlocks step len.val
    IsExactMsgs W next 0 (lo.val + j * step) (lo.val + b.val * step)
      (min (lo.val + len.val) (lo.val + (b.val + 1) * step))
      ((List.range (bBlks b).val).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)) ∧
    (bBlks b).val ≤ ((List.range (bBlks b).val).flatMap
      fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length / B + (j + 1)
  over :
    let step := (monoK M B) ^ (d' + 1) * B
    let c := numBlocks step len.val
    let slotSz := (monoK M B) ^ (d' + 1) + c
    let rawOutBase := scrBase.val + c * slotSz
    IsExactMsgs W next lo.val (lo.val + j * step) (lo.val + len.val) N
      ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le⟩).val).flatMap
        fun t => cfgJ.disk (rawOutBase + t)) ∧
    (bBlks ⟨c, Nat.lt_succ_of_le hc_le⟩).val ≤
      ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le⟩).val).flatMap
        fun t => cfgJ.disk (rawOutBase + t)).length / B + j
  pres : ∀ a,
    (a < colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ a) →
    (a < scrBase.val ∨ scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ a) →
    cfgJ.disk a = cfg.disk a

/-! ### Stages 1 & 2: compact bucket `j` + recursive child call -/

private theorem emMonoColorRec_split_stage12 {W M B N : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hNW : N < W) {next : Fin N → Option (Fin N)}
    {d' : ℕ} (ih : MonoRecSpec hB hF8 hNW next d')
    {lo len arcBase inMsgBase inMsgBlks colOutBase outMsgBase scrBase : Fin W}
    {cfg : EMConfig W (M / B)}
    (hhi : lo.val + len.val ≤ N)
    (sb : SplitBounds (monoK M B) B d' len.val)
    (harcW : arcBase.val + numBlocks B len.val < W)
    (hcolW : colOutBase.val + numBlocks B len.val < W)
    (hscrW : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) < W)
    (hdisj_ca : colOutBase.val + numBlocks B len.val ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ colOutBase.val)
    (hdisj_sa : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ scrBase.val)
    (hdisj_sc : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤
      colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ scrBase.val)
    {j : ℕ} (hj : j < numBlocks ((monoK M B) ^ (d' + 1) * B) len.val)
    {bBlks : Fin (monoK M B + 1) → Fin W} {cfgJ : EMConfig W (M / B)}
    (hinv : SplitLoopInv next d' lo len arcBase colOutBase outMsgBase scrBase cfg sb.c_le_k
      j bBlks cfgJ) :
    let k := monoK M B
    let Q := numBlocks B len.val
    let stepBlks := k ^ (d' + 1)
    let step := stepBlks * B
    let c := numBlocks step len.val
    let slotSz := stepBlks + c
    let compInBase := scrBase.val + c * slotSz + (Q + c)
    let childOutBase := compInBase + stepBlks
    let loJ := lo.val + j * step
    let lenJ := min step (len.val - j * step)
    let QJ := numBlocks B lenJ
    let inp : MonoIn W :=
      ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
    ∃ (childOut : List (EMElem W)) (cfg₂ : EMConfig W (M / B)) (io₁₂ : ℕ),
      IsExactMsgs W next loJ (loJ + lenJ) (loJ + lenJ) N childOut ∧
      io₁₂ ≤ (16 * d' + 6) * QJ + c ∧
      (bBlks ⟨j, Nat.lt_succ_of_le (hj.le.trans sb.c_le_k)⟩).val ≤ slotSz ∧
      cfg₂.WellFormed B ∧
      DiskSlice cfg₂.disk B (colOutBase.val + j * stepBlks) (colorSlice W next loJ lenJ) ∧
      DiskSlice cfg₂.disk B childOutBase childOut ∧
      (∀ a,
        (a < colOutBase.val + j * stepBlks ∨ colOutBase.val + j * stepBlks + QJ ≤ a) →
        (a < compInBase ∨
          scrBase.val + monoScrNeed k (d' + 1) Q ≤ a) →
        cfg₂.disk a = cfgJ.disk a) ∧
      (∀ {outRes cfgEnd ioTail} (hnbW : numBlocks B childOut.length < W),
        (emMonoStage3 (W := W) (M := M) (B := B) hF8 stepBlks).Run
          ((false, inp, ⟨j, Nat.lt_of_lt_of_le hj
            ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks),
            ⟨numBlocks B childOut.length, hnbW⟩) cfg₂ outRes cfgEnd ioTail →
        (emMonoLoopBody hF8 stepBlks (emMonoColorRec hF8 d')).Run
          (false, inp, ⟨j, Nat.lt_of_lt_of_le hj
            ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks)
          cfgJ outRes cfgEnd (io₁₂ + ioTail)) := by
  dsimp only
  let k := monoK M B
  let Q := numBlocks B len.val
  let stepBlks := k ^ (d' + 1)
  let step := stepBlks * B
  let c := numBlocks step len.val
  let slotSz := stepBlks + c
  let rawOutBase := scrBase.val + c * slotSz
  let overSz := Q + c
  let compInBase := rawOutBase + overSz
  let childOutBase := compInBase + stepBlks
  let childScrBase := childOutBase + stepBlks
  have hsb_pos : 1 ≤ stepBlks := sb.sb_pos
  have hstep_pos : 1 ≤ step := sb.step_pos
  have hlen_gt_step : step < len.val := sb.len_gt_step
  have hc_le_k : c ≤ k := sb.c_le_k
  have hc_ge_2 : 2 ≤ c := sb.c_ge_2
  have hcm1_step_lt : (c - 1) * step < len.val := sb.cm1_step_lt
  have hcm1_sb_lt : (c - 1) * stepBlks < Q := sb.cm1_sb_lt
  have hlen_le_cstep : len.val ≤ c * step := sb.len_le_cstep
  have hc_le_sb : c ≤ stepBlks := sb.c_le_sb
  have hcsb_le : c * stepBlks ≤ 2 * Q := sb.csb_le
  have hcc_le : c * c ≤ 2 * Q := sb.cc_le
  have hcslot_le : c * slotSz ≤ 4 * Q := sb.cslot_le
  have hS_eq : monoScrNeed k (d' + 1) Q = 8 * Q + monoScrNeed k d' stepBlks := sb.scr_eq
  have hscrW' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) < W := by rwa [← hS_eq]
  have hdisj_sa' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ arcBase.val ∨
      arcBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
  have hdisj_sc' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ colOutBase.val ∨
      colOutBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
  have hj_lt_c : j < c := hj
  have hinv_buck : ∀ (b : Fin (k + 1)), j ≤ b.val → b.val < c →
      IsExactMsgs W next 0 (lo.val + j * step) (lo.val + b.val * step)
        (min (lo.val + len.val) (lo.val + (b.val + 1) * step))
        ((List.range (bBlks b).val).flatMap
          fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)) ∧
      (bBlks b).val ≤ ((List.range (bBlks b).val).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length / B + (j + 1) :=
    hinv.buck
  have hsb_lt_Q : stepBlks < Q := by
    have : 1 * stepBlks ≤ (c - 1) * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
    omega
  have hmin_c : min k c = c := min_eq_right hc_le_k
  have hlocal_le : childScrBase ≤ scrBase.val + 8 * Q := by omega
  have hcompW : compInBase < W := by omega
  have hcoutW : childOutBase < W := by omega
  have hcscrW : childScrBase < W := by omega
  let compInF : Fin W := ⟨compInBase, hcompW⟩
  let childOutF : Fin W := ⟨childOutBase, hcoutW⟩
  let childScrF : Fin W := ⟨childScrBase, hcscrW⟩
  have hfn_comp : finOfNat W compInBase = compInF := Fin.ext (finOfNat_val hcompW)
  have hfn_cout : finOfNat W childOutBase = childOutF := Fin.ext (finOfNat_val hcoutW)
  have hfn_cscr : finOfNat W childScrBase = childScrF := Fin.ext (finOfNat_val hcscrW)
  let inp : MonoIn W :=
    ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
  let jF : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le (hj.le.trans hc_le_k)⟩
  have hjF_val : jF.val = j := rfl
  have hj_le_k : j ≤ k := by omega
  set loJ := lo.val + j * step
  set lenJ := min step (len.val - j * step)
  set QJ := numBlocks B lenJ
  have hQJ_eq : QJ = if j + 1 < c then stepBlks else Q - j * stepBlks :=
    splitChunk_numBlocks hB sb hj
  have hQJ_le_sb : QJ ≤ stepBlks :=
    (numBlocks_mono (Nat.min_le_left _ _)).trans (le_of_eq (numBlocks_mul_left hB))
  have hjstep_lt_len : j * step < len.val := by
    have : j * step ≤ (c - 1) * step := Nat.mul_le_mul_right step (by omega)
    omega
  have hhiJ_eq : loJ + lenJ = min (lo.val + len.val) (lo.val + (j + 1) * step) := by
    have : (j + 1) * step = j * step + step := by ring
    omega
  -- Stage 1: compact bucket j into compInBase
  set mBaseJ := scrBase.val + j * slotSz
  have hmBaseJW : mBaseJ < W := by
    have : j * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
    omega
  let mBaseJF : Fin W := ⟨mBaseJ, hmBaseJW⟩
  have hfn_mBaseJ : finOfNat W mBaseJ = mBaseJF := Fin.ext (finOfNat_val hmBaseJW)
  have hbj_inv := hinv_buck jF le_rfl hj_lt_c
  rw [hjF_val] at hbj_inv
  obtain ⟨hflatJ_ex, hqJ_le⟩ := hbj_inv
  set flatJ := (List.range (bBlks jF).val).flatMap
    fun t => cfgJ.disk (scrBase.val + j * slotSz + t)
  have hflatJ_len : flatJ.length ≤ lenJ := by
    have := isExactMsgs_length_le_dst hNW hflatJ_ex; omega
  have hflatJ_nb : numBlocks B flatJ.length ≤ QJ := numBlocks_mono hflatJ_len
  have hflatJ_div : flatJ.length / B ≤ QJ := (div_le_numBlocks hB).trans hflatJ_nb
  have hqJ_le_slot : (bBlks jF).val ≤ slotSz := by omega
  have hdisj_comp : compInF.val + numBlocks B flatJ.length ≤ mBaseJF.val ∨
      mBaseJF.val + (bBlks jF).val ≤ compInF.val := Or.inr (by
    have h1 : (j + 1) * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
    have h2 : (j + 1) * slotSz = j * slotSz + slotSz := by ring
    dsimp only [mBaseJF, compInF]; omega)
  obtain ⟨cfg₁, hcomp₁, hds_in₁, hpres₁⟩ :=
    emCompact_run hB (by omega : 3 ≤ M / B) (inBase := mBaseJF) (outBase := compInF)
      (Q := (bBlks jF).val) (bBlks jF).isLt hinv.wf (by omega : flatJ.length < W) hdisj_comp
  have hwf₁ : cfg₁.WellFormed B := hcomp₁.wellFormed hinv.wf
  have hcomp_pres_lo : ∀ a, a < compInBase ∨ compInBase + stepBlks ≤ a →
      cfg₁.disk a = cfgJ.disk a := fun a ha => by
    have hnb_eq : numBlocks B ((List.range (bBlks jF).val).flatMap
        fun t => cfgJ.disk (mBaseJF.val + t)).length = numBlocks B flatJ.length := rfl
    exact hpres₁ a (by
      rw [hnb_eq]; dsimp only [compInF]; rcases ha with h | h <;> [left; right] <;> omega)
  -- Stage 2: call child emMonoColorRec d' on [loJ, loJ + lenJ)
  have hjsb_le_Q : j * stepBlks + QJ ≤ Q := by
    rw [hQJ_eq]; split_ifs with hlt
    · have h1 : (j + 1) * stepBlks ≤ (c - 1) * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
      have h2 : (j + 1) * stepBlks = j * stepBlks + stepBlks := by ring
      omega
    · have hjeq : j = c - 1 := by omega
      rw [hjeq]; omega
  have hloJW : loJ < W := by omega
  have hlenJW : lenJ < W := by omega
  let loJF : Fin W := ⟨loJ, hloJW⟩
  let lenJF : Fin W := ⟨lenJ, hlenJW⟩
  let arcJF : Fin W := ⟨arcBase.val + j * stepBlks, by omega⟩
  let colJF : Fin W := ⟨colOutBase.val + j * stepBlks, by omega⟩
  have hfn_loJ : finOfNat W loJ = loJF := Fin.ext (finOfNat_val hloJW)
  have hfn_lenJ : finOfNat W lenJ = lenJF := Fin.ext (finOfNat_val hlenJW)
  have hfn_arcJ : finOfNat W (arcBase.val + j * stepBlks) = arcJF :=
    Fin.ext (finOfNat_val (by omega))
  have hfn_colJ : finOfNat W (colOutBase.val + j * stepBlks) = colJF :=
    Fin.ext (finOfNat_val (by omega))
  have harcs₁ : DiskSlice cfg₁.disk B arcBase.val (arcSlice W next lo.val len.val) :=
    hinv.arcs.frame_unchanged fun t ht => hcomp_pres_lo _ (by
      rw [arcSlice_length] at ht
      rcases hdisj_sa' with h | h <;> [right; left] <;> omega)
  have harcsJ₁ : DiskSlice cfg₁.disk B arcJF.val (arcSlice W next loJF.val lenJF.val) :=
    diskSlice_arcSlice_chunk hB harcs₁ hjstep_lt_len
  have hSJ_le : monoScrNeed (monoK M B) d' (numBlocks B lenJ) ≤ monoScrNeed k d' stepBlks :=
    monoScrNeed_mono_Q d' hQJ_le_sb
  obtain ⟨childOut, cfg₂, ioC, hcout_ex, hrunC, hioC, hcol₂, hcout₂, hpres₂⟩ :=
    ih loJF lenJF arcJF compInF colJF childOutF childScrF flatJ cfg₁
      (by dsimp only [loJF, lenJF]; omega)
      (by dsimp only [lenJF]; exact hQJ_le_sb)
      (by dsimp only [arcJF, lenJF]; omega)
      (by dsimp only [colJF, lenJF]; omega)
      (by dsimp only [childOutF, lenJF]; omega)
      (by dsimp only [childScrF, lenJF]; omega)
      (by dsimp only [colJF, arcJF, lenJF]
          rcases hdisj_ca with h | h <;> [left; right] <;> omega)
      (by dsimp only [childOutF, colJF, lenJF]
          rcases hdisj_sc' with h | h <;> [left; right] <;> omega)
      (by dsimp only [childScrF, arcJF, lenJF]
          rcases hdisj_sa' with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [childScrF, compInF]; omega))
      (by dsimp only [childScrF, colJF, lenJF]
          rcases hdisj_sc' with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [childScrF, childOutF, lenJF]; omega))
      hwf₁ (by simpa only [loJF, lenJF, loJ, lenJ, hhiJ_eq] using hflatJ_ex) harcsJ₁ hds_in₁
  have hwf₂ : cfg₂.WellFormed B := hrunC.wellFormed hwf₁
  have hioC_le : ioC ≤ (16 * d' + 4) * QJ := by
    dsimp only [lenJF] at hioC
    have hmin : min d' (Nat.log k QJ) ≤ d' := Nat.min_le_left _ _
    exact hioC.trans (Nat.mul_le_mul_right QJ (by omega))
  have hcout_len : childOut.length ≤ lenJ := by
    have := isExactMsgs_length_le_src hcout_ex
    dsimp only [loJF, lenJF] at this; omega
  have hcout_nb : numBlocks B childOut.length ≤ QJ := numBlocks_mono hcout_len
  have hio₁₂ : ((bBlks jF).val + numBlocks B flatJ.length) + ioC ≤ (16 * d' + 6) * QJ + c := by
    have hmul : (16 * d' + 6) * QJ = (16 * d' + 4) * QJ + 2 * QJ := by ring
    omega
  refine ⟨childOut, cfg₂, ((bBlks jF).val + numBlocks B flatJ.length) + ioC, hcout_ex,
    hio₁₂, hqJ_le_slot, hwf₂, hcol₂, hcout₂, fun a ha1 ha2 => ?_, ?_⟩
  · have ha2' : a < compInBase ∨ scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ a := by
      rwa [← hS_eq]
    rw [hpres₂ a
        (by dsimp only [colJF, lenJF]; exact ha1)
        (by dsimp only [childOutF]; rcases ha2' with h | h <;> [left; right] <;> omega)
        (by dsimp only [childScrF, lenJF]; rcases ha2' with h | h <;> [left; right] <;> omega),
      hcomp_pres_lo a (by rcases ha2' with h | h <;> [left; right] <;> omega)]
  · intro outRes cfgEnd ioTail hnbW htail
    have hio_assoc : ((bBlks jF).val + numBlocks B flatJ.length) + ioC + ioTail =
        ((bBlks jF).val + numBlocks B flatJ.length) + (ioC + ioTail) := by omega
    rw [hio_assoc]
    rw [emMonoLoopBody_eq_comp]
    refine EMProg.run_comp hinv.wf ?_ (EMProg.run_comp hwf₁ (EMProg.run_first _ hrunC) htail)
    rw [emMonoStage1_eq_comp]
    rw [← Nat.zero_add ((bBlks jF).val + numBlocks B flatJ.length)]
    refine EMProg.run_comp hinv.wf (EMProg.run_pure _ _ cfgJ) ?_
    let jW : Fin W := ⟨j, Nat.lt_of_lt_of_le hj
      ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩
    have hdisp1 :
        ((if false = true then Sum.inl ((false, inp, jW, bBlks), inp)
        else
          let Q' := numBlocks B len.val
          let c' := min k (numBlocks (stepBlks * B) len.val)
          let slotSz' := stepBlks + c'
          let rawOutBase' := scrBase.val + c' * slotSz'
          let compInBase' := rawOutBase' + (Q' + c')
          let jF' : Fin (k + 1) := ⟨min k jW.val, by omega⟩
          let mBaseJ' := scrBase.val + jW.val * slotSz'
          Sum.inr ((false, inp, jW, bBlks),
            (finOfNat W mBaseJ', bBlks jF', finOfNat W compInBase'))) :
          (MonoLoopSt W k × MonoIn W) ⊕ (MonoLoopSt W k × (Fin W × Fin W × Fin W))) =
        Sum.inr ((false, inp, jW, bBlks), (mBaseJF, bBlks jF, compInF)) := by
      simp only [Bool.false_eq_true, ↓reduceIte, jW]
      change Sum.inr (_, (finOfNat W (scrBase.val + j * (stepBlks + min k c)),
        bBlks ⟨min k j, _⟩,
        finOfNat W (scrBase.val + min k c * (stepBlks + min k c) + (Q + min k c)))) = _
      rw [hmin_c, hfn_mBaseJ, hfn_comp]
      exact congrArg Sum.inr (congrArg (Prod.mk _)
        (congrArg (Prod.mk mBaseJF) (congrArg (fun x => (x, compInF))
          (congrArg bBlks (Fin.ext (min_eq_right hj_le_k))))))
    dsimp only [inp]; rw [hdisp1]
    apply EMProg.run_cond_inr
    rw [← Nat.add_zero ((bBlks jF).val + numBlocks B flatJ.length)]
    refine EMProg.run_comp hinv.wf (EMProg.run_first _ hcomp₁) ?_
    have hchild_eq :
        (((finOfNat W (lo.val + j * step), finOfNat W (min step (len.val - j * step))),
          (finOfNat W (arcBase.val + j * stepBlks),
            finOfNat W (scrBase.val + min k c * (stepBlks + min k c) + (Q + min k c)),
            ⟨numBlocks B flatJ.length, by
              have := numBlocks_le_self (B := B) (N := flatJ.length) hB; omega⟩,
            finOfNat W (colOutBase.val + j * stepBlks),
            finOfNat W (scrBase.val + min k c * (stepBlks + min k c) + (Q + min k c) + stepBlks),
            finOfNat W (scrBase.val + min k c * (stepBlks + min k c) + (Q + min k c) +
              stepBlks + stepBlks))) : MonoIn W) =
        ((loJF, lenJF), (arcJF, compInF, ⟨numBlocks B flatJ.length, by
          have := numBlocks_le_self (B := B) (N := flatJ.length) hB; omega⟩,
          colJF, childOutF, childScrF)) := by
      rw [hmin_c, hfn_loJ, hfn_lenJ, hfn_arcJ, hfn_comp, hfn_colJ, hfn_cout, hfn_cscr]
    rw [← hchild_eq]
    exact EMProg.run_pure _ _ cfg₁

/-! ### Stage 3: distribute `childOut` and re-establish `SplitLoopInv` -/

/-- Single chunk step (`j → j + 1`): compacts bucket `j`, runs child `emMonoColorRec d'`, and
distributes `childOut` into buckets `> j` and `rawOutBase`. -/
theorem emMonoColorRec_split_step {W M B N : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hNW : N < W) {next : Fin N → Option (Fin N)}
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {d' : ℕ} (ih : MonoRecSpec hB hF8 hNW next d')
    {lo len arcBase inMsgBase inMsgBlks colOutBase outMsgBase scrBase : Fin W}
    {cfg : EMConfig W (M / B)}
    (hhi : lo.val + len.val ≤ N)
    (sb : SplitBounds (monoK M B) B d' len.val)
    (harcW : arcBase.val + numBlocks B len.val < W)
    (hcolW : colOutBase.val + numBlocks B len.val < W)
    (hscrW : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) < W)
    (hdisj_ca : colOutBase.val + numBlocks B len.val ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ colOutBase.val)
    (hdisj_sa : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ scrBase.val)
    (hdisj_sc : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤
      colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ scrBase.val)
    {j : ℕ} (hj : j < numBlocks ((monoK M B) ^ (d' + 1) * B) len.val)
    {bBlks : Fin (monoK M B + 1) → Fin W} {cfgJ : EMConfig W (M / B)}
    (hinv : SplitLoopInv next d' lo len arcBase colOutBase outMsgBase scrBase cfg sb.c_le_k
      j bBlks cfgJ) :
    let stepBlks := (monoK M B) ^ (d' + 1)
    let step := stepBlks * B
    let c := numBlocks step len.val
    let slotSz := stepBlks + c
    let rawOutBase := scrBase.val + c * slotSz
    let lenJ := min step (len.val - j * step)
    let QJ := numBlocks B lenJ
    let inp : MonoIn W :=
      ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
    ∃ (bBlks' : Fin (monoK M B + 1) → Fin W) (cfg₃ : EMConfig W (M / B)) (ioStep : ℕ),
      ioStep ≤ (16 * d' + 8) * QJ + (2 * c + 1) ∧
      cfg₃.WellFormed B ∧
      DiskSlice cfg₃.disk B arcBase.val (arcSlice W next lo.val len.val) ∧
      (∀ i < j + 1,
        DiskSlice cfg₃.disk B (colOutBase.val + i * stepBlks)
          (colorSlice W next (lo.val + i * step) (min step (len.val - i * step)))) ∧
      (∀ b : Fin (monoK M B + 1), b.val < j + 1 → (bBlks' b).val ≤ slotSz) ∧
      (∀ b : Fin (monoK M B + 1), j + 1 ≤ b.val → b.val < c →
        IsExactMsgs W next 0 (lo.val + j * step + lenJ) (lo.val + b.val * step)
          (min (lo.val + len.val) (lo.val + (b.val + 1) * step))
          ((List.range (bBlks' b).val).flatMap
            fun t => cfg₃.disk (scrBase.val + b.val * slotSz + t)) ∧
        (bBlks' b).val ≤ ((List.range (bBlks' b).val).flatMap
          fun t => cfg₃.disk (scrBase.val + b.val * slotSz + t)).length / B + (j + 2)) ∧
      (IsExactMsgs W next lo.val (lo.val + j * step + lenJ) (lo.val + len.val) N
          ((List.range (bBlks' ⟨c, Nat.lt_succ_of_le sb.c_le_k⟩).val).flatMap
            fun t => cfg₃.disk (rawOutBase + t)) ∧
        (bBlks' ⟨c, Nat.lt_succ_of_le sb.c_le_k⟩).val ≤
          ((List.range (bBlks' ⟨c, Nat.lt_succ_of_le sb.c_le_k⟩).val).flatMap
            fun t => cfg₃.disk (rawOutBase + t)).length / B + (j + 1)) ∧
      (∀ a,
        (a < colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ a) →
        (a < scrBase.val ∨
          scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ a) →
        cfg₃.disk a = cfg.disk a) ∧
      (∀ {outRes cfgEnd ioTail},
        (emMonoStage3Tail (W := W) (M := M) (B := B) hF8 stepBlks).Run
          ((false, inp, ⟨j, Nat.lt_of_lt_of_le hj
            ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks),
            bBlks') cfg₃ outRes cfgEnd ioTail →
        (emMonoLoopBody hF8 stepBlks (emMonoColorRec hF8 d')).Run
          (false, inp, ⟨j, Nat.lt_of_lt_of_le hj
            ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks)
          cfgJ outRes cfgEnd (ioStep + ioTail)) := by
  dsimp only
  let k := monoK M B
  let Q := numBlocks B len.val
  let stepBlks := k ^ (d' + 1)
  let step := stepBlks * B
  let c := numBlocks step len.val
  let slotSz := stepBlks + c
  let rawOutBase := scrBase.val + c * slotSz
  let overSz := Q + c
  let compInBase := rawOutBase + overSz
  let childOutBase := compInBase + stepBlks
  let loJ := lo.val + j * step
  let lenJ := min step (len.val - j * step)
  let QJ := numBlocks B lenJ
  have hstep_pos : 1 ≤ step := sb.step_pos
  have hlen_gt_step : step < len.val := sb.len_gt_step
  have hc_le_k : c ≤ k := sb.c_le_k
  have hc_ge_2 : 2 ≤ c := sb.c_ge_2
  have hcm1_step_lt : (c - 1) * step < len.val := sb.cm1_step_lt
  have hcm1_sb_lt : (c - 1) * stepBlks < Q := sb.cm1_sb_lt
  have hlen_le_cstep : len.val ≤ c * step := sb.len_le_cstep
  have hc_le_sb : c ≤ stepBlks := sb.c_le_sb
  have hcslot_le : c * slotSz ≤ 4 * Q := sb.cslot_le
  have hS_eq : monoScrNeed k (d' + 1) Q = 8 * Q + monoScrNeed k d' stepBlks := sb.scr_eq
  have hscrW' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) < W := by rwa [← hS_eq]
  have hdisj_sa' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ arcBase.val ∨
      arcBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
  have hdisj_sc' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ colOutBase.val ∨
      colOutBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
  have hj_lt_c : j < c := hj
  have hsb_lt_Q : stepBlks < Q := by
    have : 1 * stepBlks ≤ (c - 1) * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
    omega
  have hmin_c : min k c = c := min_eq_right hc_le_k
  have hhiW : lo.val + len.val < W := by omega
  have hstepW : step < W := by omega
  have hcW : c < W := by have := numBlocks_le_self (B := step) (N := len.val) hstep_pos; omega
  have hslotSzW : slotSz < W := by omega
  have hrawW : rawOutBase < W := by omega
  have hcoutW : childOutBase < W := by omega
  let hiF : Fin W := ⟨lo.val + len.val, hhiW⟩
  let stepF : Fin W := ⟨step, hstepW⟩
  let cF : Fin W := ⟨c, hcW⟩
  let slotSzF : Fin W := ⟨slotSz, hslotSzW⟩
  let rawOutF : Fin W := ⟨rawOutBase, hrawW⟩
  let childOutF : Fin W := ⟨childOutBase, hcoutW⟩
  have hfn_hi : finOfNat W (lo.val + len.val) = hiF := Fin.ext (finOfNat_val hhiW)
  have hfn_step : finOfNat W step = stepF := Fin.ext (finOfNat_val hstepW)
  have hfn_c : finOfNat W c = cF := Fin.ext (finOfNat_val hcW)
  have hfn_slotSz : finOfNat W slotSz = slotSzF := Fin.ext (finOfNat_val hslotSzW)
  have hfn_raw : finOfNat W rawOutBase = rawOutF := Fin.ext (finOfNat_val hrawW)
  have hfn_cout : finOfNat W childOutBase = childOutF := Fin.ext (finOfNat_val hcoutW)
  have hdisj_ov : rawOutF.val + overSz ≤ scrBase.val ∨
      scrBase.val + cF.val * slotSzF.val ≤ rawOutF.val := Or.inr le_rfl
  let inp : MonoIn W :=
    ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
  let jF : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le (hj.le.trans hc_le_k)⟩
  have hinv_buck : ∀ (b : Fin (k + 1)), j ≤ b.val → b.val < c →
      IsExactMsgs W next 0 (lo.val + j * step) (lo.val + b.val * step)
        (min (lo.val + len.val) (lo.val + (b.val + 1) * step))
        ((List.range (bBlks b).val).flatMap
          fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)) ∧
      (bBlks b).val ≤ ((List.range (bBlks b).val).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length / B + (j + 1) :=
    hinv.buck
  have hinv_over :
      IsExactMsgs W next lo.val (lo.val + j * step) (lo.val + len.val) N
        ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
          fun t => cfgJ.disk (rawOutBase + t)) ∧
      (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val ≤
        ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
          fun t => cfgJ.disk (rawOutBase + t)).length / B + j :=
    hinv.over
  have hinv_lt : ∀ b : Fin (k + 1), b.val < j → (bBlks b).val ≤ slotSz := hinv.lt_slot
  have hjstep_lt_len : j * step < len.val := by
    have : j * step ≤ (c - 1) * step := Nat.mul_le_mul_right step (by omega)
    omega
  have hhiJ_eq : loJ + lenJ = min (lo.val + len.val) (lo.val + (j + 1) * step) := by
    have : (j + 1) * step = j * step + step := by ring
    omega
  have hQJ_le_sb : QJ ≤ stepBlks :=
    (numBlocks_mono (Nat.min_le_left _ _)).trans (le_of_eq (numBlocks_mul_left hB))
  have hjsb_le_Q : j * stepBlks + QJ ≤ Q := by
    have hQJ_eq : QJ = if j + 1 < c then stepBlks else Q - j * stepBlks :=
      splitChunk_numBlocks hB sb hj
    rw [hQJ_eq]; split_ifs with hlt
    · have h1 : (j + 1) * stepBlks ≤ (c - 1) * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
      have h2 : (j + 1) * stepBlks = j * stepBlks + stepBlks := by ring
      omega
    · have hjeq : j = c - 1 := by omega
      rw [hjeq]; omega
  obtain ⟨childOut, cfg₂, io₁₂, hcout_ex₀, hio₁₂, hqJ_le_slot, hwf₂, hcol₂, hcout₂, hpres₁₂,
    hpref₁₂⟩ :=
    emMonoColorRec_split_stage12 hB hF8 hNW ih (inMsgBase := inMsgBase) (inMsgBlks := inMsgBlks)
      hhi sb harcW hcolW hscrW hdisj_ca hdisj_sa hdisj_sc hj hinv
  have hcout_ex : IsExactMsgs W next loJ (loJ + lenJ) (loJ + lenJ) N childOut := hcout_ex₀
  have hio₁₂' : io₁₂ ≤ (16 * d' + 6) * QJ + c := hio₁₂
  have hqJ_le_slot' : (bBlks jF).val ≤ slotSz := hqJ_le_slot
  have hpres₁₂' : ∀ a,
      (a < colOutBase.val + j * stepBlks ∨ colOutBase.val + j * stepBlks + QJ ≤ a) →
      (a < compInBase ∨ scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ a) →
      cfg₂.disk a = cfgJ.disk a := fun a ha1 ha2 => hpres₁₂ a ha1 (by rwa [hS_eq])
  have hcout_len : childOut.length ≤ lenJ := by
    have := isExactMsgs_length_le_src hcout_ex; omega
  have hcout_nb : numBlocks B childOut.length ≤ QJ := numBlocks_mono hcout_len
  have hpres₂_low : ∀ a, a < compInBase →
      (a < colOutBase.val ∨ colOutBase.val + Q ≤ a) →
      cfg₂.disk a = cfgJ.disk a := fun a ha hco =>
    hpres₁₂' a (by rcases hco with h | h <;> [left; right] <;> omega) (Or.inl ha)
  have hbuck_same_cfg₂ : ∀ (b : Fin (k + 1)), j ≤ b.val → b.val < c →
      ((List.range (bBlks b).val).flatMap
        fun t => cfg₂.disk (scrBase.val + b.val * slotSz + t)) =
      ((List.range (bBlks b).val).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)) := by
    intro b hb1 hb2
    obtain ⟨hfb_ex, hqb_le⟩ := hinv_buck b hb1 hb2
    have hlenB : ((List.range (bBlks b).val).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length ≤ step := by
      have h1 := isExactMsgs_length_le_dst hNW hfb_ex
      have : (b.val + 1) * step = b.val * step + step := by ring
      omega
    have hqb_slot : (bBlks b).val ≤ slotSz := by
      have hdiv := (div_le_numBlocks (B := B) hB).trans
        ((numBlocks_mono hlenB).trans (le_of_eq (numBlocks_mul_left hB)))
      omega
    apply List.flatMap_congr; intro t ht
    simp only [List.mem_range] at ht
    have h1 : (b.val + 1) * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
    have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
    exact hpres₂_low _ (by omega) (by rcases hdisj_sc' with h | h <;> [left; right] <;> omega)
  have hov_same_cfg₂ :
      ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
        fun t => cfg₂.disk (rawOutBase + t)) =
      ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
        fun t => cfgJ.disk (rawOutBase + t)) := by
    obtain ⟨hfo_ex, hqo_le⟩ := hinv_over
    have hlenO : ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
        fun t => cfgJ.disk (rawOutBase + t)).length ≤ len.val := by
      have := isExactMsgs_length_le_src hfo_ex; omega
    have hqo_ov : (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val ≤ overSz := by
      have hdiv := (div_le_numBlocks (B := B) hB).trans (numBlocks_mono hlenO)
      omega
    apply List.flatMap_congr; intro t ht
    simp only [List.mem_range] at ht
    exact hpres₂_low _ (by omega) (by rcases hdisj_sc' with h | h <;> [left; right] <;> omega)
  have hfit_j : ∀ b : Fin (k + 1), b.val ≤ cF.val →
      let totB := childOut.filter
        (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))
      (bBlks b).val + numBlocks B totB.length ≤
        (if b.val < cF.val then slotSzF.val else overSz) ∧
      (bBlks b).val + numBlocks B totB.length < W := by
    intro b hb; have hb_le : b.val ≤ c := hb
    dsimp only [cF, slotSzF, hiF, stepF] at hb ⊢
    by_cases hbc : b.val < c
    · simp only [hbc, ↓reduceIte]
      by_cases hbj : b.val ≤ j
      · have hex := isExactMsgs_filter_bucket_lt hNW hstep_pos (by omega)
          (by omega : lo.val + len.val ≤ lo.val + c * step) hbc hcout_ex
        have hnil := isExactMsgs_eq_nil_of_empty hex (by
          have : (b.val + 1) * step ≤ (j + 1) * step := Nat.mul_le_mul_right step (by omega)
          omega)
        rw [hnil, List.length_nil, numBlocks_zero, Nat.add_zero]
        rcases lt_or_eq_of_le hbj with hlt | heq
        · have := hinv_lt b hlt; omega
        · have hbf : b = jF := Fin.ext heq; rw [hbf]; omega
      · obtain ⟨hfb_ex, hqb_le⟩ := hinv_buck b (by omega) hbc
        have hex := isExactMsgs_filter_bucket_lt hNW hstep_pos (by omega)
          (by omega : lo.val + len.val ≤ lo.val + c * step) hbc hcout_ex
        have hmax : max (loJ + lenJ) (lo.val + b.val * step) = lo.val + b.val * step := by
          have : (j + 1) * step ≤ b.val * step := Nat.mul_le_mul_right step (by omega)
          omega
        have hmin_hi : min N (min (lo.val + len.val) (lo.val + (b.val + 1) * step)) =
            min (lo.val + len.val) (lo.val + (b.val + 1) * step) := by omega
        rw [hmax, hmin_hi] at hex
        have happ := isExactMsgs_append_src hNW hindeg (Nat.zero_le _) (Nat.le_add_right _ _)
          hfb_ex hex
        have hlen_app := isExactMsgs_length_le_dst hNW happ
        have hstep_b : min (lo.val + len.val) (lo.val + (b.val + 1) * step) -
            (lo.val + b.val * step) ≤ step := by
          have : (b.val + 1) * step = b.val * step + step := by ring
          omega
        have h1 := numBlocks_le_add_one (B := B)
          (N := (childOut.filter (fun e => decide
            (bucketOf lo.val (lo.val + len.val) step c e = b.val))).length) hB
        have hda := div_add_le_div hB ((List.range (bBlks b).val).flatMap
            (fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t))).length
          (childOut.filter (fun e => decide
            (bucketOf lo.val (lo.val + len.val) step c e = b.val))).length
        rw [List.length_append] at hlen_app
        have hdiv_tot : (((List.range (bBlks b).val).flatMap
            (fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t))).length +
          (childOut.filter (fun e => decide
            (bucketOf lo.val (lo.val + len.val) step c e = b.val))).length) / B ≤
            stepBlks := by
          have := Nat.div_le_div_right (c := B) (hlen_app.trans hstep_b)
          rwa [Nat.mul_div_cancel stepBlks hB] at this
        omega
    · simp only [hbc, ↓reduceIte]
      have hbeq : b = ⟨c, Nat.lt_succ_of_le hc_le_k⟩ :=
        Fin.ext (Nat.le_antisymm hb_le (Nat.le_of_not_lt hbc))
      rw [hbeq]; dsimp only
      obtain ⟨hfo_ex, hqo_le⟩ := hinv_over
      have hex := isExactMsgs_filter_bucket_eq hNW hstep_pos (by omega)
        (by omega : lo.val + len.val ≤ lo.val + c * step) hcout_ex
      have hmax : max (loJ + lenJ) (lo.val + len.val) = lo.val + len.val := by omega
      rw [hmax] at hex
      have happ := isExactMsgs_append_src hNW hindeg (Nat.le_add_right lo.val _)
        (Nat.le_add_right _ _) hfo_ex hex
      have hlen_app := isExactMsgs_length_le_src happ
      rw [List.length_append] at hlen_app
      have h1 := numBlocks_le_add_one (B := B)
        (N := (childOut.filter (fun e => decide
          (bucketOf lo.val (lo.val + len.val) step c e = c))).length) hB
      have hda := div_add_le_div hB ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
          (fun t => cfgJ.disk (rawOutBase + t))).length
        (childOut.filter (fun e => decide
          (bucketOf lo.val (lo.val + len.val) step c e = c))).length
      have hlen_le : ((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
          (fun t => cfgJ.disk (rawOutBase + t))).length +
        (childOut.filter (fun e => decide
          (bucketOf lo.val (lo.val + len.val) step c e = c))).length ≤ len.val := by omega
      have hdiv_tot : (((List.range (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
          (fun t => cfgJ.disk (rawOutBase + t))).length +
        (childOut.filter (fun e => decide
          (bucketOf lo.val (lo.val + len.val) step c e = c))).length) / B ≤ Q :=
        (Nat.div_le_div_right hlen_le).trans (div_le_numBlocks hB)
      omega
  obtain ⟨cfg₃, ioD, hdist₃, hioD, hds₃, hpres₃⟩ :=
    emDistributeK_run hB hF8 (inBase := childOutF) (lo := lo) (hi := hiF)
      (stepSz := stepF) (c := cF) (outBase0 := scrBase) (slotSz := slotSzF)
      (outOver := rawOutF) (overSz := overSz) hc_le_k (by omega : childOut.length < W)
      hdisj_ov
      (fun b hb => Or.inl (by
        rw [bucketAddr_eq_ite]
        by_cases hbc : b.val < cF.val
        · simp only [hbc, ↓reduceIte]
          have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
            Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
          have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
          dsimp only [slotSzF, cF, childOutF] at *; omega
        · simp only [hbc, ↓reduceIte]; dsimp only [rawOutF, childOutF]; omega))
      bBlks hfit_j hwf₂ hcout₂
  have hwf₃ : cfg₃.WellFormed B := hdist₃.wellFormed hwf₂
  have hpres₃_out : ∀ a, a < scrBase.val ∨ compInBase ≤ a →
      cfg₃.disk a = cfg₂.disk a := fun a ha =>
    hpres₃ a fun b hb => by
      have hfb := hfit_j b hb
      rw [bucketAddr_eq_ite]
      by_cases hbc : b.val < cF.val
      · simp only [hbc, ↓reduceIte] at hfb ⊢
        have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
          Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
        have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
        dsimp only [slotSzF, cF] at *
        rcases ha with h | h <;> [left; right] <;> omega
      · simp only [hbc, ↓reduceIte] at hfb ⊢
        dsimp only [rawOutF] at *
        rcases ha with h | h <;> [left; right] <;> omega
  let bBlks' : Fin (k + 1) → Fin W := fun b =>
    if hb : b.val ≤ cF.val then
      ⟨(bBlks b).val + numBlocks B (childOut.filter
        (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))).length,
        (hfit_j b hb).2⟩
    else bBlks b
  have hioStep : io₁₂ + ioD ≤ (16 * d' + 8) * QJ + (2 * c + 1) := by
    have h2 : ioD ≤ 2 * QJ + (c + 1) := by dsimp only [cF] at hioD; omega
    have hmul : (16 * d' + 8) * QJ = (16 * d' + 6) * QJ + 2 * QJ := by ring
    omega
  refine ⟨bBlks', cfg₃, io₁₂ + ioD, hioStep, hwf₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- arcs preserved
    refine hinv.arcs.frame_unchanged fun t ht => ?_
    rw [arcSlice_length] at ht
    rw [hpres₃_out _ (by rcases hdisj_sa' with h | h <;> [right; left] <;> omega),
      hpres₁₂' _ (by rcases hdisj_ca with h | h <;> [right; left] <;> omega)
        (by rcases hdisj_sa' with h | h <;> [right; left] <;> omega)]
  · -- colors up to j + 1
    intro i hi_lt
    have hi_c : i < c := by omega
    have hi_sb : i * stepBlks + numBlocks B (min step (len.val - i * step)) ≤ Q := by
      have hsc : numBlocks B (min step (len.val - i * step)) =
          if i + 1 < c then stepBlks else Q - i * stepBlks := splitChunk_numBlocks hB sb hi_c
      rw [hsc]; split_ifs with hlt
      · have h1 : (i + 1) * stepBlks ≤ (c - 1) * stepBlks :=
          Nat.mul_le_mul_right stepBlks (by omega)
        have h2 : (i + 1) * stepBlks = i * stepBlks + stepBlks := by ring
        omega
      · have hieq : i = c - 1 := by omega
        rw [hieq]; omega
    have hcol_pres₃ : ∀ t < numBlocks B (min step (len.val - i * step)),
        cfg₃.disk (colOutBase.val + i * stepBlks + t) =
          cfg₂.disk (colOutBase.val + i * stepBlks + t) := fun t ht =>
      hpres₃_out _ (by rcases hdisj_sc' with h | h <;> [right; left] <;> omega)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hlt | heq
    · refine (hinv.cols i hlt).frame_unchanged fun t ht => ?_
      rw [colorSlice_length] at ht
      change t < numBlocks B (min step (len.val - i * step)) at ht
      rw [hcol_pres₃ t ht]
      have hle_sb : numBlocks B (min step (len.val - i * step)) ≤ stepBlks :=
        (numBlocks_mono (Nat.min_le_left _ _)).trans (le_of_eq (numBlocks_mul_left hB))
      have h1 : (i + 1) * stepBlks ≤ j * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
      have h2 : (i + 1) * stepBlks = i * stepBlks + stepBlks := by ring
      exact hpres₁₂' _ (Or.inl (by omega))
        (by rcases hdisj_sc' with h | h <;> [right; left] <;> omega)
    · subst heq
      exact hcol₂.frame_unchanged fun t ht => by
        rw [colorSlice_length] at ht; exact hcol_pres₃ t ht
  · -- b < j + 1 bounded by slotSz
    intro b hb
    have hbc : b.val ≤ cF.val := by dsimp only [cF]; omega
    have hfb := hfit_j b hbc
    simp only [bBlks', hbc, ↓reduceDIte]
    simp only [cF, show b.val < c by omega, ↓reduceIte, slotSzF] at hfb
    exact hfb.1
  · -- buckets j + 1 ≤ b < c
    intro b hb1 hb2
    have hb2' : b.val < c := hb2
    have hbc : b.val ≤ cF.val := by dsimp only [cF]; omega
    set oldQ := (bBlks b).val
    set piece := childOut.filter
      (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))
    have hbq' : (bBlks' b).val = oldQ + numBlocks B piece.length := by
      simp only [bBlks', hbc, ↓reduceDIte, oldQ, piece]
    have hds_b := hds₃ b hbc
    simp only [bucketAddr_eq_ite, show b.val < cF.val by dsimp [cF]; omega, ↓reduceIte,
      slotSzF] at hds_b
    have hfm := flatMap_range_add_blocks hB cfg₃.disk (scrBase.val + b.val * slotSz)
      oldQ (numBlocks B piece.length) piece hds_b rfl
    have hold_same : ((List.range oldQ).flatMap
          fun t => cfg₃.disk (scrBase.val + b.val * slotSz + t)) =
        ((List.range oldQ).flatMap
          fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)) := by
      rw [← hbuck_same_cfg₂ b (by omega) hb2']
      apply List.flatMap_congr; intro t ht
      simp only [List.mem_range] at ht
      have hfb_cur := hfit_j b hbc
      have hcur_le : oldQ + numBlocks B piece.length ≤ slotSz := by
        simpa only [cF, hb2', ↓reduceIte, slotSzF, oldQ, piece] using hfb_cur.1
      refine hpres₃ _ fun b' hb' => ?_
      by_cases hbeq : b' = b
      · subst hbeq; left
        simp only [bucketAddr_eq_ite, show b'.val < cF.val by dsimp [cF]; omega, ↓reduceIte,
          slotSzF]
        change t < (bBlks b').val at ht; omega
      · have hfb' := hfit_j b' hb'
        by_cases hb'c : b'.val < cF.val
        · simp only [bucketAddr_eq_ite, hb'c, ↓reduceIte, slotSzF, cF] at hfb' ⊢
          rcases lt_or_gt_of_ne (fun h => hbeq (Fin.ext h)) with hlt | hgt
          · right
            have h1 : (b'.val + 1) * slotSz ≤ b.val * slotSz :=
              Nat.mul_le_mul_right slotSz (by omega)
            have h2 : (b'.val + 1) * slotSz = b'.val * slotSz + slotSz := by ring
            omega
          · left
            have h1 : (b.val + 1) * slotSz ≤ b'.val * slotSz :=
              Nat.mul_le_mul_right slotSz (by omega)
            have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
            omega
        · left
          simp only [bucketAddr_eq_ite, hb'c, ↓reduceIte, rawOutF]
          have h1 : (b.val + 1) * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
          have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
          omega
    rw [hbq', hfm, hold_same]
    obtain ⟨hfb_ex, hqb_le⟩ := hinv_buck b (by omega) hb2'
    have hex := isExactMsgs_filter_bucket_lt hNW hstep_pos (by omega)
      (by omega : lo.val + len.val ≤ lo.val + c * step) hb2' hcout_ex
    have hmax : max (loJ + lenJ) (lo.val + b.val * step) = lo.val + b.val * step := by
      have : (j + 1) * step ≤ b.val * step := Nat.mul_le_mul_right step (by omega)
      omega
    have hmin_hi : min N (min (lo.val + len.val) (lo.val + (b.val + 1) * step)) =
        min (lo.val + len.val) (lo.val + (b.val + 1) * step) := by omega
    rw [hmax, hmin_hi] at hex
    refine ⟨isExactMsgs_append_src hNW hindeg (Nat.zero_le _) (Nat.le_add_right _ _)
      hfb_ex hex, ?_⟩
    rw [List.length_append]
    have h1 := numBlocks_le_add_one (B := B) (N := piece.length) hB
    have hda := div_add_le_div hB ((List.range oldQ).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length piece.length
    have hqb_le' : oldQ ≤ ((List.range oldQ).flatMap
        fun t => cfgJ.disk (scrBase.val + b.val * slotSz + t)).length / B + (j + 1) := hqb_le
    omega
  · -- overflow bucket c
    have hc_le : (⟨c, Nat.lt_succ_of_le hc_le_k⟩ : Fin (k + 1)).val ≤ cF.val := le_rfl
    set oldQ := (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val
    set piece := childOut.filter
      (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = c))
    have hbq' : (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val = oldQ + numBlocks B piece.length := by
      simp only [bBlks', hc_le, ↓reduceDIte, oldQ, piece]
    have hds_c := hds₃ ⟨c, Nat.lt_succ_of_le hc_le_k⟩ hc_le
    simp only [bucketAddr_eq_ite, show ¬ (c < cF.val) by dsimp [cF]; omega, ↓reduceIte,
      rawOutF] at hds_c
    have hfm := flatMap_range_add_blocks hB cfg₃.disk rawOutBase oldQ
      (numBlocks B piece.length) piece hds_c rfl
    have hold_same : ((List.range oldQ).flatMap fun t => cfg₃.disk (rawOutBase + t)) =
        ((List.range oldQ).flatMap fun t => cfgJ.disk (rawOutBase + t)) := by
      rw [← hov_same_cfg₂]
      apply List.flatMap_congr; intro t ht
      simp only [List.mem_range] at ht
      refine hpres₃ _ fun b hb => ?_
      have hb_le : b.val ≤ c := hb
      by_cases hbc : b.val < cF.val
      · right
        have hfb := hfit_j b hb
        simp only [bucketAddr_eq_ite, hbc, ↓reduceIte] at hfb ⊢
        have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
          Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
        have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
        dsimp only [slotSzF, cF] at *; omega
      · left
        have hbc' : ¬ (b.val < c) := hbc
        have hbeq : b = ⟨c, Nat.lt_succ_of_le hc_le_k⟩ :=
          Fin.ext (Nat.le_antisymm hb_le (Nat.le_of_not_lt hbc'))
        rw [hbeq]
        simp only [bucketAddr_eq_ite, show ¬ (c < cF.val) by dsimp only [cF]; omega, ↓reduceIte,
          rawOutF]
        change t < (bBlks ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val at ht; omega
    rw [hbq', hfm, hold_same]
    obtain ⟨hfo_ex, hqo_le⟩ := hinv_over
    have hqo_le' : oldQ ≤ ((List.range oldQ).flatMap
        fun t => cfgJ.disk (rawOutBase + t)).length / B + j := hqo_le
    have hex := isExactMsgs_filter_bucket_eq hNW hstep_pos (by omega)
      (by omega : lo.val + len.val ≤ lo.val + c * step) hcout_ex
    have hmax : max (loJ + lenJ) (lo.val + len.val) = lo.val + len.val := by omega
    rw [hmax] at hex
    refine ⟨isExactMsgs_append_src hNW hindeg (Nat.le_add_right lo.val _)
      (Nat.le_add_right _ _) hfo_ex hex, ?_⟩
    rw [List.length_append]
    have h1 := numBlocks_le_add_one (B := B) (N := piece.length) hB
    have hda := div_add_le_div hB ((List.range oldQ).flatMap
        fun t => cfgJ.disk (rawOutBase + t)).length piece.length
    omega
  · -- global preservation
    intro a ha1 ha3
    have ha1' : a < colOutBase.val ∨ colOutBase.val + Q ≤ a := ha1
    have ha3' : a < scrBase.val ∨ scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ a := by
      rwa [← hS_eq]
    rw [hpres₃_out a (by rcases ha3' with h | h <;> [left; right] <;> omega),
      hpres₁₂' a (by rcases ha1' with h | h <;> [left; right] <;> omega)
        (by rcases ha3' with h | h <;> [left; right] <;> omega),
      hinv.pres a ha1 ha3]
  · -- loop body prefix execution
    intro outRes cfgEnd ioTail htail
    have hio_assoc : io₁₂ + ioD + ioTail = io₁₂ + (ioD + ioTail) := by omega
    rw [hio_assoc]
    refine hpref₁₂ (by have := numBlocks_le_self (B := B) (N := childOut.length) hB; omega) ?_
    rw [emMonoStage3_eq_comp]
    rw [← Nat.zero_add (ioD + ioTail)]
    refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
    have hdisp3 :
        ((if false = true then Sum.inl ⟨numBlocks B childOut.length, by
            have := numBlocks_le_self (B := B) (N := childOut.length) hB; omega⟩
        else
          let Q' := numBlocks B len.val
          let c' := min k (numBlocks (stepBlks * B) len.val)
          let slotSz' := stepBlks + c'
          let rawOutBase' := scrBase.val + c' * slotSz'
          let compInBase' := rawOutBase' + (Q' + c')
          let childOutBase' := compInBase' + stepBlks
          Sum.inr ((false, inp, ⟨j, Nat.lt_of_lt_of_le hj
              ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks),
            ((finOfNat W childOutBase',
              ⟨numBlocks B childOut.length, by
                have := numBlocks_le_self (B := B) (N := childOut.length) hB; omega⟩,
              lo, finOfNat W (lo.val + len.val), finOfNat W (stepBlks * B), finOfNat W c'),
              (scrBase, finOfNat W slotSz', finOfNat W rawOutBase'), bBlks))) :
          Fin W ⊕ (MonoLoopSt W k × DistIn W k)) =
        Sum.inr ((false, inp, ⟨j, Nat.lt_of_lt_of_le hj
            ((numBlocks_le_self sb.step_pos).trans len.isLt.le)⟩, bBlks),
          ((childOutF, ⟨numBlocks B childOut.length, by
              have := numBlocks_le_self (B := B) (N := childOut.length) hB; omega⟩,
            lo, hiF, stepF, cF), (scrBase, slotSzF, rawOutF), bBlks)) := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      change Sum.inr (_, ((finOfNat W (scrBase.val + min k c * (stepBlks + min k c) +
          (Q + min k c) + stepBlks), _, lo, finOfNat W (lo.val + len.val), finOfNat W step,
          finOfNat W (min k c)), (scrBase, finOfNat W (stepBlks + min k c),
          finOfNat W (scrBase.val + min k c * (stepBlks + min k c))), bBlks)) = _
      rw [hmin_c, hfn_cout, hfn_hi, hfn_step, hfn_c, hfn_slotSz, hfn_raw]
    dsimp only [inp]; rw [hdisp3]
    apply EMProg.run_cond_inr
    exact EMProg.run_comp hwf₂ (EMProg.run_first _ hdist₃) htail

end Papers.arxiv_2210_13057
