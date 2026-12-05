module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2202_13591.RepM4Row

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Section 5.4: `O(m)`-Space Representation and Algorithm 1 for `ℳ₄` (Lemma 17)

This module completes the formalization of **Lemma 17** (`lem:M4_expression_sub`,
`main.tex:858-986`) and **Algorithm 1** (`alg_M4_enumerate`, `main.tex:967-985`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on `Cslib.WordRAM`.

## Main definitions

- `d4Code`: `Fin 20` Word-RAM subroutine implementing `𝒟₄` (explicit Mode `0` or Algorithm 1
  Mode `1`).
- `d4Program`: compiled standalone `Cslib.WordRAM.Program` for Lemma 17.

## Main results

- `d4Code_exec`: `d4Code` outputs `encodeQuads (d4Quads S)` within `748 * (M4 S).card + 15`
  instructions, preserving `regScr`, `regOutHdr`, and memory outside scratch and output.
- `M4_expression` (**Lemma 17**, `main.tex:858-986`): `O(m)`-word data structure `𝒟₄` (`≤ 66 m + 2`
  words, `≤ 6 m + 1` scratch words) enumerating `ℳ₄(S)` in `O(|ℳ₄(S)|)` time on `Cslib.WordRAM`.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Outer loops of Algorithm 1 (`d4GraphCode`, `d4Mode1Code`, `d4Code`, `d4Program`) -/

private def d4LeftPrepCode : Code .standard 20 := ram[
  d4A ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4EL ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4MaxER ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4Tmp1 ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4AdjEnd ← d4Ptr + d4Tmp1;
  d4Prev ← #0;
  d4Cur ← *regScr
]

private def d4GraphPrepHdrCode : Code .standard 20 := ram[
  d4Rw ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4LRem ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4Tmp1 ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One;
  d4RBase ← d4Ptr;
  d4Ptr ← d4Ptr + d4Tmp1;
  d4Ptr ← d4Ptr + d4Tmp1;
  d4Ptr ← d4Ptr + d4Tmp1
]

private def d4GraphPrepCode : Code .standard 20 := ram[
  ⟪d4GraphPrepHdrCode⟫;
  ⟪d4InitListCode⟫
]

private def d4GraphCode : Code .standard 20 := ram[
  ⟪d4GraphPrepCode⟫;
  while d4Zero < d4LRem do [
    ⟪d4LeftPrepCode⟫;
    ⟪d4RowLoopCode⟫;
    d4Ptr ← d4AdjEnd;
    d4LRem ← d4LRem - d4One
  ]
]

private def d4Mode1HdrCode : Code .standard 20 := ram[
  d4Zero ← #0;
  d4One ← #1;
  d4Ptr ← d4Ptr + d4One;
  d4WRem ← *d4Ptr;
  d4Ptr ← d4Ptr + d4One
]

private def d4Mode1Code : Code .standard 20 := ram[
  ⟪d4Mode1HdrCode⟫;
  while d4Zero < d4WRem do [
    ⟪d4GraphCode⟫;
    d4WRem ← d4WRem - d4One
  ]
]

private def d4ModeHdrCode : Code .standard 20 := ram[
  d4Zero ← #0;
  d4One ← #1;
  d4Tmp1 ← *regIn
]

/-- Word-RAM subroutine for `𝒟₄` (Lemma 17 / Algorithm 1 `alg_M4_enumerate`): dispatches on mode
`0` (`emitExplicitCode`) or mode `1` (`d4Mode1Code`). -/
def d4Code : Code .standard 20 := ram[
  ⟪d4ModeHdrCode⟫;
  if d4Tmp1 = d4Zero then [
    regIn ← regIn + d4One;
    ⟪emitExplicitCode⟫
  ] else [
    ⟪d4Mode1Code⟫
  ]
]

/-- Compiled standalone Word-RAM program for Lemma 17 (`M4_expression`). -/
def d4Program : Program .standard 20 :=
  standaloneProgram d4Code

/-! ### Execution proofs for `d4GraphCode`, `d4Mode1Code`, `d4Code`, and Lemma 17 -/

private theorem list_sum_add_m4 {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_mul_m4 {α : Type*} (l : List α) (k : ℕ) (f : α → ℕ) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem list_sum_const_m4 {α : Type*} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

private theorem le_list_sum_of_mem {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := ih h'; simp; omega

private theorem d4GraphPrepCode_exec {σ w : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)}
    {x : Data 20} {gBase scrBase : ℕ}
    (h0 : x.regs d4Zero = 0) (h1 : x.regs d4One = 1)
    (hptr : x.regs d4Ptr = gBase) (hscr : x.regs regScr = scrBase)
    (hhold : Block.HoldsList gBase (d4GraphBlock S w₀) x.mem)
    (hfitG : Fits w (gBase + 3 + 3 * (m4VRReal S w₀).length))
    (hfitS : Fits w (scrBase + (m4VRReal S w₀).length + 1)) :
    ∃ y, ExecWithin w d4GraphPrepCode x y (6 * (m4VRReal S w₀).length + 15) ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4Ptr = gBase + 3 + 3 * (m4VRReal S w₀).length ∧
      y.regs d4RBase = gBase + 3 ∧
      y.regs d4Rw = rleSize w₀ + 1 ∧
      y.regs d4LRem = (m4VLReal S w₀).length ∧
      y.regs d4WRem = x.regs d4WRem ∧
      y.regs regOut = x.regs regOut ∧ y.regs regScr = scrBase ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      HoldsSList scrBase 0 (List.range (m4VRReal S w₀).length) y.mem ∧
      (∀ addr, addr < scrBase ∨ scrBase + (m4VRReal S w₀).length + 1 ≤ addr →
        y.mem addr = x.mem addr) := by
  set L := m4VLReal S w₀
  set R := m4VRReal S w₀
  have hblk : d4GraphBlock S w₀ =
      [rleSize w₀ + 1, L.length, R.length] ++
        (d4RightFlat S w₀ ++ L.flatMap (d4LeftEntryFlat S w₀)) := by
    rw [d4GraphBlock_eq]; simp [L, R]
  rw [hblk] at hhold
  have hhdr := (Block.holdsList_append_iff.mp hhold).1
  have hm0 : x.mem gBase = rleSize w₀ + 1 := by simpa using hhdr.get 0 (by simp)
  have hm1 : x.mem (gBase + 1) = L.length := by simpa using hhdr.get 1 (by simp)
  have hm2 : x.mem (gBase + 1 + 1) = R.length := by
    have := hhdr.get 2 (by simp); simpa [show gBase + 1 + 1 = gBase + 2 by omega] using this
  have hpref : ∃ s₁, ExecWithin w d4GraphPrepHdrCode x s₁ 10 ∧
      s₁.mem = x.mem ∧
      s₁.regs d4Zero = 0 ∧ s₁.regs d4One = 1 ∧
      s₁.regs d4Ptr = gBase + 3 + 3 * R.length ∧
      s₁.regs d4RBase = gBase + 3 ∧
      s₁.regs d4Rw = rleSize w₀ + 1 ∧
      s₁.regs d4LRem = L.length ∧
      s₁.regs d4Tmp1 = R.length ∧
      s₁.regs d4WRem = x.regs d4WRem ∧
      s₁.regs regOut = x.regs regOut ∧ s₁.regs regScr = scrBase ∧
      s₁.regs regOutHdr = x.regs regOutHdr := by
    apply WP.exists_execWithin
    unfold d4GraphPrepHdrCode
    wram_exec [h0, h1, hptr, hscr, hm0, hm1, hm2]
    refine ⟨rfl, by wram_simp [h0], by wram_simp [h1], by wram_simp; omega, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hscr],
      by wram_simp⟩
  obtain ⟨s₁, hs1_exec, hs1_mem, hs1_0, hs1_1, hs1_ptr, hs1_rb, hs1_rw, hs1_lr, hs1_t1, hs1_wr,
    hs1_out, hs1_scr, hs1_hdr⟩ := hpref
  obtain ⟨y, hy_exec, hy0, hy1, hyptr, hyout, hyscr, hyhdr, hywr, hyrw, hylr, hyrb, hyslist,
    hymem⟩ := d4InitListCode_exec hs1_0 hs1_1 hs1_scr hs1_t1 hfitS
  have hcode : ExecWithin w d4GraphPrepCode x y (10 + (6 * R.length + 5)) := by
    unfold d4GraphPrepCode; exact hs1_exec.seq hy_exec
  exact ⟨y, hcode.mono (by omega), hy0, hy1, by rw [hyptr, hs1_ptr], by rw [hyrb, hs1_rb],
    by rw [hyrw, hs1_rw], by rw [hylr, hs1_lr], by rw [hywr, hs1_wr], by rw [hyout, hs1_out],
    hyscr, by rw [hyhdr, hs1_hdr], hyslist, fun addr had => by rw [hymem addr had, hs1_mem]⟩

private theorem d4LeftPrepCode_exec {σ w : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)}
    {vL : Fin σ × ℕ} {x : Data 20} {lBase scrBase : ℕ}
    (h1 : x.regs d4One = 1) (hptr : x.regs d4Ptr = lBase) (hscr : x.regs regScr = scrBase)
    (hhold : Block.HoldsList lBase (d4LeftEntryFlat S w₀ vL) x.mem)
    (hfitL : Fits w (lBase + 4 + (m4RowAdj S w₀ vL).length)) :
    ∃ y, ExecWithin w d4LeftPrepCode x y 11 ∧
      y.mem = x.mem ∧
      y.regs d4A = vL.1.val ∧ y.regs d4EL = vL.2 ∧
      y.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2) ∧
      y.regs d4Ptr = lBase + 4 ∧
      y.regs d4AdjEnd = lBase + 4 + (m4RowAdj S w₀ vL).length ∧
      y.regs d4Prev = 0 ∧ y.regs d4Cur = x.mem scrBase ∧
      y.regs d4Zero = x.regs d4Zero ∧ y.regs d4One = 1 ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = x.regs d4Rw ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = x.regs d4RBase ∧
      y.regs regOut = x.regs regOut ∧ y.regs regScr = scrBase ∧
      y.regs regOutHdr = x.regs regOutHdr := by
  have hfit0 : Fits w 0 := hfitL.of_le (by omega)
  rw [d4LeftEntryFlat_eq] at hhold
  have hhdr := (Block.holdsList_append_iff.mp hhold).1
  have hm0 : x.mem lBase = vL.1.val := by simpa using hhdr.get 0 (by simp)
  have hm1 : x.mem (lBase + 1) = vL.2 := by simpa using hhdr.get 1 (by simp)
  have hm2 : x.mem (lBase + 1 + 1) = m4MaxER S (w₀.map some) (some vL.1, vL.2) := by
    have := hhdr.get 2 (by simp); simpa [show lBase + 1 + 1 = lBase + 2 by omega] using this
  have hm3 : x.mem (lBase + 1 + 1 + 1) = (m4RowAdj S w₀ vL).length := by
    have := hhdr.get 3 (by simp); simpa [show lBase + 1 + 1 + 1 = lBase + 3 by omega] using this
  apply WP.exists_execWithin
  unfold d4LeftPrepCode
  wram_exec [h1, hptr, hscr, hm0, hm1, hm2, hm3]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [h1],
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hscr],
    by wram_simp⟩

private theorem d4GraphCode_exec {σ w : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)}
    {x : Data 20} {gBase scrBase outCur : ℕ}
    (h0 : x.regs d4Zero = 0) (h1 : x.regs d4One = 1)
    (hptr : x.regs d4Ptr = gBase) (hscr : x.regs regScr = scrBase)
    (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList gBase (d4GraphBlock S w₀) x.mem)
    (hdisjG_scr : gBase + (d4GraphBlock S w₀).length ≤ scrBase)
    (hdisjScr_out : scrBase + (m4VRReal S w₀).length + 1 ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (d4GraphQuads S w₀).length))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w d4GraphCode x y
        (17 + 27 * (m4VLReal S w₀).length + 42 * (m4VRReal S w₀).length +
          28 * ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum +
          46 * (d4GraphQuads S w₀).length) ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4Ptr = gBase + (d4GraphBlock S w₀).length ∧
      y.regs regOut = outCur + 4 * (d4GraphQuads S w₀).length ∧
      y.regs d4WRem = x.regs d4WRem ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d4GraphQuads S w₀)) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + (m4VRReal S w₀).length + 1 ≤ addr) →
        (addr < outCur ∨ outCur + 4 * (d4GraphQuads S w₀).length ≤ addr) →
        y.mem addr = x.mem addr) := by
  set L := m4VLReal S w₀
  set R := m4VRReal S w₀
  set qsG := d4GraphQuads S w₀
  have hL_sort : (L.map Prod.snd).Pairwise (· ≤ ·) := m4VLReal_sorted_exp S w₀
  have hG_len := length_d4GraphBlock S w₀
  have hR_len := length_d4RightFlat S w₀
  have hblk_split : d4GraphBlock S w₀ =
      ([rleSize w₀ + 1, L.length, R.length] ++ d4RightFlat S w₀) ++
        L.flatMap (d4LeftEntryFlat S w₀) := d4GraphBlock_eq S w₀
  rw [hblk_split] at hhold
  have hR_hold : Block.HoldsList (gBase + 3) (d4RightFlat S w₀) x.mem := by
    have h1' := (Block.holdsList_append_iff.mp hhold).1
    simpa [List.length_cons, List.length_nil] using (Block.holdsList_append_iff.mp h1').2
  have hR_def : R.length = (m4VRReal S w₀).length := rfl
  have hL_def : L.length = (m4VLReal S w₀).length := rfl
  have hL_hold : Block.HoldsList (gBase + 3 + 3 * R.length)
      (L.flatMap (d4LeftEntryFlat S w₀)) x.mem := by
    have h2' := (Block.holdsList_append_iff.mp hhold).2
    have hlen : ([rleSize w₀ + 1, L.length, R.length] ++ d4RightFlat S w₀).length =
        3 + 3 * R.length := by simp [hR_len]; omega
    rwa [hlen, ← Nat.add_assoc] at h2'
  have hR_le_G : 3 + 3 * R.length ≤ (d4GraphBlock S w₀).length := by
    rw [hG_len]; omega
  obtain ⟨s₁, hs1_exec, hs1_0, hs1_1, hs1_ptr, hs1_rb, hs1_rw, hs1_lr, hs1_wr, hs1_out, hs1_scr,
      hs1_hdr, hs1_slist, hs1_mem⟩ :=
    d4GraphPrepCode_exec h0 h1 hptr hscr (by rwa [hblk_split])
      (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega))
  let cOf (k : ℕ) : List ℕ :=
    (L.take k).foldl (fun C vL => rowKeep S w₀ vL C) (List.range R.length)
  have hcOf_step : ∀ k (hk : k < L.length),
      cOf (k + 1) = rowKeep S w₀ (L[k]'hk) (cOf k) := by
    intro k hk
    simp only [cOf, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  let I (y : Data 20) : Prop :=
    ∃ k ≤ L.length,
      let C := cOf k
      C.Pairwise (· < ·) ∧ (∀ j ∈ C, j < R.length) ∧
      (∀ vL ∈ L.drop k, ∀ j (hj : j < R.length),
        vL.2 ≤ m4MaxEL S (w₀.map some) ((R[j]'hj).1, some (R[j]'hj).2) → j ∈ C) ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4Rw = rleSize w₀ + 1 ∧ y.regs d4RBase = gBase + 3 ∧
      y.regs d4LRem = L.length - k ∧
      y.regs d4WRem = x.regs d4WRem ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      y.regs d4Ptr = gBase + 3 + 3 * R.length +
        ((L.take k).flatMap (d4LeftEntryFlat S w₀)).length ∧
      y.regs regOut = outCur + 4 * ((L.take k).flatMap (m4RowQuads S w₀)).length ∧
      HoldsSList scrBase 0 C y.mem ∧
      Block.HoldsList outCur (encodeQuads ((L.take k).flatMap (m4RowQuads S w₀))) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + R.length + 1 ≤ addr) →
        (addr < outCur ∨ outCur + 4 * ((L.take k).flatMap (m4RowQuads S w₀)).length ≤ addr) →
        y.mem addr = x.mem addr)
  let Φ (y : Data 20) : ℕ :=
    let k := L.length - y.regs d4LRem
    27 * y.regs d4LRem +
    28 * ((L.drop k).map fun vL => (m4RowAdj S w₀ vL).length).sum +
    36 * (cOf k).length +
    46 * ((L.drop k).flatMap (m4RowQuads S w₀)).length
  have hloop := ExecWithin.loop_potential (w := w) (x := s₁) (cond := .lt d4Zero d4LRem)
    (body := ram[
      ⟪d4LeftPrepCode⟫;
      ⟪d4RowLoopCode⟫;
      d4Ptr ← d4AdjEnd;
      d4LRem ← d4LRem - d4One
    ]) I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨k, hk, -, -, -, hy0, hy1, -, -, hylr, hywr, hyscr, hyhdr, hyptr, hyout,
      -, hyhold, hymem⟩, hnc⟩ := hloop
    have hkeq : k = L.length := by simp only [Cond.holds_lt, hy0, hylr, not_lt] at hnc; omega
    subst hkeq
    have htake : L.take L.length = L := List.take_length
    have hdrop0 : L.drop 0 = L := List.drop_zero
    have hqs_eq : L.flatMap (m4RowQuads S w₀) = qsG := (d4GraphQuads_eq_flatMap S w₀).symm
    have hG_len' : gBase + 3 + 3 * R.length + (L.flatMap (d4LeftEntryFlat S w₀)).length =
        gBase + (d4GraphBlock S w₀).length := by
      simp only [d4GraphBlock_eq, List.length_append, List.length_cons, List.length_nil, hR_len, L,
        R]
      omega
    rw [htake] at hyptr hyout hyhold hymem
    rw [hqs_eq] at hyout hyhold hymem
    rw [hG_len'] at hyptr
    have hΦ1 : Φ s₁ = 27 * L.length +
        28 * (L.map fun vL => (m4RowAdj S w₀ vL).length).sum +
        36 * R.length + 46 * qsG.length := by
      have hs1_lr' : s₁.regs d4LRem = L.length := hs1_lr
      simp only [Φ, hs1_lr', Nat.sub_self, List.drop_zero, cOf, List.take_zero, List.foldl_nil,
        List.length_range, hqs_eq]
    rw [hΦ1] at hy_exec
    have hcode : ExecWithin w d4GraphCode x y
        (17 + 27 * L.length + 42 * R.length +
          28 * (L.map fun vL => (m4RowAdj S w₀ vL).length).sum + 46 * qsG.length) := by
      unfold d4GraphCode; exact (hs1_exec.seq hy_exec).mono (by omega)
    exact ⟨y, hcode, hy0, hy1, hyptr, hyout, hywr, hyscr, hyhdr, hyhold, hymem⟩
  · rintro y ⟨k, hk, hCs, hClt, hCcov, hy0, hy1, hyrw, hyrb, hylr, hywr, hyscr, hyhdr, hyptr,
      hyout, hyslist, hyhold, hymem⟩ hc
    have hklt : k < L.length := by simp only [Cond.holds_lt, hy0, hylr] at hc; omega
    set vL := L[k]'hklt
    have hdrop_eq : L.drop k = vL :: L.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have htake_eq : L.take (k + 1) = L.take k ++ [vL] := List.take_succ_eq_append_getElem hklt
    have hL_split : L = L.take k ++ (vL :: L.drop (k + 1)) := by
      rw [← hdrop_eq, List.take_append_drop]
    set lBase := gBase + 3 + 3 * R.length + ((L.take k).flatMap (d4LeftEntryFlat S w₀)).length
    set em := (L.take k).flatMap (m4RowQuads S w₀)
    have hem_le : em.length + (m4RowQuads S w₀ vL).length ≤ qsG.length := by
      have : qsG = em ++ (m4RowQuads S w₀ vL ++ (L.drop (k + 1)).flatMap (m4RowQuads S w₀)) := by
        rw [show qsG = L.flatMap (m4RowQuads S w₀) from d4GraphQuads_eq_flatMap S w₀]
        conv_lhs => rw [hL_split]
        rw [List.flatMap_append, List.flatMap_cons]
      have := congrArg List.length this
      simp only [List.length_append] at this; omega
    have hL_part_len :
        lBase + (d4LeftEntryFlat S w₀ vL).length ≤ gBase + (d4GraphBlock S w₀).length := by
      have hfm : L.flatMap (d4LeftEntryFlat S w₀) =
          (L.take k).flatMap (d4LeftEntryFlat S w₀) ++
          (d4LeftEntryFlat S w₀ vL ++ (L.drop (k + 1)).flatMap (d4LeftEntryFlat S w₀)) := by
        conv_lhs => rw [hL_split]
        rw [List.flatMap_append, List.flatMap_cons]
      have hlen_fm := congrArg List.length hfm
      simp only [List.length_append] at hlen_fm
      have hblen : (d4GraphBlock S w₀).length =
          3 + 3 * R.length + (L.flatMap (d4LeftEntryFlat S w₀)).length := by
        simp only [d4GraphBlock_eq, List.length_append, List.length_cons, List.length_nil,
          hR_len, L, R]
      omega
    have hflat_len : (d4LeftEntryFlat S w₀ vL).length = 4 + (m4RowAdj S w₀ vL).length := by
      simp [d4LeftEntryFlat_eq]; omega
    have hlEntry_hold_x : Block.HoldsList lBase (d4LeftEntryFlat S w₀ vL) x.mem := by
      have hfm : L.flatMap (d4LeftEntryFlat S w₀) =
          (L.take k).flatMap (d4LeftEntryFlat S w₀) ++
          (d4LeftEntryFlat S w₀ vL ++ (L.drop (k + 1)).flatMap (d4LeftEntryFlat S w₀)) := by
        conv_lhs => rw [hL_split]
        rw [List.flatMap_append, List.flatMap_cons]
      rw [hfm] at hL_hold
      exact (Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hL_hold).2).1
    have hlEntry_hold_y : Block.HoldsList lBase (d4LeftEntryFlat S w₀ vL) y.mem :=
      hlEntry_hold_x.frame fun addr _ ha2 => hymem addr (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨s₂, hs2_exec, hs2_mem, hs2_a, hs2_el, hs2_mer, hs2_ptr, hs2_end, hs2_prev, hs2_cur,
        hs2_0, hs2_1, hs2_wr, hs2_rw, hs2_lr, hs2_rb, hs2_out, hs2_scr, hs2_hdr⟩ :=
      d4LeftPrepCode_exec hy1 hyptr hyscr hlEntry_hold_y (hfitOut.of_le (by omega))
    have hrHold_s2 : Block.HoldsList (gBase + 3) (d4RightFlat S w₀) s₂.mem := by
      rw [hs2_mem]
      exact hR_hold.frame fun addr _ ha2 => hymem addr (Or.inl (by omega)) (Or.inl (by omega))
    have hadjHold_s2 : Block.HoldsList (lBase + 4) (m4RowAdj S w₀ vL) s₂.mem := by
      rw [hs2_mem]
      rw [d4LeftEntryFlat_eq] at hlEntry_hold_y
      simpa [List.length_cons, List.length_nil] using
        (Block.holdsList_append_iff.mp hlEntry_hold_y).2
    have hcov_vL : ∀ j (hj : j < R.length),
        vL.2 ≤ m4MaxEL S (w₀.map some) ((R[j]'hj).1, some (R[j]'hj).2) → j ∈ cOf k :=
      hCcov vL (by rw [hdrop_eq]; exact List.mem_cons_self)
    obtain ⟨s₃, hs3_exec, hs3_out, hs3_0, hs3_1, hs3_wr, hs3_rw, hs3_lr, hs3_rb, hs3_end,
        hs3_scr, hs3_hdr, hs3_slist, hs3_qhold, hs3_mem⟩ :=
      d4RowLoopCode_exec hCs hClt hcov_vL (by rw [hs2_0, hy0]) hs2_1 (by rw [hs2_rw, hyrw])
        (by rw [hs2_rb, hyrb]) hs2_a hs2_el hs2_mer hs2_ptr hs2_end hs2_prev
        (by rw [hs2_cur, hs2_mem]) hs2_scr (by rw [hs2_out, hyout]) hrHold_s2 hadjHold_s2
        (by rw [hs2_mem]; exact hyslist) (by omega) (by omega) (by omega)
        (hfitOut.of_le (by omega)) hfit1
    have htail : ∃ z, ExecWithin w (ram[ d4Ptr ← d4AdjEnd; d4LRem ← d4LRem - d4One ]) s₃ z 2 ∧
        z.mem = s₃.mem ∧
        z.regs d4Ptr = lBase + 4 + (m4RowAdj S w₀ vL).length ∧
        z.regs d4LRem = L.length - (k + 1) ∧
        z.regs regOut = outCur + 4 * em.length + 4 * (m4RowQuads S w₀ vL).length ∧
        z.regs d4Zero = 0 ∧ z.regs d4One = 1 ∧
        z.regs d4WRem = x.regs d4WRem ∧ z.regs d4Rw = rleSize w₀ + 1 ∧
        z.regs d4RBase = gBase + 3 ∧ z.regs regScr = scrBase ∧
        z.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      wram_exec [hs3_1, hs3_end, hs3_lr, hs2_lr, hylr, hs3_0, hs3_out, hs3_wr, hs2_wr, hywr,
        hs3_rw, hs3_rb, hs3_scr, hs3_hdr, hs2_hdr, hyhdr]
      refine ⟨rfl, by wram_simp [hs3_end], by wram_simp [hs3_lr, hs2_lr, hylr]; omega,
        by wram_simp [hs3_out], by wram_simp [hs3_0], by wram_simp [hs3_1],
        by wram_simp [hs3_wr, hs2_wr, hywr], by wram_simp [hs3_rw], by wram_simp [hs3_rb],
        by wram_simp [hs3_scr], by wram_simp [hs3_hdr, hs2_hdr, hyhdr]⟩
    obtain ⟨z, hz_exec, hz_mem, hz_ptr, hz_lr, hz_out, hz0, hz1, hzwr, hzrw, hzrb, hzscr,
      hzhdr⟩ := htail
    have hbody_exec := hs2_exec.seq (hs3_exec.seq hz_exec)
    have hc_next : cOf (k + 1) = rowKeep S w₀ vL (cOf k) := hcOf_step k hklt
    have hcov_next : ∀ vL' ∈ L.drop (k + 1), ∀ j (hj : j < R.length),
        vL'.2 ≤ m4MaxEL S (w₀.map some) ((R[j]'hj).1, some (R[j]'hj).2) → j ∈ cOf (k + 1) := by
      intro vL' hvL' j hj hge
      rw [hc_next]
      have hvL_le : vL.2 ≤ vL'.2 := by
        have hdp : (L.drop k).Pairwise (fun a b => a.2 ≤ b.2) :=
          (List.pairwise_map.mp hL_sort).drop
        rw [hdrop_eq, List.pairwise_cons] at hdp
        exact hdp.1 vL' hvL'
      exact rowKeep_preserves_ge S w₀ vL hcov_vL j hj (le_trans hvL_le hge)
    have hem_def : em.length = ((L.take k).flatMap (m4RowQuads S w₀)).length := rfl
    have hlen_enc : (encodeQuads em).length = 4 * em.length := length_encodeQuads em
    have hptr_eq : z.regs d4Ptr = gBase + 3 + 3 * R.length +
        ((L.take (k + 1)).flatMap (d4LeftEntryFlat S w₀)).length := by
      rw [hz_ptr, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, hflat_len]; omega
    have hout_eq :
        z.regs regOut = outCur + 4 * ((L.take (k + 1)).flatMap (m4RowQuads S w₀)).length := by
      rw [hz_out, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]; omega
    have hhold_next : Block.HoldsList outCur
        (encodeQuads ((L.take (k + 1)).flatMap (m4RowQuads S w₀))) z.mem := by
      rw [hz_mem, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads]
      refine ⟨hyhold.frame fun addr _ ha2 => ?_, hs3_qhold⟩
      rw [hs3_mem addr (Or.inr (by omega)) (Or.inl (by omega)), hs2_mem]
    have hmem_next : ∀ addr, (addr < scrBase ∨ scrBase + R.length + 1 ≤ addr) →
        (addr < outCur ∨ outCur + 4 * ((L.take (k + 1)).flatMap (m4RowQuads S w₀)).length ≤ addr) →
        z.mem addr = x.mem addr := by
      intro addr h1' h2'
      rw [htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append] at h2'
      rw [hz_mem, hs3_mem addr h1' (by omega), hs2_mem]
      exact hymem addr h1' (by omega)
    refine ⟨z, _, hbody_exec, ?_, ?_⟩
    · exact ⟨k + 1, by omega, by rw [hc_next]; exact rowKeep_pairwise S w₀ vL hCs,
        by rw [hc_next]; exact rowKeep_mem_lt S w₀ vL hClt, hcov_next, hz0, hz1, hzrw, hzrb,
        hz_lr, hzwr, hzscr, hzhdr, hptr_eq, hout_eq, by rw [hz_mem, hc_next]; exact hs3_slist,
        hhold_next, hmem_next⟩
    · have hk1_eq : L.length - (L.length - (k + 1)) = k + 1 := by omega
      have hk0_eq : L.length - (L.length - k) = k := by omega
      have hc_le : (rowKeep S w₀ vL (cOf k)).length ≤ (cOf k).length :=
        rowKeep_length_le S w₀ vL (cOf k)
      simp only [Φ, hz_lr, hylr, hk1_eq, hk0_eq, hc_next, hdrop_eq, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.length_append]
      omega
  · refine ⟨0, Nat.zero_le _, List.pairwise_lt_range, fun j hj => List.mem_range.mp hj,
      fun _ _ j hj _ => List.mem_range.mpr hj, hs1_0, hs1_1, hs1_rw, hs1_rb, by simpa using hs1_lr,
      hs1_wr, hs1_scr, hs1_hdr, by simpa using hs1_ptr, by simpa [hout] using hs1_out,
      by simpa [cOf] using hs1_slist,
      by simpa [encodeQuads_nil] using Block.holdsList_nil outCur s₁.mem,
      fun addr h1' _ => hs1_mem addr h1'⟩

private theorem d4Mode1Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {inBase scrBase outCur : ℕ}
    (hlt : rleSize S < (M4 S).card)
    (hin : x.regs regIn = inBase) (hscr : x.regs regScr = scrBase)
    (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d4Payload S) x.mem)
    (hdisjIn_scr : inBase + (d4Payload S).length ≤ scrBase)
    (hdisjScr_out : scrBase + d4ScrWords S ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (M4 S).card))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w d4Mode1Code x y (748 * (M4 S).card + 7) ∧
      y.regs regOut = outCur + 4 * (M4 S).card ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d4Quads S)) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + d4ScrWords S ≤ addr) →
        (addr < outCur ∨ outCur + 4 * (M4 S).card ≤ addr) →
        y.mem addr = x.mem addr) := by
  set W := m4ActiveBridges S
  have hpay : d4Payload S = [1, W.length] ++ W.flatMap (d4GraphBlock S) := by
    rw [d4Payload_eq]; simp [show ¬ ((M4 S).card ≤ rleSize S) by omega, W]
  have hscrW : d4ScrWords S = XVal S + 1 := by
    rw [d4ScrWords_eq]; simp [show ¬ ((M4 S).card ≤ rleSize S) by omega]
  have hlen_qs : (d4Quads S).length = (M4 S).card := (d4Quads_represents S).length_eq_card
  have hqs_eq : W.flatMap (d4GraphQuads S) = d4Quads S := (d4Quads_eq_flatMap S).symm
  have hhold' : Block.HoldsList inBase ([1, W.length] ++ W.flatMap (d4GraphBlock S)) x.mem := by
    rwa [hpay] at hhold
  have hhdr := (Block.holdsList_append_iff.mp hhold').1
  have hbody_hold : Block.HoldsList (inBase + 2) (W.flatMap (d4GraphBlock S)) x.mem := by
    simpa [List.length_cons, List.length_nil] using (Block.holdsList_append_iff.mp hhold').2
  have hm1 : x.mem (inBase + 1) = W.length := by simpa using hhdr.get 1 (by simp)
  have hfit0 : Fits w 0 := hfit1.of_le (by omega)
  have hpref : ∃ s₁, ExecWithin w d4Mode1HdrCode x s₁ 5 ∧
      s₁.mem = x.mem ∧
      s₁.regs d4Zero = 0 ∧ s₁.regs d4One = 1 ∧
      s₁.regs d4Ptr = inBase + 2 ∧ s₁.regs d4WRem = W.length ∧
      s₁.regs regOut = outCur ∧ s₁.regs regScr = scrBase ∧
      s₁.regs regOutHdr = x.regs regOutHdr := by
    apply WP.exists_execWithin
    unfold d4Mode1HdrCode
    wram_exec [hin, hscr, hout, hm1]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hout], by wram_simp [hscr], by wram_simp⟩
  obtain ⟨s₁, hs1_exec, hs1_mem, hs1_0, hs1_1, hs1_ptr, hs1_wr, hs1_out, hs1_scr, hs1_hdr⟩ := hpref
  let graphCost (w₀ : List (Fin σ)) : ℕ :=
    20 + 27 * (m4VLReal S w₀).length + 42 * (m4VRReal S w₀).length +
      28 * ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum +
      46 * (d4GraphQuads S w₀).length
  let I (y : Data 20) : Prop :=
    ∃ k ≤ W.length,
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4WRem = W.length - k ∧
      y.regs d4Ptr = inBase + 2 + ((W.take k).flatMap (d4GraphBlock S)).length ∧
      y.regs regOut = outCur + 4 * ((W.take k).flatMap (d4GraphQuads S)).length ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads ((W.take k).flatMap (d4GraphQuads S))) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + d4ScrWords S ≤ addr) →
        (addr < outCur ∨ outCur + 4 * ((W.take k).flatMap (d4GraphQuads S)).length ≤ addr) →
        y.mem addr = x.mem addr)
  let Φ (y : Data 20) : ℕ :=
    ((W.drop (W.length - y.regs d4WRem)).map graphCost).sum
  have hloop := ExecWithin.loop_potential (w := w) (x := s₁) (cond := .lt d4Zero d4WRem)
    (body := ram[ ⟪d4GraphCode⟫; d4WRem ← d4WRem - d4One ]) I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨k, hk, hy0, -, hywr, -, hyout, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩ := hloop
    have hkeq : k = W.length := by simp only [Cond.holds_lt, hy0, hywr, not_lt] at hnc; omega
    subst hkeq
    rw [List.take_length, hqs_eq] at hyout hyhold hymem
    rw [hlen_qs] at hyout hymem
    have hΦ1 : Φ s₁ ≤ 748 * (M4 S).card := by
      simp only [Φ, hs1_wr, Nat.sub_self, List.drop_zero, graphCost]
      have hmap : (W.map fun w₀ =>
          20 + 27 * (m4VLReal S w₀).length + 42 * (m4VRReal S w₀).length +
            28 * ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum +
            46 * (d4GraphQuads S w₀).length) =
          W.map fun w₀ =>
            (((20 + 27 * (m4VLReal S w₀).length) + 42 * (m4VRReal S w₀).length) +
              28 * ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum) +
            46 * (d4GraphQuads S w₀).length := by rfl
      rw [hmap, list_sum_add_m4, list_sum_add_m4, list_sum_add_m4, list_sum_add_m4,
        list_sum_const_m4, list_sum_mul_m4, list_sum_mul_m4, list_sum_mul_m4, list_sum_mul_m4]
      have hW_le : W.length ≤ XVal S := length_m4ActiveBridges_le S
      have hL_le : (W.map fun w₀ => (m4VLReal S w₀).length).sum ≤ XVal S := sum_m4VLReal_le S
      have hR_le : (W.map fun w₀ => (m4VRReal S w₀).length).sum ≤ XVal S := sum_m4VRReal_le S
      have hA_le : (W.map fun w₀ =>
          ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum).sum ≤ XVal S :=
        sum_m4RowAdj_le S
      have hX_le := XVal_le_six_mul S
      have hQ_eq : (W.map fun w₀ => (d4GraphQuads S w₀).length).sum = (M4 S).card := by
        rw [← List.length_flatMap, hqs_eq, hlen_qs]
      rw [hQ_eq]
      omega
    have hcode : ExecWithin w d4Mode1Code x y (5 + (Φ s₁ + 2)) := by
      unfold d4Mode1Code; exact hs1_exec.seq hy_exec
    exact ⟨y, hcode.mono (by omega), hyout, hyscr, hyhdr, hyhold, hymem⟩
  · rintro y ⟨k, hk, hy0, hy1, hywr, hyptr, hyout, hyscr, hyhdr, hyhold, hymem⟩ hc
    have hklt : k < W.length := by simp only [Cond.holds_lt, hy0, hywr] at hc; omega
    set w₀ := W[k]'hklt
    have hdrop_eq : W.drop k = w₀ :: W.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have htake_eq : W.take (k + 1) = W.take k ++ [w₀] := List.take_succ_eq_append_getElem hklt
    have hW_split : W = W.take k ++ (w₀ :: W.drop (k + 1)) := by
      rw [← hdrop_eq, List.take_append_drop]
    set gBase := inBase + 2 + ((W.take k).flatMap (d4GraphBlock S)).length
    set em := (W.take k).flatMap (d4GraphQuads S)
    have hR_le_X : (m4VRReal S w₀).length ≤ XVal S := by
      have hmem : (m4VRReal S w₀).length ∈ W.map fun u => (m4VRReal S u).length :=
        List.mem_map.mpr ⟨w₀, List.getElem_mem hklt, rfl⟩
      exact (le_list_sum_of_mem hmem).trans (sum_m4VRReal_le S)
    have hem_le : em.length + (d4GraphQuads S w₀).length ≤ (M4 S).card := by
      have hq : d4Quads S =
          em ++ (d4GraphQuads S w₀ ++ (W.drop (k + 1)).flatMap (d4GraphQuads S)) := by
        rw [← hqs_eq]
        conv_lhs => rw [hW_split]
        rw [List.flatMap_append, List.flatMap_cons]
      have := congrArg List.length hq
      simp only [List.length_append, hlen_qs] at this; omega
    have hg_le_pay : gBase + (d4GraphBlock S w₀).length ≤ inBase + (d4Payload S).length := by
      have hfm : W.flatMap (d4GraphBlock S) =
          (W.take k).flatMap (d4GraphBlock S) ++
          (d4GraphBlock S w₀ ++ (W.drop (k + 1)).flatMap (d4GraphBlock S)) := by
        conv_lhs => rw [hW_split]
        rw [List.flatMap_append, List.flatMap_cons]
      have hlen_fm := congrArg List.length hfm
      simp only [List.length_append] at hlen_fm
      have hplen : (d4Payload S).length = 2 + (W.flatMap (d4GraphBlock S)).length := by
        rw [hpay, List.length_append, List.length_cons, List.length_cons, List.length_nil]
      omega
    have hg_hold_x : Block.HoldsList gBase (d4GraphBlock S w₀) x.mem := by
      have hfm : W.flatMap (d4GraphBlock S) =
          (W.take k).flatMap (d4GraphBlock S) ++
          (d4GraphBlock S w₀ ++ (W.drop (k + 1)).flatMap (d4GraphBlock S)) := by
        conv_lhs => rw [hW_split]
        rw [List.flatMap_append, List.flatMap_cons]
      rw [hfm] at hbody_hold
      exact (Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hbody_hold).2).1
    have hg_hold_y : Block.HoldsList gBase (d4GraphBlock S w₀) y.mem :=
      hg_hold_x.frame fun addr _ ha2 => hymem addr (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨s₂, hs2_exec, hs2_0, hs2_1, hs2_ptr, hs2_out, hs2_wr, hs2_scr, hs2_hdr, hs2_qhold,
        hs2_mem⟩ :=
      d4GraphCode_exec hy0 hy1 hyptr hyscr hyout hg_hold_y (by omega) (by omega)
        (hfitOut.of_le (by omega)) hfit1
    have hfitW : Fits w (W.length - k) :=
      hfitOut.of_le (by have hW_le : W.length ≤ XVal S := length_m4ActiveBridges_le S; omega)
    have hdec : ∃ z, ExecWithin w (ram[ d4WRem ← d4WRem - d4One ]) s₂ z 1 ∧
        z.mem = s₂.mem ∧ z.regs d4WRem = W.length - (k + 1) ∧
        z.regs d4Zero = 0 ∧ z.regs d4One = 1 ∧
        z.regs d4Ptr = gBase + (d4GraphBlock S w₀).length ∧
        z.regs regOut = outCur + 4 * em.length + 4 * (d4GraphQuads S w₀).length ∧
        z.regs regScr = scrBase ∧ z.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      wram_exec [hs2_1, hs2_wr, hywr, hs2_0, hs2_ptr, hs2_out, hs2_scr, hs2_hdr, hyhdr]
      refine ⟨rfl, by wram_simp [hs2_wr, hywr]; omega, by wram_simp [hs2_0], by wram_simp [hs2_1],
        by wram_simp [hs2_ptr], by wram_simp [hs2_out], by wram_simp [hs2_scr],
        by wram_simp [hs2_hdr, hyhdr]⟩
    obtain ⟨z, hz_exec, hz_mem, hz_wr, hz0, hz1, hz_ptr, hz_out, hz_scr, hz_hdr⟩ := hdec
    have hem_def : em.length = ((W.take k).flatMap (d4GraphQuads S)).length := rfl
    have hlen_enc : (encodeQuads em).length = 4 * em.length := length_encodeQuads em
    have hptr_next :
        z.regs d4Ptr = inBase + 2 + ((W.take (k + 1)).flatMap (d4GraphBlock S)).length := by
      rw [hz_ptr, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]; omega
    have hout_next :
        z.regs regOut = outCur + 4 * ((W.take (k + 1)).flatMap (d4GraphQuads S)).length := by
      rw [hz_out, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]; omega
    have hhold_next : Block.HoldsList outCur
        (encodeQuads ((W.take (k + 1)).flatMap (d4GraphQuads S))) z.mem := by
      rw [hz_mem, htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads]
      refine ⟨hyhold.frame fun addr _ ha2 => ?_, hs2_qhold⟩
      exact hs2_mem addr (Or.inr (by omega)) (Or.inl (by omega))
    have hmem_next : ∀ addr, (addr < scrBase ∨ scrBase + d4ScrWords S ≤ addr) →
        (addr < outCur ∨ outCur + 4 * ((W.take (k + 1)).flatMap (d4GraphQuads S)).length ≤ addr) →
        z.mem addr = x.mem addr := by
      intro addr h1' h2'
      rw [htake_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append] at h2'
      rw [hz_mem, hs2_mem addr (by omega) (by omega)]
      exact hymem addr h1' (by omega)
    refine ⟨z, _, hs2_exec.seq hz_exec,
      ⟨k + 1, by omega, hz0, hz1, hz_wr, hptr_next, hout_next, hz_scr, hz_hdr, hhold_next,
        hmem_next⟩, ?_⟩
    have hk1_eq : W.length - (W.length - (k + 1)) = k + 1 := by omega
    have hk0_eq : W.length - (W.length - k) = k := by omega
    simp only [Φ, hz_wr, hywr, hk1_eq, hk0_eq, hdrop_eq, List.map_cons, List.sum_cons, graphCost]
    omega
  · refine ⟨0, Nat.zero_le _, hs1_0, hs1_1, by simpa using hs1_wr, by simpa using hs1_ptr,
      by simpa using hs1_out, hs1_scr, hs1_hdr,
      by simpa [encodeQuads_nil] using Block.holdsList_nil outCur s₁.mem,
      fun _ _ _ => by rw [hs1_mem]⟩

/-- Word-RAM specification of `d4Code`: outputs `encodeQuads (d4Quads S)` at `outCur` within
`748 * (M4 S).card + 15` instructions, preserving `regScr`, `regOutHdr`, and memory outside
`[scrBase, scrBase + d4ScrWords S)` and `[outCur, outCur + 4 * (M4 S).card)`. -/
theorem d4Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase scrBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hscr : x.regs regScr = scrBase)
    (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d4Payload S) x.mem)
    (hdisjIn_scr : inBase + (d4Payload S).length ≤ scrBase)
    (hdisjScr_out : scrBase + d4ScrWords S ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (M4 S).card))
    (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w d4Code x y (748 * (M4 S).card + 15) ∧
      y.regs regOut = outCur + 4 * (M4 S).card ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d4Quads S)) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + d4ScrWords S ≤ addr) →
        (addr < outCur ∨ outCur + 4 * (M4 S).card ≤ addr) →
        y.mem addr = x.mem addr) := by
  have hfit1 : Fits w 1 := hfit4.of_le (by omega)
  have hfit0 : Fits w 0 := hfit1.of_le (by omega)
  have hlen_qs : (d4Quads S).length = (M4 S).card := (d4Quads_represents S).length_eq_card
  by_cases hle : (M4 S).card ≤ rleSize S
  · have hpay : d4Payload S = 0 :: encodeExplicitPayload (d4Quads S) := by
      rw [d4Payload_eq]; simp [hle]
    have hhold' : Block.HoldsList inBase (0 :: encodeExplicitPayload (d4Quads S)) x.mem := by
      rwa [hpay] at hhold
    have hm0 : x.mem inBase = 0 := (Block.holdsList_cons_iff.mp hhold').1
    have hrest : Block.HoldsList (inBase + 1) (encodeExplicitPayload (d4Quads S)) x.mem :=
      (Block.holdsList_cons_iff.mp hhold').2
    have hpref : ∃ s₁, ExecWithin w d4ModeHdrCode x s₁ 3 ∧
        s₁.mem = x.mem ∧ s₁.regs d4Zero = 0 ∧ s₁.regs d4One = 1 ∧ s₁.regs d4Tmp1 = 0 ∧
        s₁.regs regIn = inBase ∧ s₁.regs regOut = outCur ∧
        s₁.regs regScr = scrBase ∧ s₁.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      unfold d4ModeHdrCode
      wram_exec [hin, hscr, hout, hm0]
      refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hin],
        by wram_simp [hout], by wram_simp [hscr], by wram_simp⟩
    obtain ⟨s₁, hs1_exec, hs1_mem, hs1_0, hs1_1, hs1_t1, hs1_in, hs1_out, hs1_scr, hs1_hdr⟩ := hpref
    have hpay_len : (d4Payload S).length = 2 + 4 * (d4Quads S).length := by
      rw [hpay, List.length_cons, length_encodeExplicitPayload]; omega
    have hfitIn1 : Fits w (inBase + 1) := hfitOut.of_le (by omega)
    have hstep : ∃ s₂, ExecWithin w (ram[ regIn ← regIn + d4One ]) s₁ s₂ 1 ∧
        s₂.mem = x.mem ∧ s₂.regs regIn = inBase + 1 ∧ s₂.regs regOut = outCur ∧
        s₂.regs regScr = scrBase ∧ s₂.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      wram_exec [hs1_1, hs1_in, hs1_out, hs1_scr, hs1_hdr]
      exact ⟨hs1_mem, by wram_simp, by wram_simp [hs1_out], by wram_simp [hs1_scr],
        by wram_simp [hs1_hdr]⟩
    obtain ⟨s₂, hs2_exec, hs2_mem, hs2_in, hs2_out, hs2_scr, hs2_hdr⟩ := hstep
    obtain ⟨y, hy_exec, hyout, hyscr, hyhdr, hyhold, hymem⟩ :=
      emitExplicitCode_exec hs2_in hs2_out (by rw [hs2_mem]; exact hrest) (by omega)
        (by rw [hlen_qs]; exact hfitOut) hfit4
    rw [hlen_qs] at hy_exec hyout hymem
    have hcond : (Cond.eq d4Tmp1 d4Zero).Holds s₁ := by simp only [Cond.holds_eq, hs1_t1, hs1_0]
    have hcode : ExecWithin w d4Code x y (748 * (M4 S).card + 15) := by
      unfold d4Code
      exact (hs1_exec.seq (ExecWithin.branch_pos hcond (hs2_exec.seq hy_exec))).mono (by omega)
    exact ⟨y, hcode, hyout, by rw [hyscr, hs2_scr], by rw [hyhdr, hs2_hdr], hyhold,
      fun addr _ h2' => by rw [hymem addr h2', hs2_mem]⟩
  · have hlt : rleSize S < (M4 S).card := by omega
    have hpay : d4Payload S =
        [1, (m4ActiveBridges S).length] ++ (m4ActiveBridges S).flatMap (d4GraphBlock S) := by
      rw [d4Payload_eq]; simp [hle]
    have hm0 : x.mem inBase = 1 := by
      have h' : Block.HoldsList inBase (1 :: (m4ActiveBridges S).length ::
          (m4ActiveBridges S).flatMap (d4GraphBlock S)) x.mem := by rwa [hpay] at hhold
      exact (Block.holdsList_cons_iff.mp h').1
    have hpref : ∃ s₁, ExecWithin w d4ModeHdrCode x s₁ 3 ∧
        s₁.mem = x.mem ∧ s₁.regs d4Zero = 0 ∧ s₁.regs d4One = 1 ∧ s₁.regs d4Tmp1 = 1 ∧
        s₁.regs regIn = inBase ∧ s₁.regs regOut = outCur ∧
        s₁.regs regScr = scrBase ∧ s₁.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      unfold d4ModeHdrCode
      wram_exec [hin, hscr, hout, hm0]
      refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hin],
        by wram_simp [hout], by wram_simp [hscr], by wram_simp⟩
    obtain ⟨s₁, hs1_exec, hs1_mem, hs1_0, hs1_1, hs1_t1, hs1_in, hs1_out, hs1_scr, hs1_hdr⟩ := hpref
    obtain ⟨y, hy_exec, hyout, hyscr, hyhdr, hyhold, hymem⟩ :=
      d4Mode1Code_exec hlt hs1_in hs1_scr hs1_out (by rw [hs1_mem]; exact hhold)
        hdisjIn_scr hdisjScr_out hfitOut hfit1
    have hnc : ¬ (Cond.eq d4Tmp1 d4Zero).Holds s₁ := by
      simp only [Cond.holds_eq, hs1_t1, hs1_0]; omega
    have hcode : ExecWithin w d4Code x y (748 * (M4 S).card + 15) := by
      unfold d4Code; exact (hs1_exec.seq (ExecWithin.branch_neg hnc hy_exec)).mono (by omega)
    exact ⟨y, hcode, hyout, hyscr, by rw [hyhdr, hs1_hdr], hyhold,
      fun addr h1' h2' => by rw [hymem addr h1' h2', hs1_mem]⟩

/-- **Lemma 17** (`lem:M4_expression_sub`, `main.tex:858-986`): for any string `S` of RLE size
`m = rleSize S`, the data structure `d4Payload S` occupies `≤ 66 * m + 2` words (using
`≤ 6 * m + 1` scratch words), `d4Quads S` faithfully represents `ℳ₄(S)` (with each quadruple
decodable in `O(R(w))` time via Lemma 13), and `d4Program` enumerates `encodeQuads (d4Quads S)`
on `Cslib.WordRAM` within `748 * |ℳ₄(S)| + 28` instructions. -/
theorem M4_expression {σ w : ℕ} (S : List (Fin σ))
    (hfit : Fits w (2 + (d4Payload S).length + d4ScrWords S + 1 + 4 * (M4 S).card))
    (hfit4 : Fits w 4) :
    (d4Payload S).length ≤ 66 * rleSize S + 2 ∧
    d4ScrWords S ≤ 6 * rleSize S + 1 ∧
    RepresentsMawSet S (M4 S) (d4Quads S) ∧
    ∃ n, ExecutesList w d4Program (.init (d4ScrWords S :: d4Payload S))
        (encodeQuads (d4Quads S)) n ∧ n ≤ 748 * (M4 S).card + 28 := by
  refine ⟨length_d4Payload_le S, d4ScrWords_le S, d4Quads_represents S, ?_⟩
  have hlen : (encodeQuads (d4Quads S)).length = 4 * (M4 S).card := by
    rw [length_encodeQuads, (d4Quads_represents S).length_eq_card]
  have hrun := standaloneProgram_executesList (body := d4Code) (scrWords := d4ScrWords S)
    (payload := d4Payload S) (outWords := encodeQuads (d4Quads S))
    (T := 748 * (M4 S).card + 15)
    (by rw [hlen]; exact hfit) (hfit4.of_le (by omega))
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy, hyout, -, hyhdr, hyhold, -⟩ :=
        d4Code_exec hin hscr hout hpay le_rfl (by omega) hfit hfit4
      exact ⟨y, hy, by rw [hlen]; exact hyout, by rw [hyhdr, hhdr], hyhold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

end Papers.arxiv_2202_13591
