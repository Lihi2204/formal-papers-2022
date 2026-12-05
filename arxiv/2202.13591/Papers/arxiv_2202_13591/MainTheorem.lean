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
public import Papers.arxiv_2202_13591.RepM1M5
public import Papers.arxiv_2202_13591.RepM2
public import Papers.arxiv_2202_13591.RepM3
public import Papers.arxiv_2202_13591.RepM4
public import Papers.arxiv_2202_13591.UpperBoundsSimple

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Section 5: Combined `O(m)`-Space Representation of `MAW(S)` (Theorem 1)

This module combines the five type-specific representations `𝒟₁, …, 𝒟₅` (Lemmas 14–19) and the
constant-space quadruple decoder (Lemma 13) to prove **Theorem 1** (`theo:representation`,
`main.tex:651-653`) of Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on `Cslib.WordRAM`,
together with a concrete joint non-vacuity witness on Example 1 (`example1String`) where all five
MAW types `ℳ₁, …, ℳ₅` are simultaneously nonempty.

## Main definitions

- `mawQuads`: concatenated quadruple list `d1Quads S ++ d2Quads S ++ d3Quads S ++ d4Quads S ++
  d5Quads S` representing `MAW(S)`.
- `mawPayload`: `O(m)`-word combined payload (`≤ 90 m + 14` words) storing a 5-word offset header
  followed by `d1Payload S, …, d5Payload S`.
- `mawScrWords`: `O(m)`-word working scratch allocation (`d4ScrWords S + 1 ≤ 6 m + 2` words).
- `mawCode`, `mawProgram`: `Fin 20` Word-RAM subroutine and compiled standalone `WordRAM.Program`
  enumerating `MAW(S)` in `O(|MAW(S)|)` instructions.

## Main results

- `mawQuads_represents`: `mawQuads S` faithfully represents `mawSet S`.
- `length_mawPayload_le`: `(mawPayload S).length ≤ 90 * rleSize S + 14`.
- `mawScrWords_le`: `mawScrWords S ≤ 6 * rleSize S + 2`.
- `theo_representation` (**Theorem 1**, `main.tex:651-653`): for any nonempty alphabet `Fin σ`
  (`1 ≤ σ`) and string `S : List (Fin σ)` of RLE size `m = rleSize S`, `mawPayload S` occupies
  `O(m)` words (`≤ 90 m + 14` payload + `≤ 6 m + 2` scratch), `mawProgram` enumerates all MAWs as
  `O(1)`-space quadruples in `O(|MAW(S)|)` (`≤ 865 * |MAW(S)|`) Word-RAM instructions, and every
  emitted quadruple decodes to the RLE of its MAW `w` in `O(R(w))` (`≤ 20 * R(w) + 60`) Word-RAM
  instructions via `retrieveRLEProgram`.
- `theo_representation_nonvacuity_example1`: concrete `w = 32` witness on `example1String`
  simultaneously inhabiting all five MAW types and every hypothesis of `theo_representation`.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Combined quadruple list, `O(m)`-word payload, and scratch allocation -/

/-- Combined list of `O(1)`-space quadruples representing `MAW(S) = ℳ₁ ∪ ℳ₂ ∪ ℳ₃ ∪ ℳ₄ ∪ ℳ₅`. -/
noncomputable def mawQuads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  d1Quads S ++ d2Quads S ++ d3Quads S ++ d4Quads S ++ d5Quads S

/-- `mawQuads S` faithfully represents `mawSet S`. -/
theorem mawQuads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (mawSet S) (mawQuads S) := by
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := maw_partition_pairwise_disjoint S
  have h12 := (d1Quads_represents S).append d12 (d2Quads_represents S)
  have h123 := h12.append (Finset.disjoint_union_left.mpr ⟨d13, d23⟩) (d3Quads_represents S)
  have h1234 := h123.append
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩)
    (d4Quads_represents S)
  have h12345 := h1234.append
    (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d15, d25⟩, d35⟩, d45⟩)
    (d5Quads_represents S)
  rw [maw_partition_union S] at h12345
  exact h12345

/-- Combined `O(m)`-word data structure for `MAW(S)` (Theorem 1): a 5-word relative offset header
followed by the five payloads `d1Payload S, …, d5Payload S`. -/
noncomputable def mawPayload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  let p1 := d1Payload S
  let p2 := d2Payload S
  let p3 := d3Payload S
  let p4 := d4Payload S
  let p5 := d5Payload S
  [5, 5 + p1.length, 5 + p1.length + p2.length,
    5 + p1.length + p2.length + p3.length,
    5 + p1.length + p2.length + p3.length + p4.length] ++
    p1 ++ p2 ++ p3 ++ p4 ++ p5

/-- Working scratch allocation for `mawProgram`: 1 word to save `inBase` plus `d4ScrWords S`. -/
def mawScrWords {σ : ℕ} (S : List (Fin σ)) : ℕ :=
  d4ScrWords S + 1

/-- Space bound for Theorem 1: `mawPayload S` occupies at most `90 * m + 14` words. -/
theorem length_mawPayload_le {σ : ℕ} (S : List (Fin σ)) :
    (mawPayload S).length ≤ 90 * rleSize S + 14 := by
  simp only [mawPayload, List.length_append, List.length_cons, List.length_nil]
  have h1 := length_d1Payload_le S
  have h2 := length_d2Payload_le S
  have h3 := length_d3Payload_le S
  have h4 := length_d4Payload_le S
  have h5 := length_d5Payload_le S
  omega

/-- Working scratch-space bound for Theorem 1: `mawScrWords S ≤ 6 * m + 2` words. -/
theorem mawScrWords_le {σ : ℕ} (S : List (Fin σ)) :
    mawScrWords S ≤ 6 * rleSize S + 2 := by
  have := d4ScrWords_le S
  simp only [mawScrWords]
  omega

/-! ### Combined `Fin 20` Word-RAM enumeration program `mawCode` / `mawProgram` -/

private abbrev mTmp1 : Fin 20 := ⟨4, by omega⟩
private abbrev mTmp2 : Fin 20 := ⟨5, by omega⟩
private abbrev mOne : Fin 20 := ⟨6, by omega⟩

private def mawSaveAndLoad1 : Code .standard 20 := ram[
  *regScr ← regIn;
  mTmp1 ← *regIn;
  regIn ← regIn + mTmp1
]

private def mawLoadK (k : ℕ) : Code .standard 20 := ram[
  mTmp1 ← *regScr;
  mTmp2 ← #k;
  mTmp2 ← mTmp1 + mTmp2;
  mTmp2 ← *mTmp2;
  regIn ← mTmp1 + mTmp2
]

private def mawIncScr : Code .standard 20 := ram[
  mOne ← #1;
  regScr ← regScr + mOne
]

private def mawDecScr : Code .standard 20 := ram[
  mOne ← #1;
  regScr ← regScr - mOne
]

private def mawStage123Code : Code .standard 20 := ram[
  ⟪mawSaveAndLoad1⟫;
  ⟪d1Code⟫;
  ⟪mawLoadK 1⟫;
  ⟪d2Code⟫;
  ⟪mawLoadK 2⟫;
  ⟪d3Code⟫
]

/-- Combined `Fin 20` Word-RAM subroutine for Theorem 1 (`theo:representation`): dispatches
`d1Code, d2Code, d3Code, d4Code, d5Code` sequentially into the output buffer `regOut`. -/
def mawCode : Code .standard 20 := ram[
  ⟪mawStage123Code⟫;
  ⟪mawLoadK 3⟫;
  ⟪mawIncScr⟫;
  ⟪d4Code⟫;
  ⟪mawDecScr⟫;
  ⟪mawLoadK 4⟫;
  ⟪d5Code⟫
]

/-- Compiled standalone Word-RAM program for **Theorem 1** (`theo:representation`). -/
def mawProgram : Program .standard 20 :=
  standaloneProgram mawCode

private theorem mawSaveAndLoad1_exec {w : ℕ} {x : Data 20} {inBase scrBase outCur off : ℕ}
    (hin : x.regs regIn = inBase) (hscr : x.regs regScr = scrBase) (hout : x.regs regOut = outCur)
    (hmem_off : x.mem inBase = off) (hne : inBase ≠ scrBase) (hfit : Fits w (inBase + off)) :
    ∃ s₁, ExecWithin w mawSaveAndLoad1 x s₁ 3 ∧
      s₁.regs regIn = inBase + off ∧ s₁.regs regOut = outCur ∧
      s₁.regs regScr = scrBase ∧ s₁.regs regOutHdr = x.regs regOutHdr ∧
      s₁.mem scrBase = inBase ∧
      (∀ addr, addr ≠ scrBase → s₁.mem addr = x.mem addr) := by
  apply WP.exists_execWithin
  unfold mawSaveAndLoad1
  wram_exec [hin, hscr, hout, hmem_off]
  refine ⟨by wram_simp, by wram_simp [hout], by wram_simp [hscr], by wram_simp,
    by wram_simp, fun addr hne' => by wram_simp⟩

private theorem mawLoadK_exec {w : ℕ} {x : Data 20} {k inBase scrBase off : ℕ}
    (hscr : x.regs regScr = scrBase)
    (hmem_scr : x.mem scrBase = inBase)
    (hmem_off : x.mem (inBase + k) = off)
    (hfitK : Fits w k) (hfitAddr : Fits w (inBase + k)) (hfitRes : Fits w (inBase + off)) :
    ∃ y, ExecWithin w (mawLoadK k) x y 5 ∧
      y.mem = x.mem ∧
      y.regs regIn = inBase + off ∧
      y.regs regOut = x.regs regOut ∧
      y.regs regScr = scrBase ∧
      y.regs regOutHdr = x.regs regOutHdr := by
  apply WP.exists_execWithin
  unfold mawLoadK
  wram_exec [hscr, hmem_scr, hmem_off]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [hscr], by wram_simp⟩

private theorem mawIncScr_exec {w : ℕ} {x : Data 20} {scrBase : ℕ}
    (hscr : x.regs regScr = scrBase) (hfit1 : Fits w 1) (hfitS : Fits w (scrBase + 1)) :
    ∃ y, ExecWithin w mawIncScr x y 2 ∧
      y.mem = x.mem ∧ y.regs regIn = x.regs regIn ∧ y.regs regOut = x.regs regOut ∧
      y.regs regScr = scrBase + 1 ∧ y.regs regOutHdr = x.regs regOutHdr := by
  apply WP.exists_execWithin
  unfold mawIncScr
  wram_exec [hscr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private theorem mawDecScr_exec {w : ℕ} {x : Data 20} {scrBase : ℕ}
    (hscr : x.regs regScr = scrBase + 1) (hfit1 : Fits w 1) (hfitS : Fits w scrBase) :
    ∃ y, ExecWithin w mawDecScr x y 2 ∧
      y.mem = x.mem ∧ y.regs regOut = x.regs regOut ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr := by
  apply WP.exists_execWithin
  unfold mawDecScr
  wram_exec [hscr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp⟩

private theorem mawStage123_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {inBase scrBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hscr : x.regs regScr = scrBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (mawPayload S) x.mem)
    (hdisjIn_scr : inBase + (mawPayload S).length ≤ scrBase)
    (hdisjScr_out : scrBase + mawScrWords S ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (mawSet S).card))
    (hfitSig : Fits w σ) (hfit4 : Fits w 4) :
    ∃ s₆, ExecWithin w mawStage123Code x s₆
        (3 + (26 * σ + 12) + 5 + (170 * (M2 S).card + 20) + 5 + (125 * (M3 S).card + 20)) ∧
      s₆.regs regOut = outCur + 4 * σ + 4 * (M2 S).card + 4 * (M3 S).card ∧
      s₆.regs regScr = scrBase ∧ s₆.regs regOutHdr = x.regs regOutHdr ∧
      s₆.mem scrBase = inBase ∧
      (∀ addr, addr < scrBase → s₆.mem addr = x.mem addr) ∧
      Block.HoldsList outCur (encodeQuads (d1Quads S ++ d2Quads S ++ d3Quads S)) s₆.mem := by
  have hplen : (mawPayload S).length =
      5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
        (d4Payload S).length + (d5Payload S).length := by
    simp only [mawPayload, List.length_append, List.length_cons, List.length_nil]
  have hscr_def : mawScrWords S = d4ScrWords S + 1 := rfl
  have hcard_sum := card_mawSet_eq_sum S
  have hcard1 : (M1 S).card = σ := by simpa using card_M1_eq S
  have hsplit : mawPayload S =
      [5, 5 + (d1Payload S).length, 5 + (d1Payload S).length + (d2Payload S).length,
        5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length,
        5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
          (d4Payload S).length] ++
      (d1Payload S ++ (d2Payload S ++ (d3Payload S ++ (d4Payload S ++ d5Payload S)))) := by
    simp [mawPayload, List.append_assoc]
  rw [hsplit] at hhold
  obtain ⟨hhdr, hrest1⟩ := Block.holdsList_append_iff.mp hhold
  simp only [List.length_cons, List.length_nil] at hrest1
  obtain ⟨hp1_h, hrest2⟩ := Block.holdsList_append_iff.mp hrest1
  obtain ⟨hp2_h, hrest3⟩ := Block.holdsList_append_iff.mp hrest2
  obtain ⟨hp3_h, _⟩ := Block.holdsList_append_iff.mp hrest3
  have hp1_hold : Block.HoldsList (inBase + 5) (d1Payload S) x.mem := hp1_h
  have hp2_hold : Block.HoldsList (inBase + (5 + (d1Payload S).length)) (d2Payload S) x.mem := by
    simpa [Nat.add_assoc] using hp2_h
  have hp3_hold : Block.HoldsList (inBase + (5 + (d1Payload S).length + (d2Payload S).length))
      (d3Payload S) x.mem := by
    simpa [Nat.add_assoc] using hp3_h
  have hm0 : x.mem inBase = 5 := by simpa using hhdr.get 0 (by simp)
  have hm1 : x.mem (inBase + 1) = 5 + (d1Payload S).length := by simpa using hhdr.get 1 (by simp)
  have hm2 : x.mem (inBase + 2) = 5 + (d1Payload S).length + (d2Payload S).length := by
    simpa using hhdr.get 2 (by simp)
  obtain ⟨s₁, hs1_exec, hs1_in, hs1_out, hs1_scr, hs1_hdr, hs1_ms, hs1_mf⟩ :=
    mawSaveAndLoad1_exec hin hscr hout hm0 (by omega) (hfitOut.of_le (by omega))
  obtain ⟨s₂, hs2_exec, hs2_out, hs2_scr, hs2_hdr, hs2_q1, hs2_mf⟩ :=
    d1Code_exec (S := S) hs1_in hs1_out
      (hp1_hold.frame fun addr _ ha2 => hs1_mf addr (by omega))
      (by omega) (hfitOut.of_le (by omega)) hfitSig (hfit4.of_le (by omega))
  have hs2_ms : s₂.mem scrBase = inBase := by rw [hs2_mf scrBase (Or.inl (by omega)), hs1_ms]
  have hs2_in_eq : ∀ addr, addr < scrBase → s₂.mem addr = x.mem addr := fun addr hlt => by
    rw [hs2_mf addr (Or.inl (by omega)), hs1_mf addr (by omega)]
  obtain ⟨s₃, hs3_exec, hs3_mem, hs3_in, hs3_out, hs3_scr, hs3_hdr⟩ :=
    mawLoadK_exec (k := 1) (off := 5 + (d1Payload S).length) (by rw [hs2_scr, hs1_scr]) hs2_ms
      (by rw [hs2_in_eq _ (by omega)]; exact hm1)
      (hfit4.of_le (by omega)) (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega))
  obtain ⟨s₄, hs4_exec, hs4_out, hs4_scr, hs4_hdr, hs4_q2, hs4_mf⟩ :=
    d2Code_exec (S := S) hs3_in (by rw [hs3_out, hs2_out])
      (hp2_hold.frame fun addr _ ha2 => by rw [hs3_mem]; exact hs2_in_eq addr (by omega))
      (by omega) (hfitOut.of_le (by omega)) hfit4
  have hs4_ms : s₄.mem scrBase = inBase := by
    rw [hs4_mf scrBase (Or.inl (by omega)), hs3_mem, hs2_ms]
  have hs4_in_eq : ∀ addr, addr < scrBase → s₄.mem addr = x.mem addr := fun addr hlt => by
    rw [hs4_mf addr (Or.inl (by omega)), hs3_mem, hs2_in_eq addr hlt]
  have hs4_q1 : Block.HoldsList outCur (encodeQuads (d1Quads S)) s₄.mem :=
    hs2_q1.frame fun addr _ ha2 => by
      rw [length_encodeQuads, (d1Quads_represents S).length_eq_card] at ha2
      rw [hs4_mf addr (Or.inl (by omega)), hs3_mem]
  obtain ⟨s₅, hs5_exec, hs5_mem, hs5_in, hs5_out, hs5_scr, hs5_hdr⟩ :=
    mawLoadK_exec (k := 2) (off := 5 + (d1Payload S).length + (d2Payload S).length)
      (by rw [hs4_scr, hs3_scr]) hs4_ms (by rw [hs4_in_eq _ (by omega)]; exact hm2)
      (hfit4.of_le (by omega)) (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega))
  obtain ⟨s₆, hs6_exec, hs6_out, hs6_scr, hs6_hdr, hs6_q3, hs6_mf⟩ :=
    d3Code_exec (S := S) hs5_in (by rw [hs5_out, hs4_out])
      (hp3_hold.frame fun addr _ ha2 => by rw [hs5_mem]; exact hs4_in_eq addr (by omega))
      (by omega) (hfitOut.of_le (by omega)) hfit4
  have hs6_ms : s₆.mem scrBase = inBase := by
    rw [hs6_mf scrBase (Or.inl (by omega)), hs5_mem, hs4_ms]
  have hs6_in_eq : ∀ addr, addr < scrBase → s₆.mem addr = x.mem addr := fun addr hlt => by
    rw [hs6_mf addr (Or.inl (by omega)), hs5_mem, hs4_in_eq addr hlt]
  have hs6_q123 :
      Block.HoldsList outCur (encodeQuads (d1Quads S ++ d2Quads S ++ d3Quads S)) s₆.mem := by
    rw [encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads,
      encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads,
      List.length_append, (d1Quads_represents S).length_eq_card,
      (d2Quads_represents S).length_eq_card, hcard1]
    refine ⟨⟨hs4_q1.frame fun addr _ ha2 => ?_, hs4_q2.frame fun addr _ ha2 => ?_⟩, ?_⟩
    · rw [length_encodeQuads, (d1Quads_represents S).length_eq_card] at ha2
      rw [hs6_mf addr (Or.inl (by omega)), hs5_mem]
    · rw [length_encodeQuads, (d2Quads_represents S).length_eq_card] at ha2
      rw [hs6_mf addr (Or.inl (by omega)), hs5_mem]
    · simpa [Nat.mul_add, Nat.add_assoc] using hs6_q3
  have hexec : ExecWithin w mawStage123Code x s₆
      (3 + (26 * σ + 12) + 5 + (170 * (M2 S).card + 20) + 5 + (125 * (M3 S).card + 20)) := by
    unfold mawStage123Code
    exact (hs1_exec.seq (hs2_exec.seq (hs3_exec.seq (hs4_exec.seq (hs5_exec.seq hs6_exec))))).mono
      (by omega)
  exact ⟨s₆, hexec, hs6_out, by rw [hs6_scr, hs5_scr],
    by rw [hs6_hdr, hs5_hdr, hs4_hdr, hs3_hdr, hs2_hdr, hs1_hdr], hs6_ms, hs6_in_eq, hs6_q123⟩

/-- Word-RAM specification of `mawCode`: writes `encodeQuads (mawQuads S)` at `outCur` within
`748 * |MAW(S)| + 104` instructions, preserving `regScr` and `regOutHdr`. -/
theorem mawCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase scrBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hscr : x.regs regScr = scrBase)
    (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (mawPayload S) x.mem)
    (hdisjIn_scr : inBase + (mawPayload S).length ≤ scrBase)
    (hdisjScr_out : scrBase + mawScrWords S ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (mawSet S).card))
    (hfitSig : Fits w σ) (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w mawCode x y (748 * (mawSet S).card + 104) ∧
      y.regs regOut = outCur + 4 * (mawSet S).card ∧
      y.regs regScr = scrBase ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (mawQuads S)) y.mem := by
  have hplen : (mawPayload S).length =
      5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
        (d4Payload S).length + (d5Payload S).length := by
    simp only [mawPayload, List.length_append, List.length_cons, List.length_nil]
  have hscr_def : mawScrWords S = d4ScrWords S + 1 := rfl
  have hcard_sum := card_mawSet_eq_sum S
  have hcard1 : (M1 S).card = σ := by simpa using card_M1_eq S
  have hsplit : mawPayload S =
      [5, 5 + (d1Payload S).length, 5 + (d1Payload S).length + (d2Payload S).length,
        5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length,
        5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
          (d4Payload S).length] ++
      (d1Payload S ++ (d2Payload S ++ (d3Payload S ++ (d4Payload S ++ d5Payload S)))) := by
    simp [mawPayload, List.append_assoc]
  have hhold' := hhold
  rw [hsplit] at hhold'
  obtain ⟨hhdr, hrest1⟩ := Block.holdsList_append_iff.mp hhold'
  simp only [List.length_cons, List.length_nil] at hrest1
  obtain ⟨_, hrest2⟩ := Block.holdsList_append_iff.mp hrest1
  obtain ⟨_, hrest3⟩ := Block.holdsList_append_iff.mp hrest2
  obtain ⟨_, hrest4⟩ := Block.holdsList_append_iff.mp hrest3
  obtain ⟨hp4_h, hp5_h⟩ := Block.holdsList_append_iff.mp hrest4
  have hp4_hold : Block.HoldsList
      (inBase + (5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length))
      (d4Payload S) x.mem := by simpa [Nat.add_assoc] using hp4_h
  have hp5_hold : Block.HoldsList
      (inBase + (5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
        (d4Payload S).length)) (d5Payload S) x.mem := by simpa [Nat.add_assoc] using hp5_h
  have hm3 : x.mem (inBase + 3) =
      5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length := by
    simpa using hhdr.get 3 (by simp)
  have hm4 : x.mem (inBase + 4) =
      5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
        (d4Payload S).length := by
    simpa using hhdr.get 4 (by simp)
  obtain ⟨s₆, hs6_exec, hs6_out, hs6_scr, hs6_hdr, hs6_ms, hs6_in_eq, hs6_q123⟩ :=
    mawStage123_exec hin hscr hout hhold hdisjIn_scr hdisjScr_out hfitOut hfitSig hfit4
  obtain ⟨s₇, hs7_exec, hs7_mem, hs7_in, hs7_out, hs7_scr, hs7_hdr⟩ :=
    mawLoadK_exec (k := 3)
      (off := 5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length)
      hs6_scr hs6_ms (by rw [hs6_in_eq _ (by omega)]; exact hm3)
      (hfit4.of_le (by omega)) (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega))
  obtain ⟨s₈, hs8_exec, hs8_mem, hs8_in, hs8_out, hs8_scr, hs8_hdr⟩ :=
    mawIncScr_exec hs7_scr (hfit4.of_le (by omega)) (hfitOut.of_le (by omega))
  rw [hs7_in] at hs8_in; rw [hs7_out, hs6_out] at hs8_out
  obtain ⟨s₉, hs9_exec, hs9_out, hs9_scr, hs9_hdr, hs9_q4, hs9_mf⟩ :=
    d4Code_exec (S := S) hs8_in hs8_scr hs8_out
      (hp4_hold.frame fun addr _ ha2 => by rw [hs8_mem, hs7_mem]; exact hs6_in_eq addr (by omega))
      (by omega) (by omega) (hfitOut.of_le (by omega)) hfit4
  obtain ⟨s₁₀, hs10_exec, hs10_mem, hs10_out, hs10_scr, hs10_hdr⟩ :=
    mawDecScr_exec hs9_scr (hfit4.of_le (by omega)) (hfitOut.of_le (by omega))
  rw [hs9_out] at hs10_out
  have hs10_ms : s₁₀.mem scrBase = inBase := by
    rw [hs10_mem, hs9_mf scrBase (Or.inl (by omega)) (Or.inl (by omega)), hs8_mem, hs7_mem, hs6_ms]
  have hs10_in_eq : ∀ addr, addr < scrBase → s₁₀.mem addr = x.mem addr := fun addr hlt => by
    rw [hs10_mem, hs9_mf addr (Or.inl (by omega)) (Or.inl (by omega)), hs8_mem, hs7_mem,
      hs6_in_eq addr hlt]
  have hs10_q1234 : Block.HoldsList outCur
      (encodeQuads (d1Quads S ++ d2Quads S ++ d3Quads S ++ d4Quads S)) s₁₀.mem := by
    rw [encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads]
    have hl123 : (d1Quads S ++ d2Quads S ++ d3Quads S).length =
        σ + (M2 S).card + (M3 S).card := by
      simp only [List.length_append, (d1Quads_represents S).length_eq_card,
        (d2Quads_represents S).length_eq_card, (d3Quads_represents S).length_eq_card, hcard1]
    rw [hl123]
    refine ⟨hs6_q123.frame fun addr _ ha2 => ?_, ?_⟩
    · rw [length_encodeQuads, hl123] at ha2
      rw [hs10_mem, hs9_mf addr (Or.inr (by omega)) (Or.inl (by omega)), hs8_mem, hs7_mem]
    · rw [hs10_mem]; simpa [Nat.mul_add, Nat.add_assoc] using hs9_q4
  obtain ⟨s₁₁, hs11_exec, hs11_mem, hs11_in, hs11_out, hs11_scr, hs11_hdr⟩ :=
    mawLoadK_exec (k := 4)
      (off := 5 + (d1Payload S).length + (d2Payload S).length + (d3Payload S).length +
        (d4Payload S).length)
      hs10_scr hs10_ms (by rw [hs10_in_eq _ (by omega)]; exact hm4)
      hfit4 (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega))
  obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_q5, hy_mf⟩ :=
    d5Code_exec (S := S) hs11_in (by rw [hs11_out, hs10_out])
      (hp5_hold.frame fun addr _ ha2 => by rw [hs11_mem]; exact hs10_in_eq addr (by omega))
      (by omega) (hfitOut.of_le (by omega)) hfit4
  have hcode_exec : ExecWithin w mawCode x y (748 * (mawSet S).card + 104) := by
    unfold mawCode
    exact (hs6_exec.seq (hs7_exec.seq (hs8_exec.seq (hs9_exec.seq (hs10_exec.seq
      (hs11_exec.seq hy_exec)))))).mono (by omega)
  have hhold_all : Block.HoldsList outCur (encodeQuads (mawQuads S)) y.mem := by
    rw [mawQuads, encodeQuads_append, Block.holdsList_append_iff, length_encodeQuads]
    have hl1234 : (d1Quads S ++ d2Quads S ++ d3Quads S ++ d4Quads S).length =
        σ + (M2 S).card + (M3 S).card + (M4 S).card := by
      simp only [List.length_append, (d1Quads_represents S).length_eq_card,
        (d2Quads_represents S).length_eq_card, (d3Quads_represents S).length_eq_card,
        (d4Quads_represents S).length_eq_card, hcard1]
    rw [hl1234]
    refine ⟨hs10_q1234.frame fun addr _ ha2 => ?_, ?_⟩
    · rw [length_encodeQuads, hl1234] at ha2
      rw [hy_mf addr (Or.inl (by omega)), hs11_mem]
    · simpa [Nat.mul_add, Nat.add_assoc] using hy_q5
  refine ⟨y, hcode_exec, by rw [hy_out]; omega, by rw [hy_scr, hs11_scr],
    by rw [hy_hdr, hs11_hdr, hs10_hdr, hs9_hdr, hs8_hdr, hs7_hdr, hs6_hdr], hhold_all⟩

/-! ### Value-bound helper for Lemma 13 decoding and Theorem 1 (`theo:representation`) -/

private theorem le_list_sum_of_mem_main {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := ih h'; simp; omega

private theorem rle_snd_le_length {α : Type*} [DecidableEq α] {S : List α} {p : α × ℕ}
    (hp : p ∈ rle S) : p.2 ≤ S.length := by
  have hsum : p.2 ≤ ((rle S).map Prod.snd).sum :=
    le_list_sum_of_mem_main (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hlen : S.length = ((rle S).map Prod.snd).sum := by
    conv_lhs => rw [← expandRLE_rle S]
    exact length_expandRLE (rle S)
  omega

private theorem retrieveRLE_for_mawQuad {σ w : ℕ} {S : List (Fin σ)} {q : MawQuad}
    (hq : q ∈ mawQuads S)
    (hfit_str : Fits w (4 * S.length + 10))
    (hfit_sig : Fits w (σ + 5)) :
    ∃ n, ExecutesList w retrieveRLEProgram (.init (retrieveRLEInput (rleNat S) q))
        (encodeRLE (decodeQuad (rleNat S) q)) n ∧
      n ≤ 20 * (decodeQuad (rleNat S) q).length + 60 := by
  have hrep := mawQuads_represents S
  obtain ⟨hch, hk, hp, hr, hval⟩ := hrep.bounds q hq
  obtain ⟨u, huM, hu_eq⟩ := hrep.surj _ (List.mem_map_of_mem hq)
  have hu_maw : IsMAW S u := mem_mawSet_iff.mp huM
  have hu_dl : u.dropLast <:+: S := (isMAW_iff_dropLast_tail.mp hu_maw).2.2.1
  have hu_len : u.length ≤ S.length + 1 := by
    have := hu_dl.length_le
    rw [List.length_dropLast] at this; omega
  have hdec_len : (decodeQuad (rleNat S) q).length ≤ S.length + 1 := by
    rw [← hu_eq, length_rleNat]
    exact (rleSize_le_length u).trans hu_len
  have hrle_len : (rleNat S).length = rleSize S := length_rleNat S
  have hrs_le : rleSize S ≤ S.length := rleSize_le_length S
  refine retrieveRLE_executesList (w := w) (rs := rleNat S) (q := q)
    (fun h => by rw [hrle_len]; exact hval h)
    (hfit_str.of_le (by omega)) ?_ (hfit_str.of_le (by omega))
  intro x hx
  rw [mem_retrieveRLEInput_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx_rle
  · exact hfit_sig.of_le (by omega)
  · exact hfit_str.of_le (by omega)
  · exact hfit_str.of_le (by omega)
  · exact hfit_str.of_le (by omega)
  · obtain ⟨p, hp_mem, hp_eq⟩ := mem_encodeRLE_iff.mp hx_rle
    obtain ⟨⟨c, k⟩, hck_mem, rfl⟩ := mem_rleNat_iff.mp hp_mem
    rcases hp_eq with rfl | rfl
    · exact hfit_sig.of_le (by have := c.isLt; omega)
    · have := rle_snd_le_length hck_mem
      exact hfit_str.of_le (by omega)

/-- Unconditional form of **Theorem 1** (`theo:representation`, `main.tex:651-653`) valid for
every alphabet size `σ : ℕ` (including `σ = 0`). -/
theorem theo_representation_unconditional {σ w : ℕ} (S : List (Fin σ))
    (hfit_enum : Fits w (2 + (mawPayload S).length + mawScrWords S + 1 + 4 * (mawSet S).card))
    (hfit_str : Fits w (4 * S.length + 10))
    (hfit_sig : Fits w (σ + 5)) :
    (mawPayload S).length ≤ 90 * rleSize S + 14 ∧
    mawScrWords S ≤ 6 * rleSize S + 2 ∧
    RepresentsMawSet S (mawSet S) (mawQuads S) ∧
    (∃ n, ExecutesList w mawProgram (.init (mawScrWords S :: mawPayload S))
        (encodeQuads (mawQuads S)) n ∧ n ≤ 748 * (mawSet S).card + 117) ∧
    (∀ q ∈ mawQuads S,
      ∃ n, ExecutesList w retrieveRLEProgram (.init (retrieveRLEInput (rleNat S) q))
        (encodeRLE (decodeQuad (rleNat S) q)) n ∧
        n ≤ 20 * (decodeQuad (rleNat S) q).length + 60) := by
  refine ⟨length_mawPayload_le S, mawScrWords_le S, mawQuads_represents S, ?_,
    fun q hq => retrieveRLE_for_mawQuad hq hfit_str hfit_sig⟩
  have hlen_out : (encodeQuads (mawQuads S)).length = 4 * (mawSet S).card := by
    rw [length_encodeQuads, (mawQuads_represents S).length_eq_card]
  have hrun := standaloneProgram_executesList (body := mawCode) (scrWords := mawScrWords S)
    (payload := mawPayload S) (outWords := encodeQuads (mawQuads S))
    (T := 748 * (mawSet S).card + 104)
    (by rw [hlen_out]; exact hfit_enum) (hfit_str.of_le (by omega))
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy, hyout, -, hyhdr, hyhold⟩ :=
        mawCode_exec (S := S) hin hscr hout hpay le_rfl (by omega) hfit_enum
          (hfit_sig.of_le (by omega)) (hfit_str.of_le (by omega))
      exact ⟨y, hy, by rw [hlen_out]; exact hyout, by rw [hyhdr, hhdr], hyhold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

/-- **Theorem 1** (`theo:representation`, `main.tex:651-653`): given the RLE of a string
`S : List (Fin σ)` of size `m = rleSize S` over a nonempty alphabet (`1 ≤ σ`), there exists an
`O(m)`-space data structure (`mawPayload S` of `≤ 90 m + 14` words and `mawScrWords S ≤ 6 m + 2`
scratch words) representing `MAW(S)` such that:
1. all elements of `MAW(S)` are enumerated as `O(1)`-space quadruples on `Cslib.WordRAM` in
   `O(|MAW(S)|)` (`≤ 865 * |MAW(S)|`) instructions; and
2. each emitted quadruple `q` decodes to the RLE of its MAW `w` on `Cslib.WordRAM` in `O(R(w))`
   (`≤ 20 * R(w) + 60`) instructions. -/
theorem theo_representation {σ w : ℕ} (hσ : 1 ≤ σ) (S : List (Fin σ))
    (hfit_enum : Fits w (2 + (mawPayload S).length + mawScrWords S + 1 + 4 * (mawSet S).card))
    (hfit_str : Fits w (4 * S.length + 10))
    (hfit_sig : Fits w (σ + 5)) :
    (mawPayload S).length ≤ 90 * rleSize S + 14 ∧
    mawScrWords S ≤ 6 * rleSize S + 2 ∧
    RepresentsMawSet S (mawSet S) (mawQuads S) ∧
    (∃ n, ExecutesList w mawProgram (.init (mawScrWords S :: mawPayload S))
        (encodeQuads (mawQuads S)) n ∧ n ≤ 865 * (mawSet S).card) ∧
    (∀ q ∈ mawQuads S,
      ∃ n, ExecutesList w retrieveRLEProgram (.init (retrieveRLEInput (rleNat S) q))
        (encodeRLE (decodeQuad (rleNat S) q)) n ∧
        n ≤ 20 * (decodeQuad (rleNat S) q).length + 60) := by
  obtain ⟨h1, h2, h3, ⟨n, hrun, hn⟩, h5⟩ :=
    theo_representation_unconditional S hfit_enum hfit_str hfit_sig
  have hcard1 : 1 ≤ (mawSet S).card := by
    have hsum := card_mawSet_eq_sum S
    have hm1 : (M1 S).card = σ := by simpa using card_M1_eq S
    omega
  exact ⟨h1, h2, h3, ⟨n, hrun, by omega⟩, h5⟩

/-! ### Joint non-vacuity witness on Example 1 (`example1String`) -/

/-- Joint non-vacuity witness for **Theorem 1** (`theo_representation`) and the 5-type MAW
partition on `example1String = b²ac³ba²` (`σ = 3`, `m = 5`, `w = 32`): all five MAW sets
`ℳ₁, …, ℳ₅` are simultaneously nonempty and every hypothesis of `theo_representation` holds. -/
theorem theo_representation_nonvacuity_example1 :
    (M1 example1String).Nonempty ∧
    (M2 example1String).Nonempty ∧
    (M3 example1String).Nonempty ∧
    (M4 example1String).Nonempty ∧
    (M5 example1String).Nonempty ∧
    (mawPayload example1String).length ≤ 90 * rleSize example1String + 14 ∧
    mawScrWords example1String ≤ 6 * rleSize example1String + 2 ∧
    RepresentsMawSet example1String (mawSet example1String) (mawQuads example1String) ∧
    (∃ n, ExecutesList 32 mawProgram
        (.init (mawScrWords example1String :: mawPayload example1String))
        (encodeQuads (mawQuads example1String)) n ∧ n ≤ 865 * (mawSet example1String).card) ∧
    (∀ q ∈ mawQuads example1String,
      ∃ n, ExecutesList 32 retrieveRLEProgram
        (.init (retrieveRLEInput (rleNat example1String) q))
        (encodeRLE (decodeQuad (rleNat example1String) q)) n ∧
        n ≤ 20 * (decodeQuad (rleNat example1String) q).length + 60) := by
  have hm1 : (M1 example1String).Nonempty := ⟨[0, 0, 0], by rw [example1_M1]; decide⟩
  have hm2 : (M2 example1String).Nonempty := ⟨[0, 1], example1_ab_mem_M2.1⟩
  have hm3 : (M3 example1String).Nonempty := ⟨[0, 2, 1], by rw [example1_M3]; decide⟩
  have hm4 : (M4 example1String).Nonempty := ⟨[2, 1, 0, 2], by rw [example1_M4]; decide⟩
  have hm5 : (M5 example1String).Nonempty := ⟨[0, 0, 2], example1_aac_mem_M5.1⟩
  have hcard_le : (mawSet example1String).card ≤ 100 := by
    rw [card_mawSet_eq_sum, example1_M1, example1_M2, example1_M3, example1_M4, example1_M5]
    decide
  have hrle_eq : rleSize example1String = 5 := by decide
  have hlen_eq : example1String.length = 9 := by decide
  have hpay_le := length_mawPayload_le example1String
  have hscr_le := mawScrWords_le example1String
  have hfit_enum : Fits 32 (2 + (mawPayload example1String).length + mawScrWords example1String +
      1 + 4 * (mawSet example1String).card) := by
    change _ < 2 ^ 32; omega
  have hfit_str : Fits 32 (4 * example1String.length + 10) := by
    change _ < 2 ^ 32; omega
  have hfit_sig : Fits 32 (3 + 5) := by change _ < 2 ^ 32; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    theo_representation (σ := 3) (w := 32) (by omega) example1String hfit_enum hfit_str hfit_sig
  exact ⟨hm1, hm2, hm3, hm4, hm5, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2202_13591
