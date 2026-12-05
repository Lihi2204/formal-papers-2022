module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.SegmentTreeRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Additive-Fragment Successor Queries on `Cslib.WordRAM` Segment Trees

This module implements and verifies the two-phase iterative successor query `nextGeCode` on the
static binary segment trees defined in `Papers.arxiv_2208_14729.SegmentTreeRAM`, using only
additive-fragment `Cslib.WordRAM` operations (no multiplication, division, or shifts).

## Main definitions

* `nextGePhase1Code`, `nextGePhase2Code`, `nextGeCode`: `O(h + 1)` additive word-RAM subroutines
  computing `nextGeSpec act (2 ^ h) pos`.

## Main results

* `nextGeCode_isAdditive`: `nextGeCode` lies in the additive fragment.
* `execWithin_nextGe`: full correctness, memory invariance, register preservation, and
  `28 * h + 22` instruction bound for `nextGeCode`.
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Two-Phase Iterative Successor Query `nextGeCode` -/

/-- Phase 1 of `nextGeCode`: descend root-to-`pos` recording the deepest right sibling with
nonzero subtree count in `(rCandU, rCandL, rCandD)`. -/
def nextGePhase1Code : Code .standard 18 := ram[
  rU ← #1;
  rL ← #0;
  rD ← rH;
  rCandU ← #0;
  rCandL ← #0;
  rCandD ← #0;
  while rZero < rD do [
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rTmp2 ← rL + rTmp1;
    rU ← rU + rU;
    if rPos < rTmp2 then [
      rTmp1 ← rU + rOne;
      rTmp3 ← rBase + rTmp1;
      rTmp3 ← *rTmp3;
      if rZero < rTmp3 then [
        rCandU ← rTmp1;
        rCandL ← rTmp2;
        rCandD ← rD
      ] else [
        rZero ← #0
      ]
    ] else [
      rU ← rU + rOne;
      rL ← rTmp2
    ]
  ]
]

/-- Phase 2 of `nextGeCode`: descend from `(rCandU, rCandL, rCandD)` always preferring the left
child when its subtree count is positive, writing the resulting active leaf index to `rAns`. -/
def nextGePhase2Code : Code .standard 18 := ram[
  rU ← rCandU;
  rL ← rCandL;
  rD ← rCandD;
  while rZero < rD do [
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rU ← rU + rU;
    rTmp2 ← rBase + rU;
    rTmp2 ← *rTmp2;
    if rZero < rTmp2 then [
      rZero ← #0
    ] else [
      rU ← rU + rOne;
      rL ← rL + rTmp1
    ]
  ];
  rAns ← rL
]

/-- Full successor query `nextGeCode`: writes `nextGeSpec act (2 ^ h) pos` into `rAns` without
modifying memory. -/
def nextGeCode : Code .standard 18 := ram[
  if rPos < rM then [
    ⟪nextGePhase1Code⟫;
    rTmp1 ← rBase + rU;
    rTmp1 ← *rTmp1;
    if rZero < rTmp1 then [
      rAns ← rPos
    ] else [
      if rZero < rCandU then [
        ⟪nextGePhase2Code⟫
      ] else [
        rAns ← rM
      ]
    ]
  ] else [
    rAns ← rM
  ]
]

/-- `nextGeCode` is additive. -/
theorem nextGeCode_isAdditive : codeIsAdditive nextGeCode := by
  unfold nextGeCode nextGePhase1Code nextGePhase2Code
  repeat first
    | exact codeIsAdditive_const _ _
    | exact codeIsAdditive_copy _ _
    | exact codeIsAdditive_load _ _
    | exact codeIsAdditive_add _ _ _
    | exact codeIsAdditive_sub _ _ _
    | apply codeIsAdditive_seq

/-- Correctness of Phase 1 of `nextGeCode`. -/
private theorem execWithin_nextGePhase1 {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 18}
    (hw : 1 ≤ w) (hpos : pos < 2 ^ h)
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hrPos : x.regs rPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w nextGePhase1Code x y (16 * h + 8) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      y.regs rU = 2 ^ h + pos ∧
      ((y.regs rCandU = 0 ∧ ∀ i, pos + 1 ≤ i → i < 2 ^ h → act i = false) ∨
        (0 < y.regs rCandU ∧ y.regs rCandD ≤ h ∧
          2 ^ (h - y.regs rCandD) ≤ y.regs rCandU ∧
          y.regs rCandU < 2 ^ (h - y.regs rCandD + 1) ∧
          y.regs rCandL = (y.regs rCandU - 2 ^ (h - y.regs rCandD)) * 2 ^ y.regs rCandD ∧
          pos < y.regs rCandL ∧
          0 < subtreeSum act (y.regs rCandL) (y.regs rCandD) ∧
          ∀ i, pos + 1 ≤ i → i < y.regs rCandL → act i = false)) := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  have hfitM : Fits w (2 ^ h) := hfit.of_le (by omega)
  let x₁ : Data 18 :=
    (((((x.set rU 1).set rL 0).set rD h).set rCandU 0).set rCandL 0).set rCandD 0
  have hcopyD : ExecWithin (B := .standard) w ram[rD ← rH]
      ((x.set rU 1).set rL 0) (((x.set rU 1).set rL 0).set rD h) 1 := by
    have hH' : ((x.set rU 1).set rL 0).regs rH = h := by wram_simp [hrH]
    simpa [hH'] using
      ExecWithin.copy (B := .standard) (w := w) (x := (x.set rU 1).set rL 0) (d := rD) (s := rH)
  let I : Data 18 → Prop := fun s =>
    s.mem = x.mem ∧
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rN = x.regs rN ∧
    s.regs rH = h ∧ s.regs rM = 2 ^ h ∧ s.regs rPowBase = powBase ∧
    s.regs rBase = base ∧ s.regs rPos = pos ∧
    s.regs rD ≤ h ∧
    2 ^ (h - s.regs rD) ≤ s.regs rU ∧ s.regs rU < 2 ^ (h - s.regs rD + 1) ∧
    s.regs rL = (s.regs rU - 2 ^ (h - s.regs rD)) * 2 ^ s.regs rD ∧
    s.regs rL ≤ pos ∧ pos < s.regs rL + 2 ^ s.regs rD ∧
    ((s.regs rCandU = 0 ∧ ∀ i, s.regs rL + 2 ^ s.regs rD ≤ i → i < 2 ^ h → act i = false) ∨
      (0 < s.regs rCandU ∧ s.regs rCandD ≤ h ∧
        2 ^ (h - s.regs rCandD) ≤ s.regs rCandU ∧
        s.regs rCandU < 2 ^ (h - s.regs rCandD + 1) ∧
        s.regs rCandL = (s.regs rCandU - 2 ^ (h - s.regs rCandD)) * 2 ^ s.regs rCandD ∧
        s.regs rL + 2 ^ s.regs rD ≤ s.regs rCandL ∧
        0 < subtreeSum act (s.regs rCandL) (s.regs rCandD) ∧
        ∀ i, s.regs rL + 2 ^ s.regs rD ≤ i → i < s.regs rCandL → act i = false))
  have hx₁_I : I x₁ := by
    refine ⟨by wram_simp [x₁],
      by wram_simp [x₁, hrZero],
      by wram_simp [x₁, hrOne],
      by wram_simp [x₁],
      by wram_simp [x₁, hrH],
      by wram_simp [x₁, hrM],
      by wram_simp [x₁, hrPB],
      by wram_simp [x₁, hrBase],
      by wram_simp [x₁, hrPos],
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; decide,
      by wram_simp [x₁]; decide,
      by wram_simp [x₁]; simp,
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; exact hpos,
      Or.inl ⟨by wram_simp [x₁], fun i hi1 hi2 => by
        wram_simp [x₁] at hi1; omega⟩⟩
  let body1 : Code .standard 18 := ram[
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rTmp2 ← rL + rTmp1;
    rU ← rU + rU;
    if rPos < rTmp2 then [
      rTmp1 ← rU + rOne;
      rTmp3 ← rBase + rTmp1;
      rTmp3 ← *rTmp3;
      if rZero < rTmp3 then [
        rCandU ← rTmp1;
        rCandL ← rTmp2;
        rCandD ← rD
      ] else [
        rZero ← #0
      ]
    ] else [
      rU ← rU + rOne;
      rL ← rTmp2
    ]
  ]
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt rZero rD) (body := body1)
    I (fun s => s.regs rD) (T := 14) (by
    intro s hIs hcond
    rcases hIs with ⟨hMem, h0, h1, hN, hH, hM, hPB, hB, hP, hDle, hu1, hu2, hlEq, hp1, hp2, hCand⟩
    have hDpos : 0 < s.regs rD := by simpa [Cond.holds_lt, h0] using hcond
    obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le' hDpos
    have hd_lt : d + 1 ≤ h := by omega
    have hch := child_bounds hd_lt (hdEq ▸ hu1) (hdEq ▸ hu2) (hdEq ▸ hlEq)
    have h2u_lt : 2 * s.regs rU + 1 < 2 * 2 ^ h := by
      have hpow : 2 ^ (h - d + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at hpow
      omega
    have hfit_d : Fits w d := hfit.of_le (by have := lt_two_pow_self h; omega)
    have hfit_pbd : Fits w (powBase + d) := hfit.of_le (by omega)
    have hfit_mid : Fits w (s.regs rL + 2 ^ d) := by
      have hle : s.regs rL + 2 ^ d ≤ 2 ^ h := by
        have hdEq' : s.regs rD = d + 1 := hdEq
        have hu1' : 2 ^ (h - (d + 1)) ≤ s.regs rU := hdEq' ▸ hu1
        have hu2' : s.regs rU < 2 ^ (h - (d + 1) + 1) := hdEq' ▸ hu2
        have hlEq' : s.regs rL = (s.regs rU - 2 ^ (h - (d + 1))) * 2 ^ (d + 1) := hdEq' ▸ hlEq
        have h1' : (s.regs rU - 2 ^ (h - (d + 1))) + 1 ≤ 2 ^ (h - (d + 1)) := by
          have : 2 ^ (h - (d + 1) + 1) = 2 * 2 ^ (h - (d + 1)) := pow_succ' 2 _
          omega
        have hmul := Nat.mul_le_mul_right (2 ^ (d + 1)) h1'
        rw [Nat.add_mul, one_mul, ← pow_add, show h - (d + 1) + (d + 1) = h by omega] at hmul
        rw [hlEq']
        have h2d : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact hfitM.of_le hle
    have hfit_2u : Fits w (s.regs rU + s.regs rU) := hfit.of_le (by omega)
    have hfit_2u1 : Fits w (s.regs rU + s.regs rU + 1) := hfit.of_le (by omega)
    have hfit_raddr : Fits w (base + (s.regs rU + s.regs rU + 1)) := hfit.of_le (by omega)
    let s₁ := s.set rD d
    let s₂ := s₁.set rTmp1 (powBase + d)
    let s₃ := s₂.set rTmp1 (2 ^ d)
    let s₄ := s₃.set rTmp2 (s.regs rL + 2 ^ d)
    let s₅ := s₄.set rU (s.regs rU + s.regs rU)
    have hp1_1 : ExecWithin (B := .standard) w ram[rD ← rD - rOne] s s₁ 1 := by
      simpa [s₁, BinOp.eval, hdEq, h1] using
        ExecWithin.bin (w := w) (f := .sub) (d := rD) (i := rD) (j := rOne) (x := s)
          (by simpa [BinOp.eval, hdEq, h1] using hfit_d)
    have hp1_2 : ExecWithin (B := .standard) w ram[rTmp1 ← rPowBase + rD] s₁ s₂ 1 := by
      have h1PB : s₁.regs rPowBase = powBase := by wram_simp [s₁, hPB]
      have h1D : s₁.regs rD = d := by wram_simp [s₁]
      simpa [s₂, BinOp.eval, h1PB, h1D] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rPowBase) (j := rD) (x := s₁)
          (by simpa [BinOp.eval, h1PB, h1D] using hfit_pbd)
    have hp1_3 : ExecWithin (B := .standard) w ram[rTmp1 ← *rTmp1] s₂ s₃ 1 := by
      have h2A : s₂.regs rTmp1 = powBase + d := by wram_simp [s₂]
      have h2M : s₂.mem (powBase + d) = 2 ^ d := by
        wram_simp [s₂, s₁, hMem]; exact hPow.apply (by omega)
      simpa [s₃, h2A, h2M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₂) (d := rTmp1) (a := rTmp1)
    have hp1_4 : ExecWithin (B := .standard) w ram[rTmp2 ← rL + rTmp1] s₃ s₄ 1 := by
      have h3L : s₃.regs rL = s.regs rL := by wram_simp [s₃, s₂, s₁]
      have h3T : s₃.regs rTmp1 = 2 ^ d := by wram_simp [s₃]
      simpa [s₄, BinOp.eval, h3L, h3T] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp2) (i := rL) (j := rTmp1) (x := s₃)
          (by simpa [BinOp.eval, h3L, h3T] using hfit_mid)
    have hp1_5 : ExecWithin (B := .standard) w ram[rU ← rU + rU] s₄ s₅ 1 := by
      have h4U : s₄.regs rU = s.regs rU := by wram_simp [s₄, s₃, s₂, s₁]
      simpa [s₅, BinOp.eval, h4U] using
        ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rU) (x := s₄)
          (by simpa [BinOp.eval, h4U] using hfit_2u)
    have hs5P : s₅.regs rPos = pos := by wram_simp [s₅, s₄, s₃, s₂, s₁, hP]
    have hs5T2 : s₅.regs rTmp2 = s.regs rL + 2 ^ d := by
      wram_simp [s₅, s₄]
    have hs5M : s₅.mem = x.mem := by wram_simp [s₅, s₄, s₃, s₂, s₁, hMem]
    by_cases hlt : pos < s.regs rL + 2 ^ d
    · -- Descend left; inspect right sibling `2 * u + 1`.
      have hrc : x.mem (base + (s.regs rU + s.regs rU + 1)) =
          subtreeSum act (s.regs rL + 2 ^ d) d := by
        have := hSeg.apply (d := d) (by omega) hch.2.1 hch.2.2.1
        simpa [← two_mul, hch.2.2.2] using this
      let s₆ := s₅.set rTmp1 (s.regs rU + s.regs rU + 1)
      let s₇ := s₆.set rTmp3 (base + (s.regs rU + s.regs rU + 1))
      let s₈ := s₇.set rTmp3 (subtreeSum act (s.regs rL + 2 ^ d) d)
      have hm1 : ExecWithin (B := .standard) w ram[rTmp1 ← rU + rOne] s₅ s₆ 1 := by
        have h5U : s₅.regs rU = s.regs rU + s.regs rU := by wram_simp [s₅]
        have h5One : s₅.regs rOne = 1 := by wram_simp [s₅, s₄, s₃, s₂, s₁, h1]
        simpa [s₆, BinOp.eval, h5U, h5One] using
          ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rU) (j := rOne) (x := s₅)
            (by simpa [BinOp.eval, h5U, h5One] using hfit_2u1)
      have hm2 : ExecWithin (B := .standard) w ram[rTmp3 ← rBase + rTmp1] s₆ s₇ 1 := by
        have h6B : s₆.regs rBase = base := by
          wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hB]
        have h6T1 : s₆.regs rTmp1 = s.regs rU + s.regs rU + 1 := by wram_simp [s₆]
        simpa [s₇, BinOp.eval, h6B, h6T1] using
          ExecWithin.bin (w := w) (f := .add) (d := rTmp3) (i := rBase) (j := rTmp1) (x := s₆)
            (by simpa [BinOp.eval, h6B, h6T1] using hfit_raddr)
      have hm3 : ExecWithin (B := .standard) w ram[rTmp3 ← *rTmp3] s₇ s₈ 1 := by
        have h7A : s₇.regs rTmp3 = base + (s.regs rU + s.regs rU + 1) := by
          wram_simp [s₇]
        have h7M : s₇.mem (base + (s.regs rU + s.regs rU + 1)) =
            subtreeSum act (s.regs rL + 2 ^ d) d := by
          wram_simp [s₇, s₆, hs5M]; exact hrc
        simpa [s₈, h7A, h7M] using
          ExecWithin.load (B := .standard) (w := w) (x := s₇) (d := rTmp3) (a := rTmp3)
      have hs8Z : s₈.regs rZero = 0 := by
        wram_simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h0]
      have hs8T3 : s₈.regs rTmp3 = subtreeSum act (s.regs rL + 2 ^ d) d := by
        wram_simp [s₈]
      by_cases hrc_pos : 0 < subtreeSum act (s.regs rL + 2 ^ d) d
      · let s₉ := ((s₈.set rCandU (s.regs rU + s.regs rU + 1)).set rCandL (s.regs rL + 2 ^ d)).set
            rCandD d
        have hinner : ExecWithin (B := .standard) w
            ram[if rZero < rTmp3 then [rCandU ← rTmp1; rCandL ← rTmp2; rCandD ← rD]
              else [rZero ← #0]] s₈ s₉ 5 := by
          refine (ExecWithin.branch_pos (by simp [Cond.holds_lt, hs8Z, hs8T3, hrc_pos])
            (T := 1 + (1 + 1)) ?_).mono (by omega)
          refine ExecWithin.seq (y := s₈.set rCandU (s.regs rU + s.regs rU + 1)) ?_
            (ExecWithin.seq
              (y := (s₈.set rCandU (s.regs rU + s.regs rU + 1)).set rCandL (s.regs rL + 2 ^ d))
              ?_ ?_)
          · have h8T1 : s₈.regs rTmp1 = s.regs rU + s.regs rU + 1 := by
              wram_simp [s₈, s₇, s₆]
            simpa [h8T1] using
              ExecWithin.copy (B := .standard) (w := w) (x := s₈) (d := rCandU) (s := rTmp1)
          · have h9T2 : (s₈.set rCandU (s.regs rU + s.regs rU + 1)).regs rTmp2 =
                s.regs rL + 2 ^ d := by
              wram_simp [s₈, s₇, s₆, hs5T2]
            simpa [h9T2] using
              ExecWithin.copy (B := .standard) (w := w)
                (x := s₈.set rCandU (s.regs rU + s.regs rU + 1)) (d := rCandL) (s := rTmp2)
          · have h10D : ((s₈.set rCandU (s.regs rU + s.regs rU + 1)).set rCandL
                (s.regs rL + 2 ^ d)).regs rD = d := by
              wram_simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
            simpa [s₉, h10D] using
              ExecWithin.copy (B := .standard) (w := w)
                (x := (s₈.set rCandU (s.regs rU + s.regs rU + 1)).set rCandL (s.regs rL + 2 ^ d))
                (d := rCandD) (s := rD)
        have hbr : ExecWithin (B := .standard) w
            ram[if rPos < rTmp2 then [rTmp1 ← rU + rOne; rTmp3 ← rBase + rTmp1; rTmp3 ← *rTmp3;
              if rZero < rTmp3 then [rCandU ← rTmp1; rCandL ← rTmp2; rCandD ← rD]
              else [rZero ← #0]] else [rU ← rU + rOne; rL ← rTmp2]] s₅ s₉ 9 :=
          (ExecWithin.branch_pos (by simp [Cond.holds_lt, hs5P, hs5T2, hlt])
            (hm1.seq (hm2.seq (hm3.seq hinner)))).mono (by omega)
        have hbody1 : ExecWithin w body1 s s₉ 14 :=
          (hp1_1.seq (hp1_2.seq (hp1_3.seq (hp1_4.seq (hp1_5.seq hbr))))).mono (by omega)
        refine ⟨s₉, hbody1,
          ⟨by wram_simp [s₉, s₈, s₇, s₆, hs5M],
           by wram_simp [s₉, hs8Z],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
           by wram_simp [s₉, s₈, s₇, s₆, hs5P],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.2.1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.2.2,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hp1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hlt,
           Or.inr ⟨by wram_simp [s₉],
             by wram_simp [s₉]; omega,
             by wram_simp [s₉, ← two_mul]; exact hch.2.1,
             by wram_simp [s₉, ← two_mul]; exact hch.2.2.1,
             by wram_simp [s₉, ← two_mul]; exact hch.2.2.2,
             by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega,
             by wram_simp [s₉]; exact hrc_pos,
             fun i hi1 hi2 => by
               wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁] at hi1 hi2; omega⟩⟩,
          by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hdEq]; omega⟩
      · -- Right sibling count is `0`: all of `[l + 2^d, l + 2^(d+1))` is inactive; keep old cand.
        have hrc0 : ∀ i, s.regs rL + 2 ^ d ≤ i → i < s.regs rL + 2 ^ (d + 1) → act i = false := by
          have hz : subtreeSum act (s.regs rL + 2 ^ d) d = 0 := by omega
          intro i hi1 hi2
          exact (subtreeSum_eq_zero_iff act (s.regs rL + 2 ^ d) d).mp hz i hi1
            (by rw [pow_succ'] at hi2; omega)
        let s₉ := s₈.set rZero 0
        have hinner : ExecWithin (B := .standard) w
            ram[if rZero < rTmp3 then [rCandU ← rTmp1; rCandL ← rTmp2; rCandD ← rD]
              else [rZero ← #0]] s₈ s₉ 5 :=
          (ExecWithin.branch_neg (by simp [Cond.holds_lt, hs8Z, hs8T3, hrc_pos])
            (ExecWithin.const hfit0)).mono (by omega)
        have hbr : ExecWithin (B := .standard) w
            ram[if rPos < rTmp2 then [rTmp1 ← rU + rOne; rTmp3 ← rBase + rTmp1; rTmp3 ← *rTmp3;
              if rZero < rTmp3 then [rCandU ← rTmp1; rCandL ← rTmp2; rCandD ← rD]
              else [rZero ← #0]] else [rU ← rU + rOne; rL ← rTmp2]] s₅ s₉ 9 :=
          (ExecWithin.branch_pos (by simp [Cond.holds_lt, hs5P, hs5T2, hlt])
            (hm1.seq (hm2.seq (hm3.seq hinner)))).mono (by omega)
        have hCand' :
            (s₉.regs rCandU = 0 ∧ ∀ i, s₉.regs rL + 2 ^ s₉.regs rD ≤ i → i < 2 ^ h →
              act i = false) ∨
            (0 < s₉.regs rCandU ∧ s₉.regs rCandD ≤ h ∧
              2 ^ (h - s₉.regs rCandD) ≤ s₉.regs rCandU ∧
              s₉.regs rCandU < 2 ^ (h - s₉.regs rCandD + 1) ∧
              s₉.regs rCandL = (s₉.regs rCandU - 2 ^ (h - s₉.regs rCandD)) * 2 ^ s₉.regs rCandD ∧
              s₉.regs rL + 2 ^ s₉.regs rD ≤ s₉.regs rCandL ∧
              0 < subtreeSum act (s₉.regs rCandL) (s₉.regs rCandD) ∧
              ∀ i, s₉.regs rL + 2 ^ s₉.regs rD ≤ i → i < s₉.regs rCandL → act i = false) := by
          have hs9L : s₉.regs rL = s.regs rL := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
          have hs9D : s₉.regs rD = d := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
          have hs9CU : s₉.regs rCandU = s.regs rCandU := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
          have hs9CL : s₉.regs rCandL = s.regs rCandL := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
          have hs9CD : s₉.regs rCandD = s.regs rCandD := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
          rw [hs9L, hs9D, hs9CU, hs9CL, hs9CD]
          have hdEq' : s.regs rD = d + 1 := hdEq
          rcases hCand with ⟨hcu0, hnone⟩ | ⟨hcu, hcd, h1', h2', h3', h4', h5', h6'⟩
          · left
            refine ⟨hcu0, fun i hi1 hi2 => ?_⟩
            by_cases hlt' : i < s.regs rL + 2 ^ (d + 1)
            · exact hrc0 i hi1 hlt'
            · exact hnone i (by rw [hdEq']; omega) hi2
          · right
            refine ⟨hcu, hcd, h1', h2', h3', ?_, h5', fun i hi1 hi2 => ?_⟩
            · rw [hdEq', pow_succ'] at h4'; omega
            · by_cases hlt' : i < s.regs rL + 2 ^ (d + 1)
              · exact hrc0 i hi1 hlt'
              · exact h6' i (by rw [hdEq']; omega) hi2
        have hbody1 : ExecWithin w body1 s s₉ 14 :=
          (hp1_1.seq (hp1_2.seq (hp1_3.seq (hp1_4.seq (hp1_5.seq hbr))))).mono (by omega)
        refine ⟨s₉, hbody1,
          ⟨by wram_simp [s₉, s₈, s₇, s₆, hs5M],
           by wram_simp [s₉],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
           by wram_simp [s₉, s₈, s₇, s₆, hs5P],
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.2.1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.2.2,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hp1,
           by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hlt,
           hCand'⟩,
          by wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hdEq]; omega⟩
    · -- Descend right: interval right endpoint `l + 2^d + 2^d = l + 2^(d+1)` is unchanged!
      let s₆ := (s₅.set rU (s.regs rU + s.regs rU + 1)).set rL (s.regs rL + 2 ^ d)
      have hbr : ExecWithin (B := .standard) w
          ram[if rPos < rTmp2 then [rTmp1 ← rU + rOne; rTmp3 ← rBase + rTmp1; rTmp3 ← *rTmp3;
            if rZero < rTmp3 then [rCandU ← rTmp1; rCandL ← rTmp2; rCandD ← rD]
            else [rZero ← #0]] else [rU ← rU + rOne; rL ← rTmp2]] s₅ s₆ 9 := by
        refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hs5P, hs5T2, hlt])
          (T := 1 + 1) ?_).mono (by omega)
        refine ExecWithin.seq (y := s₅.set rU (s.regs rU + s.regs rU + 1)) ?_ ?_
        · have h5U : s₅.regs rU = s.regs rU + s.regs rU := by wram_simp [s₅]
          have h5One : s₅.regs rOne = 1 := by wram_simp [s₅, s₄, s₃, s₂, s₁, h1]
          simpa [BinOp.eval, h5U, h5One] using
            ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rOne) (x := s₅)
              (by simpa [BinOp.eval, h5U, h5One] using hfit_2u1)
        · have hT2' : (s₅.set rU (s.regs rU + s.regs rU + 1)).regs rTmp2 = s.regs rL + 2 ^ d := by
            wram_simp [hs5T2]
          simpa [s₆, hT2'] using
            ExecWithin.copy (B := .standard) (w := w)
              (x := s₅.set rU (s.regs rU + s.regs rU + 1)) (d := rL) (s := rTmp2)
      have hend_eq : (s.regs rL + 2 ^ d) + 2 ^ d = s.regs rL + 2 ^ s.regs rD := by
        rw [hdEq, pow_succ']; omega
      have hbody1 : ExecWithin w body1 s s₆ 14 :=
        (hp1_1.seq (hp1_2.seq (hp1_3.seq (hp1_4.seq (hp1_5.seq hbr))))).mono (by omega)
      refine ⟨s₆, hbody1,
        ⟨by wram_simp [s₆, hs5M],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, h0],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, h1],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hN],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hH],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hM],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hPB],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hB],
         by wram_simp [s₆, hs5P],
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁]; omega,
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.1,
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.2.1,
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.2.2,
         by wram_simp [s₆]; omega,
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁];
            rw [hend_eq]; exact hp2,
         by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hend_eq]; exact hCand⟩,
        by wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, hdEq]; omega⟩)
    hx₁_I
  obtain ⟨y, hy_exec, ⟨hMem, h0, h1, hN, hH, hM, hPB, hB, hP, _, hu1, _, hlEq, hp1, hp2,
    hCand⟩, hstop⟩ := hloop
  have hD0 : y.regs rD = 0 := by simp [Cond.holds_lt, h0] at hstop; omega
  have hl_pos : y.regs rL = pos := by simp only [hD0, pow_zero] at hp2; omega
  have hu_eq : y.regs rU = 2 ^ h + pos := by
    simp only [hD0, Nat.sub_zero, pow_zero, mul_one] at hu1 hlEq
    omega
  have hx₁D : x₁.regs rD = h := by wram_simp [x₁]
  have htot1 : ExecWithin w nextGePhase1Code x y (16 * h + 8) :=
    (ExecWithin.seq (ExecWithin.const hfit1)
      (ExecWithin.seq (ExecWithin.const hfit0)
        (ExecWithin.seq hcopyD
          (ExecWithin.seq (ExecWithin.const hfit0)
            (ExecWithin.seq (ExecWithin.const hfit0)
              (ExecWithin.seq (ExecWithin.const hfit0) hy_exec)))))).mono (by rw [hx₁D]; omega)
  refine ⟨y, htot1, hMem, ?_, hu_eq, ?_⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, h1, hN, hH, hM, hPB, hB, hP, hrZero, hrOne, hrH, hrM, hrPB, hrBase, hrPos]
  · rcases hCand with ⟨hcu0, hnone⟩ | ⟨hcu, hcd, h1', h2', h3', h4', h5', h6'⟩
    · left
      exact ⟨hcu0, fun i hi1 hi2 => hnone i (by rw [hl_pos, hD0, pow_zero]; exact hi1) hi2⟩
    · right
      refine ⟨hcu, hcd, h1', h2', h3', ?_, h5',
        fun i hi1 hi2 => h6' i (by rw [hl_pos, hD0, pow_zero]; exact hi1) hi2⟩
      rw [hl_pos, hD0, pow_zero] at h4'; omega

/-- Correctness of Phase 2 of `nextGeCode`. -/
private theorem execWithin_nextGePhase2 {w h powBase base : ℕ} {act : ℕ → Bool} {x : Data 18}
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hCD : x.regs rCandD ≤ h)
    (hCU1 : 2 ^ (h - x.regs rCandD) ≤ x.regs rCandU)
    (hCU2 : x.regs rCandU < 2 ^ (h - x.regs rCandD + 1))
    (hCL : x.regs rCandL = (x.regs rCandU - 2 ^ (h - x.regs rCandD)) * 2 ^ x.regs rCandD)
    (hPosSum : 0 < subtreeSum act (x.regs rCandL) (x.regs rCandD))
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w nextGePhase2Code x y (12 * h + 6) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      x.regs rCandL ≤ y.regs rAns ∧ y.regs rAns < 2 ^ h ∧
      act (y.regs rAns) = true ∧
      ∀ i, x.regs rCandL ≤ i → i < y.regs rAns → act i = false := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfitM : Fits w (2 ^ h) := hfit.of_le (by omega)
  let x₁ : Data 18 := ((x.set rU (x.regs rCandU)).set rL (x.regs rCandL)).set rD (x.regs rCandD)
  have hcopyL : ExecWithin (B := .standard) w ram[rL ← rCandL]
      (x.set rU (x.regs rCandU)) ((x.set rU (x.regs rCandU)).set rL (x.regs rCandL)) 1 := by
    have hCL' : (x.set rU (x.regs rCandU)).regs rCandL = x.regs rCandL := by wram_simp
    simpa [hCL'] using
      ExecWithin.copy (B := .standard) (w := w) (x := x.set rU (x.regs rCandU))
        (d := rL) (s := rCandL)
  have hcopyD : ExecWithin (B := .standard) w ram[rD ← rCandD]
      ((x.set rU (x.regs rCandU)).set rL (x.regs rCandL)) x₁ 1 := by
    have hCD' : ((x.set rU (x.regs rCandU)).set rL (x.regs rCandL)).regs rCandD =
        x.regs rCandD := by wram_simp
    simpa [x₁, hCD'] using
      ExecWithin.copy (B := .standard) (w := w)
        (x := (x.set rU (x.regs rCandU)).set rL (x.regs rCandL)) (d := rD) (s := rCandD)
  let I : Data 18 → Prop := fun s =>
    s.mem = x.mem ∧
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rN = x.regs rN ∧
    s.regs rH = h ∧ s.regs rM = 2 ^ h ∧ s.regs rPowBase = powBase ∧
    s.regs rBase = base ∧ s.regs rPos = x.regs rPos ∧
    s.regs rD ≤ h ∧
    2 ^ (h - s.regs rD) ≤ s.regs rU ∧ s.regs rU < 2 ^ (h - s.regs rD + 1) ∧
    s.regs rL = (s.regs rU - 2 ^ (h - s.regs rD)) * 2 ^ s.regs rD ∧
    x.regs rCandL ≤ s.regs rL ∧
    0 < subtreeSum act (s.regs rL) (s.regs rD) ∧
    ∀ i, x.regs rCandL ≤ i → i < s.regs rL → act i = false
  have hx₁_I : I x₁ := by
    refine ⟨by wram_simp [x₁],
      by wram_simp [x₁, hrZero],
      by wram_simp [x₁, hrOne],
      by wram_simp [x₁],
      by wram_simp [x₁, hrH],
      by wram_simp [x₁, hrM],
      by wram_simp [x₁, hrPB],
      by wram_simp [x₁, hrBase],
      by wram_simp [x₁],
      by wram_simp [x₁]; exact hCD,
      by wram_simp [x₁]; exact hCU1,
      by wram_simp [x₁]; exact hCU2,
      by wram_simp [x₁]; exact hCL,
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; exact hPosSum,
      fun i h1 h2 => by wram_simp [x₁] at h2; omega⟩
  let body2 : Code .standard 18 := ram[
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rU ← rU + rU;
    rTmp2 ← rBase + rU;
    rTmp2 ← *rTmp2;
    if rZero < rTmp2 then [
      rZero ← #0
    ] else [
      rU ← rU + rOne;
      rL ← rL + rTmp1
    ]
  ]
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt rZero rD) (body := body2)
    I (fun s => s.regs rD) (T := 10) (by
    intro s hIs hcond
    rcases hIs with ⟨hMem, h0, h1, hN, hH, hM, hPB, hB, hP, hDle, hu1, hu2, hlEq, hCLle,
      hPos, hAllF⟩
    have hDpos : 0 < s.regs rD := by simpa [Cond.holds_lt, h0] using hcond
    obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le' hDpos
    have hd_lt : d + 1 ≤ h := by omega
    have hch := child_bounds hd_lt (hdEq ▸ hu1) (hdEq ▸ hu2) (hdEq ▸ hlEq)
    have h2u_lt : 2 * s.regs rU + 1 < 2 * 2 ^ h := by
      have hpow : 2 ^ (h - d + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at hpow; omega
    have hfit_d : Fits w d := hfit.of_le (by have := lt_two_pow_self h; omega)
    have hfit_pbd : Fits w (powBase + d) := hfit.of_le (by omega)
    have hfit_2u : Fits w (s.regs rU + s.regs rU) := hfit.of_le (by omega)
    have hfit_2u1 : Fits w (s.regs rU + s.regs rU + 1) := hfit.of_le (by omega)
    have hfit_laddr : Fits w (base + (s.regs rU + s.regs rU)) := hfit.of_le (by omega)
    have hfit_rL : Fits w (s.regs rL + 2 ^ d) := by
      have hle : s.regs rL + 2 ^ d ≤ 2 ^ h := by
        have hdEq' : s.regs rD = d + 1 := hdEq
        have hu1' : 2 ^ (h - (d + 1)) ≤ s.regs rU := hdEq' ▸ hu1
        have hu2' : s.regs rU < 2 ^ (h - (d + 1) + 1) := hdEq' ▸ hu2
        have hlEq' : s.regs rL = (s.regs rU - 2 ^ (h - (d + 1))) * 2 ^ (d + 1) := hdEq' ▸ hlEq
        have h1' : (s.regs rU - 2 ^ (h - (d + 1))) + 1 ≤ 2 ^ (h - (d + 1)) := by
          have : 2 ^ (h - (d + 1) + 1) = 2 * 2 ^ (h - (d + 1)) := pow_succ' 2 _
          omega
        have hmul := Nat.mul_le_mul_right (2 ^ (d + 1)) h1'
        rw [Nat.add_mul, one_mul, ← pow_add, show h - (d + 1) + (d + 1) = h by omega] at hmul
        rw [hlEq']
        have h2d : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact hfitM.of_le hle
    have hlc : x.mem (base + (s.regs rU + s.regs rU)) = subtreeSum act (s.regs rL) d := by
      have := hSeg.apply (d := d) (by omega) hch.1.1 hch.1.2.1
      simpa [← two_mul, hch.1.2.2] using this
    let s₁ := s.set rD d
    let s₂ := s₁.set rTmp1 (powBase + d)
    let s₃ := s₂.set rTmp1 (2 ^ d)
    let s₄ := s₃.set rU (s.regs rU + s.regs rU)
    let s₅ := s₄.set rTmp2 (base + (s.regs rU + s.regs rU))
    let s₆ := s₅.set rTmp2 (subtreeSum act (s.regs rL) d)
    have hp2_1 : ExecWithin (B := .standard) w ram[rD ← rD - rOne] s s₁ 1 := by
      simpa [s₁, BinOp.eval, hdEq, h1] using
        ExecWithin.bin (w := w) (f := .sub) (d := rD) (i := rD) (j := rOne) (x := s)
          (by simpa [BinOp.eval, hdEq, h1] using hfit_d)
    have hp2_2 : ExecWithin (B := .standard) w ram[rTmp1 ← rPowBase + rD] s₁ s₂ 1 := by
      have h1PB : s₁.regs rPowBase = powBase := by wram_simp [s₁, hPB]
      have h1D : s₁.regs rD = d := by wram_simp [s₁]
      simpa [s₂, BinOp.eval, h1PB, h1D] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rPowBase) (j := rD) (x := s₁)
          (by simpa [BinOp.eval, h1PB, h1D] using hfit_pbd)
    have hp2_3 : ExecWithin (B := .standard) w ram[rTmp1 ← *rTmp1] s₂ s₃ 1 := by
      have h2A : s₂.regs rTmp1 = powBase + d := by wram_simp [s₂]
      have h2M : s₂.mem (powBase + d) = 2 ^ d := by
        wram_simp [s₂, s₁, hMem]; exact hPow.apply (by omega)
      simpa [s₃, h2A, h2M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₂) (d := rTmp1) (a := rTmp1)
    have hp2_4 : ExecWithin (B := .standard) w ram[rU ← rU + rU] s₃ s₄ 1 := by
      have h3U : s₃.regs rU = s.regs rU := by wram_simp [s₃, s₂, s₁]
      simpa [s₄, BinOp.eval, h3U] using
        ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rU) (x := s₃)
          (by simpa [BinOp.eval, h3U] using hfit_2u)
    have hp2_5 : ExecWithin (B := .standard) w ram[rTmp2 ← rBase + rU] s₄ s₅ 1 := by
      have h4B : s₄.regs rBase = base := by wram_simp [s₄, s₃, s₂, s₁, hB]
      have h4U : s₄.regs rU = s.regs rU + s.regs rU := by wram_simp [s₄]
      simpa [s₅, BinOp.eval, h4B, h4U] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp2) (i := rBase) (j := rU) (x := s₄)
          (by simpa [BinOp.eval, h4B, h4U] using hfit_laddr)
    have hp2_6 : ExecWithin (B := .standard) w ram[rTmp2 ← *rTmp2] s₅ s₆ 1 := by
      have h5A : s₅.regs rTmp2 = base + (s.regs rU + s.regs rU) := by
        wram_simp [s₅]
      have h5M : s₅.mem (base + (s.regs rU + s.regs rU)) = subtreeSum act (s.regs rL) d := by
        wram_simp [s₅, s₄, s₃, s₂, s₁, hMem]; exact hlc
      simpa [s₆, h5A, h5M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₅) (d := rTmp2) (a := rTmp2)
    have hs6Z : s₆.regs rZero = 0 := by
      wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, h0]
    have hs6T2 : s₆.regs rTmp2 = subtreeSum act (s.regs rL) d := by wram_simp [s₆]
    by_cases hlc_pos : 0 < subtreeSum act (s.regs rL) d
    · let s₇ := s₆.set rZero 0
      have hbr : ExecWithin (B := .standard) w
          ram[if rZero < rTmp2 then [rZero ← #0] else [rU ← rU + rOne; rL ← rL + rTmp1]]
          s₆ s₇ 4 :=
        (ExecWithin.branch_pos (by simp [Cond.holds_lt, hs6Z, hs6T2, hlc_pos])
          (ExecWithin.const hfit0)).mono (by omega)
      have hbody2 : ExecWithin w body2 s s₇ 10 :=
        (hp2_1.seq (hp2_2.seq (hp2_3.seq (hp2_4.seq (hp2_5.seq (hp2_6.seq hbr)))))).mono
          (by omega)
      refine ⟨s₇, hbody2,
        ⟨by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hMem],
         by wram_simp [s₇],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hP],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.1.1,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.1.2.1,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.1.2.2,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hCLle,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁];
            exact hlc_pos,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hAllF⟩,
        by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hdEq]; omega⟩
    · have hlc0 : subtreeSum act (s.regs rL) d = 0 := by omega
      have hrc_pos : 0 < subtreeSum act (s.regs rL + 2 ^ d) d := by
        rw [hdEq, subtreeSum_succ] at hPos; omega
      have hleft_false : ∀ i, s.regs rL ≤ i → i < s.regs rL + 2 ^ d → act i = false :=
        (subtreeSum_eq_zero_iff act (s.regs rL) d).mp hlc0
      let s₇ := (s₆.set rU (s.regs rU + s.regs rU + 1)).set rL (s.regs rL + 2 ^ d)
      have hbr : ExecWithin (B := .standard) w
          ram[if rZero < rTmp2 then [rZero ← #0] else [rU ← rU + rOne; rL ← rL + rTmp1]]
          s₆ s₇ 4 := by
        refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hs6Z, hs6T2, hlc_pos])
          (T := 1 + 1) ?_).mono (by omega)
        refine ExecWithin.seq (y := s₆.set rU (s.regs rU + s.regs rU + 1)) ?_ ?_
        · have h6U : s₆.regs rU = s.regs rU + s.regs rU := by
            wram_simp [s₆, s₅, s₄]
          have h6One : s₆.regs rOne = 1 := by
            wram_simp [s₆, s₅, s₄, s₃, s₂, s₁, h1]
          simpa [BinOp.eval, h6U, h6One] using
            ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rOne) (x := s₆)
              (by simpa [BinOp.eval, h6U, h6One] using hfit_2u1)
        · have h7L : (s₆.set rU (s.regs rU + s.regs rU + 1)).regs rL = s.regs rL := by
            wram_simp [s₆, s₅, s₄, s₃, s₂, s₁]
          have h7T1 : (s₆.set rU (s.regs rU + s.regs rU + 1)).regs rTmp1 = 2 ^ d := by
            wram_simp [s₆, s₅, s₄, s₃]
          simpa [s₇, BinOp.eval, h7L, h7T1] using
            ExecWithin.bin (w := w) (f := .add) (d := rL) (i := rL) (j := rTmp1)
              (x := s₆.set rU (s.regs rU + s.regs rU + 1))
              (by simpa [BinOp.eval, h7L, h7T1] using hfit_rL)
      have hbody2 : ExecWithin w body2 s s₇ 10 :=
        (hp2_1.seq (hp2_2.seq (hp2_3.seq (hp2_4.seq (hp2_5.seq (hp2_6.seq hbr)))))).mono
          (by omega)
      refine ⟨s₇, hbody2,
        ⟨by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hMem],
         by wram_simp [s₇, hs6Z],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hP],
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.1,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.2.1,
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul];
            exact hch.2.2.2,
         by wram_simp [s₇]; exact Nat.le_trans hCLle (Nat.le_add_right _ _),
         by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁];
            exact hrc_pos,
         fun i hi1 hi2 => by
           wram_simp [s₇] at hi2
           by_cases hlt' : i < s.regs rL
           · exact hAllF i hi1 hlt'
           · exact hleft_false i (by omega) hi2⟩,
        by wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hdEq]; omega⟩)
    hx₁_I
  obtain ⟨y₀, hy₀_exec, ⟨hMem, h0, h1, hN, hH, hM, hPB, hB, hP, _, hu1, hu2, hlEq, hCLle,
    hPos, hAllF⟩, hstop⟩ := hloop
  have hD0 : y₀.regs rD = 0 := by simp [Cond.holds_lt, h0] at hstop; omega
  have hact_yL : act (y₀.regs rL) = true := by
    rw [hD0, subtreeSum_zero] at hPos
    cases hb : act (y₀.regs rL)
    · simp [hb] at hPos
    · rfl
  have hyL_lt : y₀.regs rL < 2 ^ h := by
    rw [hD0, Nat.sub_zero] at hu2
    rw [hD0, Nat.sub_zero, pow_zero, mul_one] at hlEq
    rw [pow_succ'] at hu2; omega
  let y := y₀.set rAns (y₀.regs rL)
  have hpost : ExecWithin (B := .standard) w ram[rAns ← rL] y₀ y 1 := ExecWithin.copy
  have hx₁D : x₁.regs rD ≤ h := by wram_simp [x₁]; exact hCD
  have htot2 : ExecWithin w nextGePhase2Code x y (12 * h + 6) :=
    (ExecWithin.seq ExecWithin.copy
      (ExecWithin.seq hcopyL (ExecWithin.seq hcopyD (hy₀_exec.seq hpost)))).mono (by
        have hmul := Nat.mul_le_mul_right 12 hx₁D
        omega)
  refine ⟨y, htot2, by wram_simp [y, hMem], ?_,
    by wram_simp [y]; exact hCLle,
    by wram_simp [y]; exact hyL_lt,
    by wram_simp [y]; exact hact_yL,
    by wram_simp [y]; exact hAllF⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    wram_simp [y, h0, h1, hN, hH, hM, hPB, hB, hP, hrZero, hrOne, hrH, hrM, hrPB, hrBase]

/-- Full correctness and `O(h + 1)` time bound for `nextGeCode`. -/
theorem execWithin_nextGe {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 18}
    (hw : 1 ≤ w) (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hrPos : x.regs rPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w nextGeCode x y (28 * h + 22) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      y.regs rAns = nextGeSpec act (2 ^ h) pos := by
  by_cases hpos : pos < 2 ^ h
  · obtain ⟨y₁, hy₁_exec, hMem₁, hPres₁, hu₁, hCand⟩ :=
      execWithin_nextGePhase1 hw hpos hdisj hfit hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg
    have hZ₁ : y₁.regs rZero = 0 := (hPres₁ rZero (by simp)).trans hrZero
    have hOne₁ : y₁.regs rOne = 1 := (hPres₁ rOne (by simp)).trans hrOne
    have hH₁ : y₁.regs rH = h := (hPres₁ rH (by simp)).trans hrH
    have hM₁ : y₁.regs rM = 2 ^ h := (hPres₁ rM (by simp)).trans hrM
    have hPB₁ : y₁.regs rPowBase = powBase := (hPres₁ rPowBase (by simp)).trans hrPB
    have hB₁ : y₁.regs rBase = base := (hPres₁ rBase (by simp)).trans hrBase
    have hP₁ : y₁.regs rPos = pos := (hPres₁ rPos (by simp)).trans hrPos
    have hleaf_mem : y₁.mem (base + (2 ^ h + pos)) = subtreeSum act pos 0 := by
      rw [hMem₁]
      have h1 : 2 ^ (h - 0) ≤ 2 ^ h + pos := by simp
      have h2 : 2 ^ h + pos < 2 ^ (h - 0 + 1) := by rw [Nat.sub_zero, pow_succ']; omega
      simpa using hSeg.apply (d := 0) (Nat.zero_le h) h1 h2
    have hfit_leaf : Fits w (base + (2 ^ h + pos)) := hfit.of_le (by omega)
    let y₂ := y₁.set rTmp1 (base + (2 ^ h + pos))
    let y₃ := y₂.set rTmp1 (subtreeSum act pos 0)
    have hchk1 : ExecWithin (B := .standard) w ram[rTmp1 ← rBase + rU] y₁ y₂ 1 := by
      simpa [y₂, BinOp.eval, hB₁, hu₁] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rBase) (j := rU) (x := y₁)
          (by simpa [BinOp.eval, hB₁, hu₁] using hfit_leaf)
    have hchk2 : ExecWithin (B := .standard) w ram[rTmp1 ← *rTmp1] y₂ y₃ 1 := by
      have hy2A : y₂.regs rTmp1 = base + (2 ^ h + pos) := by wram_simp [y₂]
      have hy2M : y₂.mem (base + (2 ^ h + pos)) = subtreeSum act pos 0 := by
        wram_simp [y₂, hleaf_mem]
      simpa [y₃, hy2A, hy2M] using
        ExecWithin.load (B := .standard) (w := w) (x := y₂) (d := rTmp1) (a := rTmp1)
    have hZ₃ : y₃.regs rZero = 0 := by wram_simp [y₃, y₂, hZ₁]
    have hT₃ : y₃.regs rTmp1 = subtreeSum act pos 0 := by wram_simp [y₃]
    cases hact_p : act pos with
    | true =>
      have hpos0 : 0 < subtreeSum act pos 0 := by simp [subtreeSum_zero, hact_p]
      let y := y₃.set rAns pos
      have hbr_leaf : ExecWithin (B := .standard) w
          ram[if rZero < rTmp1 then [rAns ← rPos] else
            [if rZero < rCandU then [⟪nextGePhase2Code⟫] else [rAns ← rM]]] y₃ y (12 * h + 11) := by
        refine (ExecWithin.branch_pos (by simp [Cond.holds_lt, hZ₃, hT₃, hpos0]) (T := 1) ?_).mono
          (by omega)
        have hP₃ : y₃.regs rPos = pos := by wram_simp [y₃, y₂, hP₁]
        simpa [y, hP₃] using
          ExecWithin.copy (B := .standard) (w := w) (x := y₃) (d := rAns) (s := rPos)
      have htot : ExecWithin w nextGeCode x y (28 * h + 22) :=
        (ExecWithin.branch_pos (by simp [Cond.holds_lt, hrPos, hrM, hpos])
          (hy₁_exec.seq (hchk1.seq (hchk2.seq hbr_leaf)))).mono (by omega)
      refine ⟨y, htot, by wram_simp [y, y₃, y₂, hMem₁], ?_, ?_⟩
      · intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (wram_simp [y, y₃, y₂]; exact hPres₁ _ (by simp))
      · wram_simp [y]
        exact (nextGeSpec_eq_of_found le_rfl hpos hact_p (fun i h1 h2 => by omega)).symm
    | false =>
      have hpos0 : ¬ 0 < subtreeSum act pos 0 := by simp [subtreeSum_zero, hact_p]
      rcases hCand with ⟨hcu0, hnone⟩ | ⟨hcu, hcd, h1', h2', h3', h4', h5', h6'⟩
      · let y := y₃.set rAns (2 ^ h)
        have hCU₃ : y₃.regs rCandU = 0 := by wram_simp [y₃, y₂, hcu0]
        have hM₃ : y₃.regs rM = 2 ^ h := by wram_simp [y₃, y₂, hM₁]
        have hbr_leaf : ExecWithin (B := .standard) w
            ram[if rZero < rTmp1 then [rAns ← rPos] else
              [if rZero < rCandU then [⟪nextGePhase2Code⟫] else [rAns ← rM]]] y₃ y
              (12 * h + 11) := by
          refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hZ₃, hT₃, hpos0])
            (T := 3) ?_).mono (by omega)
          refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hZ₃, hCU₃])
            (T := 1) ?_).mono (by omega)
          simpa [y, hM₃] using
            ExecWithin.copy (B := .standard) (w := w) (x := y₃) (d := rAns) (s := rM)
        have htot : ExecWithin w nextGeCode x y (28 * h + 22) :=
          (ExecWithin.branch_pos (by simp [Cond.holds_lt, hrPos, hrM, hpos])
            (hy₁_exec.seq (hchk1.seq (hchk2.seq hbr_leaf)))).mono (by omega)
        refine ⟨y, htot, by wram_simp [y, y₃, y₂, hMem₁], ?_, ?_⟩
        · intro r hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (wram_simp [y, y₃, y₂]; exact hPres₁ _ (by simp))
        · wram_simp [y]
          refine (nextGeSpec_eq_M_of_none (fun i hi1 hi2 => ?_)).symm
          rcases eq_or_lt_of_le hi1 with rfl | hgt
          · exact hact_p
          · exact hnone i (by omega) hi2
      · have hMem₃ : y₃.mem = x.mem := by wram_simp [y₃, y₂, hMem₁]
        have hCU₃ : y₃.regs rCandU = y₁.regs rCandU := by wram_simp [y₃, y₂]
        have hCL₃ : y₃.regs rCandL = y₁.regs rCandL := by wram_simp [y₃, y₂]
        have hCD₃ : y₃.regs rCandD = y₁.regs rCandD := by wram_simp [y₃, y₂]
        obtain ⟨y, hy_exec, hMem_y, hPres_y, hAns_ge, hAns_lt, hAns_act, hAns_min⟩ :=
          execWithin_nextGePhase2 (x := y₃) hdisj hfit hZ₃
            (by wram_simp [y₃, y₂, hOne₁])
            (by wram_simp [y₃, y₂, hH₁])
            (by wram_simp [y₃, y₂, hM₁])
            (by wram_simp [y₃, y₂, hPB₁])
            (by wram_simp [y₃, y₂, hB₁])
            (hCD₃ ▸ hcd) (hCU₃ ▸ hCD₃ ▸ h1') (hCU₃ ▸ hCD₃ ▸ h2')
            (hCL₃ ▸ hCU₃ ▸ hCD₃ ▸ h3') (hCL₃ ▸ hCD₃ ▸ h5')
            (hMem₃ ▸ hPow) (hMem₃ ▸ hSeg)
        have hbr_leaf : ExecWithin (B := .standard) w
            ram[if rZero < rTmp1 then [rAns ← rPos] else
              [if rZero < rCandU then [⟪nextGePhase2Code⟫] else [rAns ← rM]]] y₃ y
              (12 * h + 11) := by
          refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hZ₃, hT₃, hpos0])
            (T := 12 * h + 8) ?_).mono (by omega)
          exact (ExecWithin.branch_pos (by simp [Cond.holds_lt, hZ₃, hCU₃, hcu]) hy_exec).mono
            (by omega)
        have htot : ExecWithin w nextGeCode x y (28 * h + 22) :=
          (ExecWithin.branch_pos (by simp [Cond.holds_lt, hrPos, hrM, hpos])
            (hy₁_exec.seq (hchk1.seq (hchk2.seq hbr_leaf)))).mono (by omega)
        refine ⟨y, htot, hMem_y.trans hMem₃, ?_, ?_⟩
        · intro r hr
          rw [hPres_y r hr]
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (wram_simp [y₃, y₂]; exact hPres₁ _ (by simp))
        · rw [hCL₃] at hAns_ge hAns_min
          refine (nextGeSpec_eq_of_found (by omega) hAns_lt hAns_act (fun i hi1 hi2 => ?_)).symm
          rcases eq_or_lt_of_le hi1 with rfl | hgt
          · exact hact_p
          · by_cases hlt' : i < y₁.regs rCandL
            · exact h6' i (by omega) hlt'
            · exact hAns_min i (by omega) hi2
  · let y := x.set rAns (2 ^ h)
    have htot : ExecWithin w nextGeCode x y (28 * h + 22) := by
      refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hrPos, hrM, hpos])
        (T := 1) ?_).mono (by omega)
      simpa [y, hrM] using
        ExecWithin.copy (B := .standard) (w := w) (x := x) (d := rAns) (s := rM)
    refine ⟨y, htot, by wram_simp [y], ?_, ?_⟩
    · intro r hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        wram_simp [y]
    · wram_simp [y]
      exact (nextGeSpec_eq_M_of_none (fun i h1 h2 => by omega)).symm

end Papers.arxiv_2208_14729
