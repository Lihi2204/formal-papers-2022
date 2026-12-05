module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityIntervals
public import Papers.arxiv_2206_02396.VisibilityHorizMain

/-!
# Pairwise Visible Intervals Between Finer Cells (Unnamed Lemma at `main.tex:544-546`)

This module assembles the pure Real-RAM (`Stmt false`) program `pairCellVisibilityProg` from the
interval-extraction (`VisibilityIntervals`), horizontal-vs-point (`VisibilitySweep`), and
horizontal-vs-horizontal (`VisibilityHorizMain`) subroutines, proving the Unnamed Visibility Lemma
at `main.tex:544-546` of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.copyIntervalRangeStmt`: copies a side's maximal intervals into the
  cell's flattened output arrays.
* `Papers.arxiv_2206_02396.pairCellVisibilityProg`: pure `Stmt false` Real-RAM program computing
  all maximal terrain intervals on both finer cells and all mutually visible interval pairs.

## Main results

* `Papers.arxiv_2206_02396.lemma_pairwise_visible_intervals`: Unnamed Lemma (`main.tex:544-546`)
  — exact deduplicated computation of all maximal terrain intervals on two finer cells `c₁, c₂`
  and all pairwise visible interval pairs in `O(n log² n)` time (achieved in linear `O(n)` time)
  and `O(n)` space on the pure algebraic Real-RAM (`Stmt false`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Interval-Range Packing Subroutine (`copyIntervalRangeStmt`) -/

/-- Copy `cnt = regN cntReg` intervals from `(arrR srcL, arrR srcR)` into
`(arrR dstL, arrR dstR)` starting at offset `regN dstOffReg`, tagging `arrN dstSide` with
`sideCode`, and advance `regN dstOffReg` by `cnt`. Uses scratch `regN 16`. -/
@[expose] def copyIntervalRangeStmt (srcL srcR dstL dstR dstSide : Fin 16)
    (sideCode : ℕ) (cntReg dstOffReg : Fin 32) : Stmt false :=
  .seq (Stmt.forRange 16 (.const 0) (.reg cntReg) (seqList [
      .storeR dstL (.add (.reg dstOffReg) (.reg 16)) (.load srcL (.reg 16)),
      .storeR dstR (.add (.reg dstOffReg) (.reg 16)) (.load srcR (.reg 16)),
      .storeN dstSide (.add (.reg dstOffReg) (.reg 16)) (.const sideCode)
    ]))
    (.setN dstOffReg (.add (.reg dstOffReg) (.reg cntReg)))

theorem exec_copyIntervalRangeStmt (srcL srcR dstL dstR dstSide : Fin 16)
    (sideCode : ℕ) (cntReg dstOffReg : Fin 32)
    (hcntR : cntReg.val < 16) (hoffR : dstOffReg.val < 16) (_ : dstOffReg ≠ cntReg)
    (hdstLR : dstL ≠ dstR) (hL_sL : dstL ≠ srcL) (hL_sR : dstL ≠ srcR)
    (hR_sL : dstR ≠ srcL) (hR_sR : dstR ≠ srcR) (σ₀ : RealRAMState) :
    let off₀ := σ₀.regN dstOffReg
    let cnt := σ₀.regN cntReg
    ∃ σ' t, Exec (copyIntervalRangeStmt srcL srcR dstL dstR dstSide sideCode cntReg dstOffReg)
        σ₀ σ' t ∧
      σ'.regN dstOffReg = off₀ + cnt ∧
      (∀ k < off₀, σ'.arrR dstL k = σ₀.arrR dstL k ∧ σ'.arrR dstR k = σ₀.arrR dstR k ∧
        σ'.arrN dstSide k = σ₀.arrN dstSide k) ∧
      (∀ i < cnt, σ'.arrR dstL (off₀ + i) = σ₀.arrR srcL i ∧
        σ'.arrR dstR (off₀ + i) = σ₀.arrR srcR i ∧ σ'.arrN dstSide (off₀ + i) = sideCode) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ dstOffReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ dstL → id ≠ dstR →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ dstSide →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR dstL ≤ max (σ₀.highR dstL) (off₀ + cnt) ∧
      σ'.highR dstR ≤ max (σ₀.highR dstR) (off₀ + cnt) ∧
      σ'.highN dstSide ≤ max (σ₀.highN dstSide) (off₀ + cnt) ∧
      t ≤ 32 * cnt + 20 := by
  intro off₀ cnt
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    (∀ k < off₀, σ.arrR dstL k = σ₀.arrR dstL k ∧ σ.arrR dstR k = σ₀.arrR dstR k ∧
      σ.arrN dstSide k = σ₀.arrN dstSide k) ∧
    (∀ i < j, σ.arrR dstL (off₀ + i) = σ₀.arrR srcL i ∧
      σ.arrR dstR (off₀ + i) = σ₀.arrR srcR i ∧ σ.arrN dstSide (off₀ + i) = sideCode) ∧
    (∀ r : Fin 32, r.val < 16 → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
    (∀ id : Fin 16, id ≠ dstL → id ≠ dstR →
      σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    (∀ id : Fin 16, id ≠ dstSide →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highR dstL ≤ max (σ₀.highR dstL) (off₀ + j) ∧
    σ.highR dstR ≤ max (σ₀.highR dstR) (off₀ + j) ∧
    σ.highN dstSide ≤ max (σ₀.highN dstSide) (off₀ + j)
  obtain ⟨σ₁, tF, heF, hI₁, _, htF⟩ :=
    exec_forRange (b := false) (r := 16) (lo := .const 0) (hi := .reg cntReg)
      (body := seqList [
        .storeR dstL (.add (.reg dstOffReg) (.reg 16)) (.load srcL (.reg 16)),
        .storeR dstR (.add (.reg dstOffReg) (.reg 16)) (.load srcR (.reg 16)),
        .storeN dstSide (.add (.reg dstOffReg) (.reg 16)) (.const sideCode)
      ]) Inv 20 σ₀ (by simp [evalN]) (by simp [evalN, show cntReg ≠ 16 by omega])
      ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ h ↦ by simp [evalN] at h,
        fun r hr ↦ by simp [show r ≠ 16 by omega], fun _ _ ↦ rfl,
        fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
      (fun j σ _ _ hj_reg _ hI ↦ by
        obtain ⟨hkeep, hcopy, hN, hR, hAR, hAN, hHL, hHR, hHS⟩ := hI
        have hoff_s : σ.regN dstOffReg = off₀ := hN dstOffReg hoffR
        have hsL : σ.arrR srcL j = σ₀.arrR srcL j := congrFun (hAR srcL hL_sL.symm hR_sL.symm).1 j
        have hsR : σ.arrR srcR j = σ₀.arrR srcR j := congrFun (hAR srcR hL_sR.symm hR_sR.symm).1 j
        let s1 := σ.writeArrR dstL (off₀ + j) (σ₀.arrR srcL j)
        let s2 := s1.writeArrR dstR (off₀ + j) (σ₀.arrR srcR j)
        let s3 := s2.writeArrN dstSide (off₀ + j) sideCode
        have e1 : Exec (b := false)
            (.storeR dstL (.add (.reg dstOffReg) (.reg 16)) (.load srcL (.reg 16))) σ s1 6 := by
          have hi : evalN (.add (.reg dstOffReg) (.reg 16)) σ = off₀ + j := by
            simp [evalN, hoff_s, hj_reg]
          have hv : evalR (.load srcL (.reg 16)) σ = σ₀.arrR srcL j := by
            simp [evalR, evalN, hj_reg, hsL]
          dsimp only [s1]; rw [← hi, ← hv]; exact .storeR _ _ _ _
        have e2 : Exec (b := false)
            (.storeR dstR (.add (.reg dstOffReg) (.reg 16)) (.load srcR (.reg 16))) s1 s2 6 := by
          have hi : evalN (.add (.reg dstOffReg) (.reg 16)) s1 = off₀ + j := by
            simp [evalN, s1, hoff_s, hj_reg]
          have hv : evalR (.load srcR (.reg 16)) s1 = σ₀.arrR srcR j := by
            simp [evalR, evalN, s1, hj_reg, RealRAMState.writeArrR_arrR_ne_id _ hL_sR.symm, hsR]
          dsimp only [s2]; rw [← hi, ← hv]; exact .storeR _ _ _ _
        have e3 : Exec (b := false)
            (.storeN dstSide (.add (.reg dstOffReg) (.reg 16)) (.const sideCode)) s2 s3 5 := by
          have hi : evalN (.add (.reg dstOffReg) (.reg 16)) s2 = off₀ + j := by
            simp [evalN, s2, s1, hoff_s, hj_reg]
          dsimp only [s3]; rw [← hi]; exact .storeN _ _ _ _
        have hkeep' : ∀ k < off₀, s3.arrR dstL k = σ₀.arrR dstL k ∧
            s3.arrR dstR k = σ₀.arrR dstR k ∧ s3.arrN dstSide k = σ₀.arrN dstSide k :=
          fun k hk ↦ by
            have hne : k ≠ off₀ + j := by omega
            simp only [s3, s2, s1, RealRAMState.writeArrN_arrR,
              RealRAMState.writeArrR_arrR_ne_id _ hdstLR,
              RealRAMState.writeArrR_arrR_ne_id _ hdstLR.symm,
              RealRAMState.writeArrR_arrR_ne_idx _ _ hne, RealRAMState.writeArrR_arrN,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hne]
            exact hkeep k hk
        have hcopy' : ∀ i < j + 1, s3.arrR dstL (off₀ + i) = σ₀.arrR srcL i ∧
            s3.arrR dstR (off₀ + i) = σ₀.arrR srcR i ∧ s3.arrN dstSide (off₀ + i) = sideCode :=
          fun i hi ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hne : off₀ + i ≠ off₀ + j := by omega
              simp only [s3, s2, s1, RealRAMState.writeArrN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ hdstLR,
                RealRAMState.writeArrR_arrR_ne_id _ hdstLR.symm,
                RealRAMState.writeArrR_arrR_ne_idx _ _ hne, RealRAMState.writeArrR_arrN,
                RealRAMState.writeArrN_arrN_ne_idx _ _ hne]
              exact hcopy i hlt
            · simp only [s3, s2, s1, RealRAMState.writeArrN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ hdstLR, RealRAMState.writeArrR_arrR_self,
                RealRAMState.writeArrN_arrN_self, and_self]
        refine ⟨s3, 17, .seq e1 (.seq e2 e3), by omega, by simp [s3, s2, s1, hj_reg],
          by simp [evalN, s3, s2, s1, hN cntReg hcntR],
          by simp [evalN, s3, s2, s1, show cntReg ≠ 16 by omega, hN cntReg hcntR],
          ⟨hkeep', hcopy', fun r hr ↦ by simp [show r ≠ 16 by omega, s3, s2, s1, hN r hr],
            hR,
            fun id h1 h2 ↦ ⟨funext fun z ↦ by
              simp only [RealRAMState.writeRegN_arrR, s3, s2, s1, RealRAMState.writeArrN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ h2, RealRAMState.writeArrR_arrR_ne_id _ h1]
              exact congrFun (hAR id h1 h2).1 z,
              by simp only [RealRAMState.writeRegN_highR, s3, s2, s1, RealRAMState.writeArrN_highR,
                  RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeArrR_highR_ne _ h1]
                 exact (hAR id h1 h2).2⟩,
            fun id h1 ↦ ⟨funext fun z ↦ by
              simp only [RealRAMState.writeRegN_arrN, s3, s2, s1,
                RealRAMState.writeArrN_arrN_ne_id _ h1, RealRAMState.writeArrR_arrN]
              exact congrFun (hAN id h1).1 z,
              by simp only [RealRAMState.writeRegN_highN, s3, s2, s1,
                  RealRAMState.writeArrN_highN_ne _ h1, RealRAMState.writeArrR_highN]
                 exact (hAN id h1).2⟩,
            by simp only [RealRAMState.writeRegN_highR, s3, s2, s1, RealRAMState.writeArrN_highR,
                RealRAMState.writeArrR_highR_ne _ hdstLR, RealRAMState.writeArrR_highR_self]
               exact max_le (hHL.trans (max_le_max_left _ (by omega))) (by omega),
            by simp only [RealRAMState.writeRegN_highR, s3, s2, s1, RealRAMState.writeArrN_highR,
                RealRAMState.writeArrR_highR_self, RealRAMState.writeArrR_highR_ne _ hdstLR.symm]
               exact max_le (hHR.trans (max_le_max_left _ (by omega))) (by omega),
            by simp only [RealRAMState.writeRegN_highN, s3, s2, s1,
                RealRAMState.writeArrN_highN_self, RealRAMState.writeArrR_highN]
               exact max_le (hHS.trans (max_le_max_left _ (by omega))) (by omega)⟩⟩)
  obtain ⟨hkeep, hcopy, hN, hR, hAR, hAN, hHL, hHR, hHS⟩ := hI₁
  let σ' := σ₁.writeRegN dstOffReg (off₀ + cnt)
  have he_add : Exec (b := false) (.setN dstOffReg (.add (.reg dstOffReg) (.reg cntReg)))
      σ₁ σ' 4 := by
    have hv : evalN (.add (.reg dstOffReg) (.reg cntReg)) σ₁ = off₀ + cnt := by
      simp [evalN, hN dstOffReg hoffR, hN cntReg hcntR, off₀, cnt]
    dsimp only [σ']; rw [← hv]; exact .setN _ _ _
  simp only [evalN, Nat.sub_zero] at hkeep hcopy hHL hHR hHS htF
  refine ⟨σ', tF + 4, .seq heF he_add, by simp [σ'], hkeep, hcopy,
    fun r hr hne ↦ by simp [σ', hne, hN r hr], hR, hAR, hAN, hHL, hHR, hHS, ?_⟩
  simp only [costN] at htF
  omega

/-! ## Side-Pair Visibility Subroutines & Full Program (`pairCellVisibilityProg`) -/

/-- Horizontal–horizontal side-pair visibility subroutine: tests all pairs between horizontal
side 1 (`y1Reg, in1L, in1R, cnt1Reg, base1Expr`) and horizontal side 2
(`y2Reg, in2L, in2R, cnt2Reg, base2Expr`), appending `(i, j)` to `(arrN 2, arrN 3)` with
counter `regN 3`. Expects `regR 14 = T.leftX`, `regR 15 = T.rightX`. -/
@[expose] def hhSidePairStmt (y1Reg y2Reg : Fin 32) (in1L in1R in2L in2R : Fin 16)
    (cnt1Reg cnt2Reg : Fin 32) (base1Expr base2Expr : NExpr) : Stmt false :=
  Stmt.ifThen (.band (.nlt (.const 0) (.reg cnt1Reg)) (.nlt (.const 0) (.reg cnt2Reg)))
    (seqList [
      .setN 12 base1Expr,
      .setN 13 base2Expr,
      .ite (.rle (.reg y1Reg) (.reg y2Reg))
        (.seq (horizIntervalsStmt y1Reg 14 15 14 15 14)
              (horizHorizVisOrderedStmt y1Reg y2Reg in1L in1R in2L in2R 14 15
                cnt1Reg cnt2Reg 14 12 13 false 2 3 3))
        (.seq (horizIntervalsStmt y2Reg 14 15 14 15 14)
              (horizHorizVisOrderedStmt y2Reg y1Reg in2L in2R in1L in1R 14 15
                cnt2Reg cnt1Reg 14 12 13 true 2 3 3))
    ])

/-- Horizontal–vertical (or vertical–horizontal when `swapEmit = true`) side-pair visibility
subroutine. -/
@[expose] def hvSidePairStmt (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16)
    (cntReg flagReg : Fin 32) (base1Expr base2Expr : NExpr) (swapEmit : Bool) : Stmt false :=
  Stmt.ifThen (.neq (.reg flagReg) (.const 1))
    (seqList [
      .setN 12 base1Expr,
      .setN 13 base2Expr,
      horizPointVisStmt yReg qxReg qyReg inL inR cntReg 12 13 swapEmit 2 3 3
    ])

/-- Vertical–vertical side-pair visibility subroutine. -/
@[expose] def vvSidePairStmt (f1Reg f2Reg x1Reg y1Reg x2Reg y2Reg : Fin 32)
    (base1Expr base2Expr : NExpr) : Stmt false :=
  Stmt.ifThen (.band (.neq (.reg f1Reg) (.const 1)) (.neq (.reg f2Reg) (.const 1)))
    (seqList [
      ptVisibleStmt x1Reg y1Reg x2Reg y2Reg 15,
      Stmt.ifThen (.neq (.reg 15) (.const 1)) (seqList [
        .storeN 2 (.reg 3) base1Expr,
        .storeN 3 (.reg 3) base2Expr,
        .setN 3 (.add (.reg 3) (.const 1))
      ])
    ])

/-- Phase 1 of `pairCellVisibilityProg`: extracts all maximal terrain intervals on all 4 sides of
`c₁` and `c₂`, packing them into `(arrN 0, arrR 2, arrR 3)` (`0..N₁-1`) and
`(arrN 1, arrR 4, arrR 5)` (`0..N₂-1`). -/
@[expose] def extractCellIntervalsStmt : Stmt false :=
  seqList [
    .setR 6 (.add (.reg 0) (.reg 2)),
    .setR 7 (.add (.reg 1) (.reg 2)),
    .setR 8 (.add (.reg 3) (.reg 5)),
    .setR 9 (.add (.reg 4) (.reg 5)),
    .setR 14 (.load 0 (.const 0)),
    .setR 15 (.load 0 (.reg 0)),
    .setN 1 (.const 0),
    .setN 2 (.const 0),
    .setN 3 (.const 0),
    -- `c₁` sides 0, 1, 2, 3:
    horizIntervalsStmt 1 0 6 6 7 4,
    copyIntervalRangeStmt 6 7 2 3 0 0 4 1,
    horizIntervalsStmt 7 0 6 8 9 5,
    copyIntervalRangeStmt 8 9 2 3 0 1 5 1,
    vertIntervalStmt 0 1 7 14 15 8,
    .setR 10 (.load 14 (.const 0)),
    copyIntervalRangeStmt 14 15 2 3 0 2 8 1,
    vertIntervalStmt 6 1 7 14 15 9,
    .setR 11 (.load 14 (.const 0)),
    copyIntervalRangeStmt 14 15 2 3 0 3 9 1,
    -- `c₂` sides 0, 1, 2, 3:
    horizIntervalsStmt 4 3 8 10 11 6,
    copyIntervalRangeStmt 10 11 4 5 1 0 6 2,
    horizIntervalsStmt 9 3 8 12 13 7,
    copyIntervalRangeStmt 12 13 4 5 1 1 7 2,
    vertIntervalStmt 3 4 9 14 15 10,
    .setR 12 (.load 14 (.const 0)),
    copyIntervalRangeStmt 14 15 4 5 1 2 10 2,
    vertIntervalStmt 8 4 9 14 15 11,
    .setR 13 (.load 14 (.const 0)),
    copyIntervalRangeStmt 14 15 4 5 1 3 11 2
  ]

/-- Phase 2 of `pairCellVisibilityProg`: runs all 16 side-pair visibility checks. -/
@[expose] def pairAllSidesVisStmt : Stmt false :=
  let b1_0 : NExpr := .const 0
  let b1_1 : NExpr := .reg 4
  let b1_2 : NExpr := .add (.reg 4) (.reg 5)
  let b1_3 : NExpr := .add (.add (.reg 4) (.reg 5)) (.reg 8)
  let b2_0 : NExpr := .const 0
  let b2_1 : NExpr := .reg 6
  let b2_2 : NExpr := .add (.reg 6) (.reg 7)
  let b2_3 : NExpr := .add (.add (.reg 6) (.reg 7)) (.reg 10)
  seqList [
    -- 4 Horizontal–Horizontal pairs:
    hhSidePairStmt 1 4 6 7 10 11 4 6 b1_0 b2_0,
    hhSidePairStmt 1 9 6 7 12 13 4 7 b1_0 b2_1,
    hhSidePairStmt 7 4 8 9 10 11 5 6 b1_1 b2_0,
    hhSidePairStmt 7 9 8 9 12 13 5 7 b1_1 b2_1,
    -- 4 Horizontal(`c₁`)–Vertical(`c₂`) pairs:
    hvSidePairStmt 1 3 12 6 7 4 10 b1_0 b2_2 false,
    hvSidePairStmt 1 8 13 6 7 4 11 b1_0 b2_3 false,
    hvSidePairStmt 7 3 12 8 9 5 10 b1_1 b2_2 false,
    hvSidePairStmt 7 8 13 8 9 5 11 b1_1 b2_3 false,
    -- 4 Vertical(`c₁`)–Horizontal(`c₂`) pairs:
    hvSidePairStmt 4 0 10 10 11 6 8 b1_2 b2_0 true,
    hvSidePairStmt 9 0 10 12 13 7 8 b1_2 b2_1 true,
    hvSidePairStmt 4 6 11 10 11 6 9 b1_3 b2_0 true,
    hvSidePairStmt 9 6 11 12 13 7 9 b1_3 b2_1 true,
    -- 4 Vertical–Vertical pairs:
    vvSidePairStmt 8 10 0 10 3 12 b1_2 b2_2,
    vvSidePairStmt 8 11 0 10 8 13 b1_2 b2_3,
    vvSidePairStmt 9 10 6 11 3 12 b1_3 b2_2,
    vvSidePairStmt 9 11 6 11 8 13 b1_3 b2_3
  ]

/-- Complete pure Real-RAM (`Stmt false`) program for the Unnamed Visibility Lemma
(`main.tex:544-546`). -/
@[expose] def pairCellVisibilityProg : Stmt false :=
  .seq extractCellIntervalsStmt pairAllSidesVisStmt

/-! ## Packed State Invariant & Side-Pair Hoare Lemmas -/

/-- Exact read-only cell-interval state established by Phase 1 and preserved across Phase 2. -/
structure CellIntervalsPacked (T : Terrain) (c₁ c₂ : FinerCell)
    (σ : RealRAMState) : Prop where
  hT : TerrainLoaded T σ
  hR0 : σ.regR 0 = c₁.x0
  hR1 : σ.regR 1 = c₁.y0
  hR2 : σ.regR 2 = c₁.side
  hR3 : σ.regR 3 = c₂.x0
  hR4 : σ.regR 4 = c₂.y0
  hR5 : σ.regR 5 = c₂.side
  hR6 : σ.regR 6 = c₁.x0 + c₁.side
  hR7 : σ.regR 7 = c₁.y0 + c₁.side
  hR8 : σ.regR 8 = c₂.x0 + c₂.side
  hR9 : σ.regR 9 = c₂.y0 + c₂.side
  hR14 : σ.regR 14 = T.leftX
  hR15 : σ.regR 15 = T.rightX
  hn10 : σ.regN 4 = (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length
  hn11 : σ.regN 5 = (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length
  hn20 : σ.regN 6 = (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length
  hn21 : σ.regN 7 = (horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side)).length
  hf1L : σ.regN 8 ≤ 1
  hf1R : σ.regN 9 ≤ 1
  hf2L : σ.regN 10 ≤ 1
  hf2R : σ.regN 11 ≤ 1
  hN1 : σ.regN 1 = σ.regN 4 + σ.regN 5 + σ.regN 8 + σ.regN 9
  hN2 : σ.regN 2 = σ.regN 6 + σ.regN 7 + σ.regN 10 + σ.regN 11
  hB10 : ∀ i (hi : i < (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length),
    σ.arrR 6 i = ((horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side))[i]'hi).1 ∧
    σ.arrR 7 i = ((horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side))[i]'hi).2
  hB11 : ∀ i (hi : i < (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length),
    σ.arrR 8 i = ((horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side))[i]'hi).1 ∧
    σ.arrR 9 i = ((horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side))[i]'hi).2
  hB20 : ∀ i (hi : i < (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length),
    σ.arrR 10 i = ((horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side))[i]'hi).1 ∧
    σ.arrR 11 i = ((horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side))[i]'hi).2
  hB21 : ∀ i (hi : i < (horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side)).length),
    σ.arrR 12 i = ((horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side))[i]'hi).1 ∧
    σ.arrR 13 i = ((horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side))[i]'hi).2
  hV1L : σ.regN 8 = 1 → IsMaximalTerrainInterval T (c₁.sideAt 2)
    (σ.regR 10) (σ.arrR 3 (σ.regN 4 + σ.regN 5)) ∧
    σ.arrR 2 (σ.regN 4 + σ.regN 5) = σ.regR 10
  hV1L_c : ∀ a b, IsMaximalTerrainInterval T (c₁.sideAt 2) a b →
    σ.regN 8 = 1 ∧ σ.regR 10 = a ∧ σ.arrR 3 (σ.regN 4 + σ.regN 5) = b
  hV1R : σ.regN 9 = 1 → IsMaximalTerrainInterval T (c₁.sideAt 3)
    (σ.regR 11) (σ.arrR 3 (σ.regN 4 + σ.regN 5 + σ.regN 8)) ∧
    σ.arrR 2 (σ.regN 4 + σ.regN 5 + σ.regN 8) = σ.regR 11
  hV1R_c : ∀ a b, IsMaximalTerrainInterval T (c₁.sideAt 3) a b →
    σ.regN 9 = 1 ∧ σ.regR 11 = a ∧ σ.arrR 3 (σ.regN 4 + σ.regN 5 + σ.regN 8) = b
  hV2L : σ.regN 10 = 1 → IsMaximalTerrainInterval T (c₂.sideAt 2)
    (σ.regR 12) (σ.arrR 5 (σ.regN 6 + σ.regN 7)) ∧
    σ.arrR 4 (σ.regN 6 + σ.regN 7) = σ.regR 12
  hV2L_c : ∀ a b, IsMaximalTerrainInterval T (c₂.sideAt 2) a b →
    σ.regN 10 = 1 ∧ σ.regR 12 = a ∧ σ.arrR 5 (σ.regN 6 + σ.regN 7) = b
  hV2R : σ.regN 11 = 1 → IsMaximalTerrainInterval T (c₂.sideAt 3)
    (σ.regR 13) (σ.arrR 5 (σ.regN 6 + σ.regN 7 + σ.regN 10)) ∧
    σ.arrR 4 (σ.regN 6 + σ.regN 7 + σ.regN 10) = σ.regR 13
  hV2R_c : ∀ a b, IsMaximalTerrainInterval T (c₂.sideAt 3) a b →
    σ.regN 11 = 1 ∧ σ.regR 13 = a ∧ σ.arrR 5 (σ.regN 6 + σ.regN 7 + σ.regN 10) = b
  hF1_0 : ∀ i < σ.regN 4, σ.arrN 0 i = 0 ∧ σ.arrR 2 i = σ.arrR 6 i ∧ σ.arrR 3 i = σ.arrR 7 i
  hF1_1 : ∀ i < σ.regN 5, σ.arrN 0 (σ.regN 4 + i) = 1 ∧
    σ.arrR 2 (σ.regN 4 + i) = σ.arrR 8 i ∧ σ.arrR 3 (σ.regN 4 + i) = σ.arrR 9 i
  hF1_2 : σ.regN 8 = 1 → σ.arrN 0 (σ.regN 4 + σ.regN 5) = 2
  hF1_3 : σ.regN 9 = 1 → σ.arrN 0 (σ.regN 4 + σ.regN 5 + σ.regN 8) = 3
  hF2_0 : ∀ i < σ.regN 6, σ.arrN 1 i = 0 ∧ σ.arrR 4 i = σ.arrR 10 i ∧ σ.arrR 5 i = σ.arrR 11 i
  hF2_1 : ∀ i < σ.regN 7, σ.arrN 1 (σ.regN 6 + i) = 1 ∧
    σ.arrR 4 (σ.regN 6 + i) = σ.arrR 12 i ∧ σ.arrR 5 (σ.regN 6 + i) = σ.arrR 13 i
  hF2_2 : σ.regN 10 = 1 → σ.arrN 1 (σ.regN 6 + σ.regN 7) = 2
  hF2_3 : σ.regN 11 = 1 → σ.arrN 1 (σ.regN 6 + σ.regN 7 + σ.regN 10) = 3
  hHR_bd : ∀ id : Fin 16, σ.highR id ≤ 2 * T.m + 2
  hHN_01 : σ.highN 0 ≤ 2 * T.m + 2 ∧ σ.highN 1 ≤ 2 * T.m + 2
  hHN_rest : ∀ id : Fin 16, id ≠ 0 → id ≠ 1 → id ≠ 2 → id ≠ 3 → σ.highN id = 0

/-- Exact preservation of `CellIntervalsPacked` when only `regN {3, 12, 13, 14, 15}`,
`arrR {14, 15}`, and `arrN {2, 3}` are modified (with `highR 14/15 ≤ 2 * T.m + 2`). -/
theorem CellIntervalsPacked.preserve {T : Terrain} {c₁ c₂ : FinerCell}
    {σ σ' : RealRAMState} (hP : CellIntervalsPacked T c₁ c₂ σ)
    (hN : ∀ r : Fin 32, r.val < 12 → r ≠ 3 → σ'.regN r = σ.regN r)
    (hR : ∀ r : Fin 32, r.val < 16 → σ'.regR r = σ.regR r)
    (hAR : ∀ id : Fin 16, id ≠ 14 → id ≠ 15 → σ'.arrR id = σ.arrR id ∧ σ'.highR id = σ.highR id)
    (hAN : ∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ'.arrN id = σ.arrN id ∧ σ'.highN id = σ.highN id)
    (hH14 : σ'.highR 14 ≤ 2 * T.m + 2) (hH15 : σ'.highR 15 ≤ 2 * T.m + 2) :
    CellIntervalsPacked T c₁ c₂ σ' := by
  have hN0 : σ'.regN 0 = σ.regN 0 := hN 0 (by decide) (by decide)
  have hN1 : σ'.regN 1 = σ.regN 1 := hN 1 (by decide) (by decide)
  have hN2 : σ'.regN 2 = σ.regN 2 := hN 2 (by decide) (by decide)
  have hN4 : σ'.regN 4 = σ.regN 4 := hN 4 (by decide) (by decide)
  have hN5 : σ'.regN 5 = σ.regN 5 := hN 5 (by decide) (by decide)
  have hN6 : σ'.regN 6 = σ.regN 6 := hN 6 (by decide) (by decide)
  have hN7 : σ'.regN 7 = σ.regN 7 := hN 7 (by decide) (by decide)
  have hN8 : σ'.regN 8 = σ.regN 8 := hN 8 (by decide) (by decide)
  have hN9 : σ'.regN 9 = σ.regN 9 := hN 9 (by decide) (by decide)
  have hN10 : σ'.regN 10 = σ.regN 10 := hN 10 (by decide) (by decide)
  have hN11 : σ'.regN 11 = σ.regN 11 := hN 11 (by decide) (by decide)
  have hAR0 : σ'.arrR 0 = σ.arrR 0 := (hAR 0 (by decide) (by decide)).1
  have hAR1 : σ'.arrR 1 = σ.arrR 1 := (hAR 1 (by decide) (by decide)).1
  have hAR2 : σ'.arrR 2 = σ.arrR 2 := (hAR 2 (by decide) (by decide)).1
  have hAR3 : σ'.arrR 3 = σ.arrR 3 := (hAR 3 (by decide) (by decide)).1
  have hAR4 : σ'.arrR 4 = σ.arrR 4 := (hAR 4 (by decide) (by decide)).1
  have hAR5 : σ'.arrR 5 = σ.arrR 5 := (hAR 5 (by decide) (by decide)).1
  have hAR6 : σ'.arrR 6 = σ.arrR 6 := (hAR 6 (by decide) (by decide)).1
  have hAR7 : σ'.arrR 7 = σ.arrR 7 := (hAR 7 (by decide) (by decide)).1
  have hAR8 : σ'.arrR 8 = σ.arrR 8 := (hAR 8 (by decide) (by decide)).1
  have hAR9 : σ'.arrR 9 = σ.arrR 9 := (hAR 9 (by decide) (by decide)).1
  have hAR10 : σ'.arrR 10 = σ.arrR 10 := (hAR 10 (by decide) (by decide)).1
  have hAR11 : σ'.arrR 11 = σ.arrR 11 := (hAR 11 (by decide) (by decide)).1
  have hAR12 : σ'.arrR 12 = σ.arrR 12 := (hAR 12 (by decide) (by decide)).1
  have hAR13 : σ'.arrR 13 = σ.arrR 13 := (hAR 13 (by decide) (by decide)).1
  have hAN0 : σ'.arrN 0 = σ.arrN 0 := (hAN 0 (by decide) (by decide)).1
  have hAN1 : σ'.arrN 1 = σ.arrN 1 := (hAN 1 (by decide) (by decide)).1
  refine
    { hT := ⟨hN0 ▸ hP.hT.1, fun i ↦ hAR0 ▸ hP.hT.2.1 i, fun i ↦ hAR1 ▸ hP.hT.2.2 i⟩
      hR0 := (hR 0 (by decide)).trans hP.hR0
      hR1 := (hR 1 (by decide)).trans hP.hR1
      hR2 := (hR 2 (by decide)).trans hP.hR2
      hR3 := (hR 3 (by decide)).trans hP.hR3
      hR4 := (hR 4 (by decide)).trans hP.hR4
      hR5 := (hR 5 (by decide)).trans hP.hR5
      hR6 := (hR 6 (by decide)).trans hP.hR6
      hR7 := (hR 7 (by decide)).trans hP.hR7
      hR8 := (hR 8 (by decide)).trans hP.hR8
      hR9 := (hR 9 (by decide)).trans hP.hR9
      hR14 := (hR 14 (by decide)).trans hP.hR14
      hR15 := (hR 15 (by decide)).trans hP.hR15
      hn10 := hN4 ▸ hP.hn10
      hn11 := hN5 ▸ hP.hn11
      hn20 := hN6 ▸ hP.hn20
      hn21 := hN7 ▸ hP.hn21
      hf1L := hN8 ▸ hP.hf1L
      hf1R := hN9 ▸ hP.hf1R
      hf2L := hN10 ▸ hP.hf2L
      hf2R := hN11 ▸ hP.hf2R
      hN1 := by rw [hN1, hN4, hN5, hN8, hN9]; exact hP.hN1
      hN2 := by rw [hN2, hN6, hN7, hN10, hN11]; exact hP.hN2
      hB10 := by rw [hAR6, hAR7]; exact hP.hB10
      hB11 := by rw [hAR8, hAR9]; exact hP.hB11
      hB20 := by rw [hAR10, hAR11]; exact hP.hB20
      hB21 := by rw [hAR12, hAR13]; exact hP.hB21
      hV1L := by rw [hN8, hN4, hN5, hR 10 (by decide), hAR2, hAR3]; exact hP.hV1L
      hV1L_c := by rw [hN8, hN4, hN5, hR 10 (by decide), hAR3]; exact hP.hV1L_c
      hV1R := by rw [hN9, hN4, hN5, hN8, hR 11 (by decide), hAR2, hAR3]; exact hP.hV1R
      hV1R_c := by rw [hN9, hN4, hN5, hN8, hR 11 (by decide), hAR3]; exact hP.hV1R_c
      hV2L := by rw [hN10, hN6, hN7, hR 12 (by decide), hAR4, hAR5]; exact hP.hV2L
      hV2L_c := by rw [hN10, hN6, hN7, hR 12 (by decide), hAR5]; exact hP.hV2L_c
      hV2R := by rw [hN11, hN6, hN7, hN10, hR 13 (by decide), hAR4, hAR5]; exact hP.hV2R
      hV2R_c := by rw [hN11, hN6, hN7, hN10, hR 13 (by decide), hAR5]; exact hP.hV2R_c
      hF1_0 := by rw [hN4, hAN0, hAR2, hAR3, hAR6, hAR7]; exact hP.hF1_0
      hF1_1 := by rw [hN4, hN5, hAN0, hAR2, hAR3, hAR8, hAR9]; exact hP.hF1_1
      hF1_2 := by rw [hN8, hN4, hN5, hAN0]; exact hP.hF1_2
      hF1_3 := by rw [hN9, hN4, hN5, hN8, hAN0]; exact hP.hF1_3
      hF2_0 := by rw [hN6, hAN1, hAR4, hAR5, hAR10, hAR11]; exact hP.hF2_0
      hF2_1 := by rw [hN6, hN7, hAN1, hAR4, hAR5, hAR12, hAR13]; exact hP.hF2_1
      hF2_2 := by rw [hN10, hN6, hN7, hAN1]; exact hP.hF2_2
      hF2_3 := by rw [hN11, hN6, hN7, hN10, hAN1]; exact hP.hF2_3
      hHR_bd := fun id ↦ by
        by_cases h14 : id = 14
        · subst h14; exact hH14
        · by_cases h15 : id = 15
          · subst h15; exact hH15
          · rw [(hAR id h14 h15).2]; exact hP.hHR_bd id
      hHN_01 := ⟨(hAN 0 (by decide) (by decide)).2 ▸ hP.hHN_01.1,
        (hAN 1 (by decide) (by decide)).2 ▸ hP.hHN_01.2⟩
      hHN_rest := fun id h0 h1 h2 h3 ↦ by
        rw [(hAN id h2 h3).2]; exact hP.hHN_rest id h0 h1 h2 h3 }

/-- Accumulated visibility-pair invariant over a set `done : Fin 4 → Fin 4 → Prop` of completed
side pairs. -/
@[expose] def PairsMatchSides (T : Terrain) (c₁ c₂ : FinerCell) (σ : RealRAMState)
    (done : Fin 4 → Fin 4 → Prop) : Prop :=
  (∀ r < σ.regN 3,
    let i := σ.arrN 2 r
    let j := σ.arrN 3 r
    ∃ (_ : i < σ.regN 1) (_ : j < σ.regN 2)
      (hs₁ : σ.arrN 0 i < 4) (hs₂ : σ.arrN 1 j < 4),
      done ⟨σ.arrN 0 i, hs₁⟩ ⟨σ.arrN 1 j, hs₂⟩ ∧
      IntervalsVisible T (c₁.sideAt ⟨σ.arrN 0 i, hs₁⟩) (σ.arrR 2 i) (σ.arrR 3 i)
        (c₂.sideAt ⟨σ.arrN 1 j, hs₂⟩) (σ.arrR 4 j) (σ.arrR 5 j)) ∧
  (∀ r₁ r₂, r₁ < r₂ → r₂ < σ.regN 3 →
    (σ.arrN 2 r₁, σ.arrN 3 r₁) ≠ (σ.arrN 2 r₂, σ.arrN 3 r₂)) ∧
  (∀ i j (_ : i < σ.regN 1) (_ : j < σ.regN 2)
      (hs₁ : σ.arrN 0 i < 4) (hs₂ : σ.arrN 1 j < 4),
    done ⟨σ.arrN 0 i, hs₁⟩ ⟨σ.arrN 1 j, hs₂⟩ →
    IntervalsVisible T (c₁.sideAt ⟨σ.arrN 0 i, hs₁⟩) (σ.arrR 2 i) (σ.arrR 3 i)
      (c₂.sideAt ⟨σ.arrN 1 j, hs₂⟩) (σ.arrR 4 j) (σ.arrR 5 j) →
    ∃ r < σ.regN 3, σ.arrN 2 r = i ∧ σ.arrN 3 r = j)

/-- Exact characterization of flattened interval indices on `c₁` (and symmetrically `c₂`). -/
theorem packed_c1_spec {T : Terrain} {c₁ c₂ : FinerCell} {σ : RealRAMState}
    (hP : CellIntervalsPacked T c₁ c₂ σ) :
    (∀ i < σ.regN 1, σ.arrN 0 i < 4 ∧
      ∀ (hs : σ.arrN 0 i < 4),
        IsMaximalTerrainInterval T (c₁.sideAt ⟨σ.arrN 0 i, hs⟩) (σ.arrR 2 i) (σ.arrR 3 i)) ∧
    (∀ (s : Fin 4) (a b : ℝ), IsMaximalTerrainInterval T (c₁.sideAt s) a b →
      ∃! i, i < σ.regN 1 ∧ σ.arrN 0 i = s.val ∧ σ.arrR 2 i = a ∧ σ.arrR 3 i = b) := by
  have hS0 := horizMaxIntervals_spec T (c₁.sideAt 0) rfl
  have hS1 := horizMaxIntervals_spec T (c₁.sideAt 1) rfl
  simp only [FinerCell.sideAt_zero, FinerCell.sideAt_one] at hS0 hS1
  have hN1 := hP.hN1
  have hn10 := hP.hn10
  have hn11 := hP.hn11
  have hf1L := hP.hf1L
  have hf1R := hP.hf1R
  have hmem_c1 : ∀ i < σ.regN 1, σ.arrN 0 i < 4 ∧
      ∀ (hs : σ.arrN 0 i < 4),
        IsMaximalTerrainInterval T (c₁.sideAt ⟨σ.arrN 0 i, hs⟩) (σ.arrR 2 i) (σ.arrR 3 i) := by
    intro i hi
    by_cases h0 : i < σ.regN 4
    · obtain ⟨hs, ha, hb⟩ := hP.hF1_0 i h0
      refine ⟨by omega, fun hs' ↦ ?_⟩
      have hfin : (⟨σ.arrN 0 i, hs'⟩ : Fin 4) = 0 := Fin.ext hs
      rw [hfin, ha, hb]
      have hhi : i < (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length := by omega
      obtain ⟨h1, h2⟩ := hP.hB10 i hhi
      rw [h1, h2]; exact (hS0.2.2.2 _ _).mp (List.getElem_mem hhi)
    · by_cases h1 : i < σ.regN 4 + σ.regN 5
      · let k := i - σ.regN 4
        have hk : k < σ.regN 5 := by omega
        obtain ⟨hs, ha, hb⟩ := hP.hF1_1 k hk
        rw [Nat.add_sub_of_le (not_lt.mp h0)] at hs ha hb
        refine ⟨by omega, fun hs' ↦ ?_⟩
        have hfin : (⟨σ.arrN 0 i, hs'⟩ : Fin 4) = 1 := Fin.ext hs
        rw [hfin, ha, hb]
        have hhi : k < (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length := by
          omega
        obtain ⟨h1', h2'⟩ := hP.hB11 k hhi
        rw [h1', h2']; exact (hS1.2.2.2 _ _).mp (List.getElem_mem hhi)
      · by_cases h2 : i < σ.regN 4 + σ.regN 5 + σ.regN 8
        · have hf : σ.regN 8 = 1 := by omega
          have hi_eq : i = σ.regN 4 + σ.regN 5 := by omega
          subst hi_eq
          have hs := hP.hF1_2 hf
          refine ⟨by omega, fun hs' ↦ ?_⟩
          have hfin : (⟨σ.arrN 0 (σ.regN 4 + σ.regN 5), hs'⟩ : Fin 4) = 2 := Fin.ext hs
          rw [hfin, (hP.hV1L hf).2]; exact (hP.hV1L hf).1
        · have hf : σ.regN 9 = 1 := by omega
          have hi_eq : i = σ.regN 4 + σ.regN 5 + σ.regN 8 := by omega
          subst hi_eq
          have hs := hP.hF1_3 hf
          refine ⟨by omega, fun hs' ↦ ?_⟩
          have hfin : (⟨σ.arrN 0 (σ.regN 4 + σ.regN 5 + σ.regN 8), hs'⟩ : Fin 4) = 3 := Fin.ext hs
          rw [hfin, (hP.hV1R hf).2]; exact (hP.hV1R hf).1
  refine ⟨hmem_c1, fun s a b hM ↦ ?_⟩
  have huniq_horiz : ∀ (L : List (ℝ × ℝ)) (hsep : ∀ k (hk : k + 1 < L.length),
      (L[k]'(by omega)).2 < (L[k + 1]'hk).1)
      (hbnd : ∀ k (hk : k < L.length), (L[k]'hk).1 ≤ (L[k]'hk).2)
      (i₁ i₂ : ℕ) (h1 : i₁ < L.length) (h2 : i₂ < L.length),
      (L[i₁]'h1).1 = (L[i₂]'h2).1 → i₁ = i₂ := fun L hsep hbnd i₁ i₂ h1 h2 heq ↦ by
    have hmono : ∀ u v (huv : u < v) (hv : v < L.length),
        (L[u]'(huv.trans hv)).1 < (L[v]'hv).1 := by
      intro u v huv hv
      induction v with
      | zero => omega
      | succ v ih =>
        by_cases hEq : u = v
        · subst hEq; exact (hbnd u (by omega)).trans_lt (hsep u hv)
        · exact (ih (by omega) (by omega)).trans ((hbnd v (by omega)).trans_lt (hsep v hv))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono i₁ i₂ hlt h2]
    · linarith [hmono i₂ i₁ hgt h1]
  fin_cases s
  · have hmemL : (a, b) ∈ horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side) :=
      (hS0.2.2.2 a b).mpr hM
    obtain ⟨i, hiL, hget⟩ := List.getElem_of_mem hmemL
    obtain ⟨hs, ha, hb⟩ := hP.hF1_0 i (by omega)
    obtain ⟨h1, h2⟩ := hP.hB10 i hiL
    refine ⟨i, ⟨by omega, hs, by rw [ha, h1, hget], by rw [hb, h2, hget]⟩,
      fun i' ⟨hi', hs', ha', _⟩ ↦ ?_⟩
    change σ.arrN 0 i' = 0 at hs'
    have hi'0 : i' < σ.regN 4 := by
      by_contra hge; push Not at hge
      by_cases h1' : i' < σ.regN 4 + σ.regN 5
      · have := (hP.hF1_1 (i' - σ.regN 4) (by omega)).1
        rw [Nat.add_sub_of_le hge] at this; omega
      · by_cases h2' : i' < σ.regN 4 + σ.regN 5 + σ.regN 8
        · have heq : i' = σ.regN 4 + σ.regN 5 := by omega
          have := hP.hF1_2 (by omega); rw [← heq] at this; omega
        · have heq : i' = σ.regN 4 + σ.regN 5 + σ.regN 8 := by omega
          have := hP.hF1_3 (by omega); rw [← heq] at this; omega
    have hi'L : i' < (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length := by omega
    have heqA : ((horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side))[i']'hi'L).1 =
        ((horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side))[i]'hiL).1 := by
      rw [← (hP.hB10 i' hi'L).1, ← (hP.hF1_0 i' hi'0).2.1, ha', hget]
    exact huniq_horiz _ hS0.2.2.1 (fun k hk ↦ (hS0.2.1 k hk).2.1) i' i hi'L hiL heqA
  · have hmemL : (a, b) ∈ horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side) :=
      (hS1.2.2.2 a b).mpr hM
    obtain ⟨k, hkL, hget⟩ := List.getElem_of_mem hmemL
    obtain ⟨hs, ha, hb⟩ := hP.hF1_1 k (by omega)
    obtain ⟨h1, h2⟩ := hP.hB11 k hkL
    refine ⟨σ.regN 4 + k, ⟨by omega, hs, by rw [ha, h1, hget], by rw [hb, h2, hget]⟩,
      fun i' ⟨hi', hs', ha', _⟩ ↦ ?_⟩
    change σ.arrN 0 i' = 1 at hs'
    have hi'1 : σ.regN 4 ≤ i' ∧ i' < σ.regN 4 + σ.regN 5 := by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt; have := (hP.hF1_0 i' hlt).1; omega
      · by_contra hge; push Not at hge
        by_cases h2' : i' < σ.regN 4 + σ.regN 5 + σ.regN 8
        · have heq : i' = σ.regN 4 + σ.regN 5 := by omega
          have := hP.hF1_2 (by omega); rw [← heq] at this; omega
        · have heq : i' = σ.regN 4 + σ.regN 5 + σ.regN 8 := by omega
          have := hP.hF1_3 (by omega); rw [← heq] at this; omega
    let k' := i' - σ.regN 4
    have hk'L : k' < (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length := by
      omega
    have hF1 := (hP.hF1_1 k' (by omega)).2.1
    rw [Nat.add_sub_of_le hi'1.1] at hF1
    have heqA : ((horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side))[k']'hk'L).1 =
        ((horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side))[k]'hkL).1 := by
      rw [← (hP.hB11 k' hk'L).1, ← hF1, ha', hget]
    have := huniq_horiz _ hS1.2.2.1 (fun j hj ↦ (hS1.2.1 j hj).2.1) k' k hk'L hkL heqA
    omega
  · obtain ⟨hf, ha, hb⟩ := hP.hV1L_c a b hM
    refine ⟨σ.regN 4 + σ.regN 5,
      ⟨by omega, hP.hF1_2 hf, by rw [(hP.hV1L hf).2, ha], hb⟩,
      fun i' ⟨hi', hs', _, _⟩ ↦ ?_⟩
    change σ.arrN 0 i' = 2 at hs'
    by_contra hne
    by_cases h0 : i' < σ.regN 4
    · have := (hP.hF1_0 i' h0).1; omega
    · by_cases h1 : i' < σ.regN 4 + σ.regN 5
      · have := (hP.hF1_1 (i' - σ.regN 4) (by omega)).1
        rw [Nat.add_sub_of_le (not_lt.mp h0)] at this; omega
      · have heq : i' = σ.regN 4 + σ.regN 5 + σ.regN 8 := by omega
        have := hP.hF1_3 (by omega); rw [← heq] at this; omega
  · obtain ⟨hf, ha, hb⟩ := hP.hV1R_c a b hM
    refine ⟨σ.regN 4 + σ.regN 5 + σ.regN 8,
      ⟨by omega, hP.hF1_3 hf, by rw [(hP.hV1R hf).2, ha], hb⟩,
      fun i' ⟨hi', hs', _, _⟩ ↦ ?_⟩
    change σ.arrN 0 i' = 3 at hs'
    by_contra hne
    by_cases h0 : i' < σ.regN 4
    · have := (hP.hF1_0 i' h0).1; omega
    · by_cases h1 : i' < σ.regN 4 + σ.regN 5
      · have := (hP.hF1_1 (i' - σ.regN 4) (by omega)).1
        rw [Nat.add_sub_of_le (not_lt.mp h0)] at this; omega
      · have heq : i' = σ.regN 4 + σ.regN 5 := by omega
        have := hP.hF1_2 (by omega); rw [← heq] at this; omega

/-- Symmetrically, exact characterization of flattened interval indices on `c₂`. -/
theorem packed_c2_spec {T : Terrain} {c₁ c₂ : FinerCell} {σ : RealRAMState}
    (hP : CellIntervalsPacked T c₁ c₂ σ) :
    (∀ j < σ.regN 2, σ.arrN 1 j < 4 ∧
      ∀ (hs : σ.arrN 1 j < 4),
        IsMaximalTerrainInterval T (c₂.sideAt ⟨σ.arrN 1 j, hs⟩) (σ.arrR 4 j) (σ.arrR 5 j)) ∧
    (∀ (s : Fin 4) (a b : ℝ), IsMaximalTerrainInterval T (c₂.sideAt s) a b →
      ∃! j, j < σ.regN 2 ∧ σ.arrN 1 j = s.val ∧ σ.arrR 4 j = a ∧ σ.arrR 5 j = b) := by
  -- Swap `c₁` and `c₂` roles directly via `packed_c1_spec`:
  let σs : RealRAMState :=
    { regR := fun r ↦
        if r = 0 then σ.regR 3 else if r = 1 then σ.regR 4 else if r = 2 then σ.regR 5
        else if r = 3 then σ.regR 0 else if r = 4 then σ.regR 1 else if r = 5 then σ.regR 2
        else if r = 6 then σ.regR 8 else if r = 7 then σ.regR 9
        else if r = 8 then σ.regR 6 else if r = 9 then σ.regR 7
        else if r = 10 then σ.regR 12 else if r = 11 then σ.regR 13
        else if r = 12 then σ.regR 10 else if r = 13 then σ.regR 11 else σ.regR r
      regN := fun r ↦
        if r = 1 then σ.regN 2 else if r = 2 then σ.regN 1
        else if r = 4 then σ.regN 6 else if r = 5 then σ.regN 7
        else if r = 6 then σ.regN 4 else if r = 7 then σ.regN 5
        else if r = 8 then σ.regN 10 else if r = 9 then σ.regN 11
        else if r = 10 then σ.regN 8 else if r = 11 then σ.regN 9 else σ.regN r
      arrR := fun id ↦
        if id = 2 then σ.arrR 4 else if id = 3 then σ.arrR 5
        else if id = 4 then σ.arrR 2 else if id = 5 then σ.arrR 3
        else if id = 6 then σ.arrR 10 else if id = 7 then σ.arrR 11
        else if id = 8 then σ.arrR 12 else if id = 9 then σ.arrR 13
        else if id = 10 then σ.arrR 6 else if id = 11 then σ.arrR 7
        else if id = 12 then σ.arrR 8 else if id = 13 then σ.arrR 9 else σ.arrR id
      arrN := fun id ↦
        if id = 0 then σ.arrN 1 else if id = 1 then σ.arrN 0 else σ.arrN id
      highR := fun id ↦
        if id = 2 then σ.highR 4 else if id = 3 then σ.highR 5
        else if id = 4 then σ.highR 2 else if id = 5 then σ.highR 3
        else if id = 6 then σ.highR 10 else if id = 7 then σ.highR 11
        else if id = 8 then σ.highR 12 else if id = 9 then σ.highR 13
        else if id = 10 then σ.highR 6 else if id = 11 then σ.highR 7
        else if id = 12 then σ.highR 8 else if id = 13 then σ.highR 9 else σ.highR id
      highN := fun id ↦
        if id = 0 then σ.highN 1 else if id = 1 then σ.highN 0 else σ.highN id }
  have hPs : CellIntervalsPacked T c₂ c₁ σs :=
    { hT := hP.hT, hR0 := hP.hR3, hR1 := hP.hR4, hR2 := hP.hR5, hR3 := hP.hR0, hR4 := hP.hR1,
      hR5 := hP.hR2, hR6 := hP.hR8, hR7 := hP.hR9, hR8 := hP.hR6, hR9 := hP.hR7,
      hR14 := hP.hR14, hR15 := hP.hR15, hn10 := hP.hn20, hn11 := hP.hn21, hn20 := hP.hn10,
      hn21 := hP.hn11, hf1L := hP.hf2L, hf1R := hP.hf2R, hf2L := hP.hf1L, hf2R := hP.hf1R,
      hN1 := hP.hN2, hN2 := hP.hN1, hB10 := hP.hB20, hB11 := hP.hB21, hB20 := hP.hB10,
      hB21 := hP.hB11, hV1L := hP.hV2L, hV1L_c := hP.hV2L_c, hV1R := hP.hV2R,
      hV1R_c := hP.hV2R_c, hV2L := hP.hV1L, hV2L_c := hP.hV1L_c, hV2R := hP.hV1R,
      hV2R_c := hP.hV1R_c, hF1_0 := hP.hF2_0, hF1_1 := hP.hF2_1, hF1_2 := hP.hF2_2,
      hF1_3 := hP.hF2_3, hF2_0 := hP.hF1_0, hF2_1 := hP.hF1_1, hF2_2 := hP.hF1_2,
      hF2_3 := hP.hF1_3,
      hHR_bd := fun id ↦ by fin_cases id <;> exact hP.hHR_bd _,
      hHN_01 := ⟨hP.hHN_01.2, hP.hHN_01.1⟩,
      hHN_rest := fun id h0 h1 h2 h3 ↦ by
        simp only [σs, h0, h1, ↓reduceIte]; exact hP.hHN_rest id h0 h1 h2 h3 }
  exact packed_c1_spec hPs

theorem packed_c1_side_range {T : Terrain} {c₁ c₂ : FinerCell} {σ : RealRAMState}
    (hP : CellIntervalsPacked T c₁ c₂ σ) {i : ℕ} (hi : i < σ.regN 1) :
    (σ.arrN 0 i = 0 → i < σ.regN 4) ∧
    (σ.arrN 0 i = 1 → σ.regN 4 ≤ i ∧ i < σ.regN 4 + σ.regN 5) ∧
    (σ.arrN 0 i = 2 → σ.regN 8 = 1 ∧ i = σ.regN 4 + σ.regN 5) ∧
    (σ.arrN 0 i = 3 → σ.regN 9 = 1 ∧ i = σ.regN 4 + σ.regN 5 + σ.regN 8) := by
  have hN1 := hP.hN1; have hf1L := hP.hf1L; have hf1R := hP.hf1R
  by_cases h0 : i < σ.regN 4
  · have := (hP.hF1_0 i h0).1
    exact ⟨fun _ ↦ h0, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases h1 : i < σ.regN 4 + σ.regN 5
    · have := (hP.hF1_1 (i - σ.regN 4) (by omega)).1
      rw [Nat.add_sub_of_le (not_lt.mp h0)] at this
      exact ⟨fun h ↦ by omega, fun _ ↦ ⟨not_lt.mp h0, h1⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    · by_cases h2 : i < σ.regN 4 + σ.regN 5 + σ.regN 8
      · have heq : i = σ.regN 4 + σ.regN 5 := by omega
        have hf : σ.regN 8 = 1 := by omega
        have := hP.hF1_2 hf; rw [← heq] at this
        exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨hf, heq⟩, fun h ↦ by omega⟩
      · have heq : i = σ.regN 4 + σ.regN 5 + σ.regN 8 := by omega
        have hf : σ.regN 9 = 1 := by omega
        have := hP.hF1_3 hf; rw [← heq] at this
        exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨hf, heq⟩⟩

theorem packed_c2_side_range {T : Terrain} {c₁ c₂ : FinerCell} {σ : RealRAMState}
    (hP : CellIntervalsPacked T c₁ c₂ σ) {j : ℕ} (hj : j < σ.regN 2) :
    (σ.arrN 1 j = 0 → j < σ.regN 6) ∧
    (σ.arrN 1 j = 1 → σ.regN 6 ≤ j ∧ j < σ.regN 6 + σ.regN 7) ∧
    (σ.arrN 1 j = 2 → σ.regN 10 = 1 ∧ j = σ.regN 6 + σ.regN 7) ∧
    (σ.arrN 1 j = 3 → σ.regN 11 = 1 ∧ j = σ.regN 6 + σ.regN 7 + σ.regN 10) := by
  have hN2 := hP.hN2; have hf2L := hP.hf2L; have hf2R := hP.hf2R
  by_cases h0 : j < σ.regN 6
  · have := (hP.hF2_0 j h0).1
    exact ⟨fun _ ↦ h0, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases h1 : j < σ.regN 6 + σ.regN 7
    · have := (hP.hF2_1 (j - σ.regN 6) (by omega)).1
      rw [Nat.add_sub_of_le (not_lt.mp h0)] at this
      exact ⟨fun h ↦ by omega, fun _ ↦ ⟨not_lt.mp h0, h1⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    · by_cases h2 : j < σ.regN 6 + σ.regN 7 + σ.regN 10
      · have heq : j = σ.regN 6 + σ.regN 7 := by omega
        have hf : σ.regN 10 = 1 := by omega
        have := hP.hF2_2 hf; rw [← heq] at this
        exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨hf, heq⟩, fun h ↦ by omega⟩
      · have heq : j = σ.regN 6 + σ.regN 7 + σ.regN 10 := by omega
        have hf : σ.regN 11 = 1 := by omega
        have := hP.hF2_3 hf; rw [← heq] at this
        exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨hf, heq⟩⟩

theorem pairsMatchSides_append {T : Terrain} {c₁ c₂ : FinerCell}
    {σ₀ σ' : RealRAMState} {done : Fin 4 → Fin 4 → Prop} {s₁ s₂ : Fin 4}
    (hnot : ¬ done s₁ s₂)
    (hPrev : PairsMatchSides T c₁ c₂ σ₀ done)
    (hN1 : σ'.regN 1 = σ₀.regN 1) (hN2 : σ'.regN 2 = σ₀.regN 2)
    (hAR2 : σ'.arrR 2 = σ₀.arrR 2) (hAR3 : σ'.arrR 3 = σ₀.arrR 3)
    (hAR4 : σ'.arrR 4 = σ₀.arrR 4) (hAR5 : σ'.arrR 5 = σ₀.arrR 5)
    (hAN0 : σ'.arrN 0 = σ₀.arrN 0) (hAN1 : σ'.arrN 1 = σ₀.arrN 1)
    (hm_le : σ₀.regN 3 ≤ σ'.regN 3)
    (hkeep : ∀ r < σ₀.regN 3, σ'.arrN 2 r = σ₀.arrN 2 r ∧ σ'.arrN 3 r = σ₀.arrN 3 r)
    (hsound : ∀ r, σ₀.regN 3 ≤ r → r < σ'.regN 3 →
      let i := σ'.arrN 2 r; let j := σ'.arrN 3 r
      i < σ'.regN 1 ∧ j < σ'.regN 2 ∧ σ'.arrN 0 i = s₁.val ∧ σ'.arrN 1 j = s₂.val ∧
      IntervalsVisible T (c₁.sideAt s₁) (σ'.arrR 2 i) (σ'.arrR 3 i)
        (c₂.sideAt s₂) (σ'.arrR 4 j) (σ'.arrR 5 j))
    (hnodup : ∀ r₁ r₂, σ₀.regN 3 ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN 3 →
      (σ'.arrN 2 r₁, σ'.arrN 3 r₁) ≠ (σ'.arrN 2 r₂, σ'.arrN 3 r₂))
    (hcomp : ∀ i j, i < σ'.regN 1 → j < σ'.regN 2 →
      σ'.arrN 0 i = s₁.val → σ'.arrN 1 j = s₂.val →
      IntervalsVisible T (c₁.sideAt s₁) (σ'.arrR 2 i) (σ'.arrR 3 i)
        (c₂.sideAt s₂) (σ'.arrR 4 j) (σ'.arrR 5 j) →
      ∃ r, σ₀.regN 3 ≤ r ∧ r < σ'.regN 3 ∧ σ'.arrN 2 r = i ∧ σ'.arrN 3 r = j) :
    PairsMatchSides T c₁ c₂ σ' (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
  obtain ⟨hS0, hND0, hC0⟩ := hPrev
  refine ⟨fun r hr ↦ ?_, fun r₁ r₂ h12 hr2 heq ↦ ?_, fun i j hi hj hs1 hs2 hdone hvis ↦ ?_⟩
  · by_cases hlt : r < σ₀.regN 3
    · obtain ⟨h1, h2⟩ := hkeep r hlt
      obtain ⟨hi, hj, hs1, hs2, hd, hv⟩ := hS0 r hlt
      refine ⟨by rw [h1, hN1]; exact hi, by rw [h2, hN2]; exact hj,
        by rw [h1, hAN0]; exact hs1, by rw [h2, hAN1]; exact hs2, ?_, ?_⟩
      · left; convert hd using 1 <;> (ext; simp [h1, h2, hAN0, hAN1])
      · convert hv using 1
        · congr 1; ext; simp [h1, hAN0]
        · simp [h1, hAR2]
        · simp [h1, hAR3]
        · congr 1; ext; simp [h2, hAN1]
        · simp [h2, hAR4]
        · simp [h2, hAR5]
    · obtain ⟨hi, hj, h1, h2, hv⟩ := hsound r (not_lt.mp hlt) hr
      refine ⟨hi, hj, by omega, by omega, Or.inr ⟨Fin.ext h1, Fin.ext h2⟩, ?_⟩
      convert hv using 1 <;> (congr 1; ext; assumption)
  · by_cases h2 : r₂ < σ₀.regN 3
    · have h1 : r₁ < σ₀.regN 3 := h12.trans h2
      rw [(hkeep r₁ h1).1, (hkeep r₁ h1).2, (hkeep r₂ h2).1, (hkeep r₂ h2).2] at heq
      exact hND0 r₁ r₂ h12 h2 heq
    · by_cases h1 : r₁ < σ₀.regN 3
      · obtain ⟨_, _, hs1, hs2, hd, _⟩ := hS0 r₁ h1
        obtain ⟨_, _, h1s, h2s, _⟩ := hsound r₂ (not_lt.mp h2) hr2
        have hp1 : σ'.arrN 2 r₂ = σ₀.arrN 2 r₁ := (congrArg Prod.fst heq).symm.trans (hkeep r₁ h1).1
        have hp2 : σ'.arrN 3 r₂ = σ₀.arrN 3 r₁ := (congrArg Prod.snd heq).symm.trans (hkeep r₁ h1).2
        rw [hp1, hAN0] at h1s; rw [hp2, hAN1] at h2s
        have he1 : (⟨σ₀.arrN 0 (σ₀.arrN 2 r₁), hs1⟩ : Fin 4) = s₁ := Fin.ext h1s
        have he2 : (⟨σ₀.arrN 1 (σ₀.arrN 3 r₁), hs2⟩ : Fin 4) = s₂ := Fin.ext h2s
        rw [he1, he2] at hd; exact hnot hd
      · exact hnodup r₁ r₂ (not_lt.mp h1) h12 hr2 heq
  · rcases hdone with hd | ⟨he1, he2⟩
    · have hs1' : σ₀.arrN 0 i < 4 := by rwa [← hAN0]
      have hs2' : σ₀.arrN 1 j < 4 := by rwa [← hAN1]
      have hd' : done ⟨σ₀.arrN 0 i, hs1'⟩ ⟨σ₀.arrN 1 j, hs2'⟩ := by
        convert hd using 1 <;> (ext; simp [hAN0, hAN1])
      have hv' : IntervalsVisible T (c₁.sideAt ⟨σ₀.arrN 0 i, hs1'⟩) (σ₀.arrR 2 i) (σ₀.arrR 3 i)
          (c₂.sideAt ⟨σ₀.arrN 1 j, hs2'⟩) (σ₀.arrR 4 j) (σ₀.arrR 5 j) := by
        convert hvis using 1
        · congr 1; ext; simp [hAN0]
        · exact congrFun hAR2.symm i
        · exact congrFun hAR3.symm i
        · congr 1; ext; simp [hAN1]
        · exact congrFun hAR4.symm j
        · exact congrFun hAR5.symm j
      obtain ⟨r, hr, h1, h2⟩ := hC0 i j (hN1 ▸ hi) (hN2 ▸ hj) hs1' hs2' hd' hv'
      exact ⟨r, hr.trans_le hm_le, (hkeep r hr).1.trans h1, (hkeep r hr).2.trans h2⟩
    · have h1s : σ'.arrN 0 i = s₁.val := congrArg Fin.val he1
      have h2s : σ'.arrN 1 j = s₂.val := congrArg Fin.val he2
      have hv' : IntervalsVisible T (c₁.sideAt s₁) (σ'.arrR 2 i) (σ'.arrR 3 i)
          (c₂.sideAt s₂) (σ'.arrR 4 j) (σ'.arrR 5 j) := by rw [← he1, ← he2]; exact hvis
      obtain ⟨r, _, hr2, h1, h2⟩ := hcomp i j hi hj h1s h2s hv'
      exact ⟨r, hr2, h1, h2⟩

theorem horiz_pair_superlevel_hyps (T : Terrain) {s1 s2 : CellSide}
    (hh1 : s1.isHoriz = true) (hh2 : s2.isHoriz = true)
    (hy : s1.coord ≤ s2.coord)
    (hpos1 : 0 < (horizMaxIntervals T s1.coord s1.lo s1.hi).length) :
    let L1 := horizMaxIntervals T s1.coord s1.lo s1.hi
    let L2 := horizMaxIntervals T s2.coord s2.lo s2.hi
    let C := horizMaxIntervals T s1.coord T.leftX T.rightX
    (∀ i (hi : i < L1.length), (L1[i]'hi).1 ≤ (L1[i]'hi).2 ∧
      ∀ x ∈ Set.Icc (L1[i]'hi).1 (L1[i]'hi).2, mkPt x s1.coord ∈ T.region) ∧
    (∀ i (hi : i + 1 < L1.length), (L1[i]'(by omega)).2 < (L1[i + 1]'hi).1) ∧
    (∀ j (hj : j < L2.length), (L2[j]'hj).1 ≤ (L2[j]'hj).2 ∧
      ∀ x ∈ Set.Icc (L2[j]'hj).1 (L2[j]'hj).2, mkPt x s2.coord ∈ T.region) ∧
    (∀ j (hj : j + 1 < L2.length), (L2[j]'(by omega)).2 < (L2[j + 1]'hj).1) ∧
    (∀ t (ht : t < C.length), (C[t]'ht).1 ≤ (C[t]'ht).2) ∧
    (∀ t (ht : t + 1 < C.length), (C[t]'(by omega)).2 < (C[t + 1]'ht).1) ∧
    (∀ i (hi : i < L1.length), ∃ t, ∃ ht : t < C.length,
      (C[t]'ht).1 ≤ (L1[i]'hi).1 ∧ (L1[i]'hi).2 ≤ (C[t]'ht).2) ∧
    (∀ i₁ i₂ (h1 : i₁ < L1.length) (h2 : i₂ < L1.length) t (ht : t < C.length),
      (C[t]'ht).1 ≤ (L1[i₁]'h1).1 → (L1[i₁]'h1).2 ≤ (C[t]'ht).2 →
      (C[t]'ht).1 ≤ (L1[i₂]'h2).1 → (L1[i₂]'h2).2 ≤ (C[t]'ht).2 → i₁ = i₂) ∧
    (∀ j (hj : j < L2.length), ∃ u, ∃ hu : u < C.length,
      (C[u]'hu).1 ≤ (L2[j]'hj).1 ∧ (L2[j]'hj).2 ≤ (C[u]'hu).2) ∧
    (∀ i (hi : i < L1.length) j (hj : j < L2.length),
      (∃ t₁ ∈ Set.Icc (L1[i]'hi).1 (L1[i]'hi).2, ∃ t₂ ∈ Set.Icc (L2[j]'hj).1 (L2[j]'hj).2,
        T.Visible (mkPt t₁ s1.coord) (mkPt t₂ s2.coord)) →
      ∃ t, ∃ ht : t < C.length,
        (C[t]'ht).1 ≤ (L1[i]'hi).1 ∧ (L1[i]'hi).2 ≤ (C[t]'ht).2 ∧
        (C[t]'ht).1 ≤ (L2[j]'hj).1 ∧ (L2[j]'hj).2 ≤ (C[t]'ht).2) := by
  intro L1 L2 C
  have hS1 := horizMaxIntervals_spec T s1 hh1
  have hS2 := horizMaxIntervals_spec T s2 hh2
  have hSC := horizMaxIntervals_spec T (T.globalHorizSide s1.coord) rfl
  have h1_val : ∀ i (hi : i < L1.length), (L1[i]'hi).1 ≤ (L1[i]'hi).2 ∧
      ∀ x ∈ Set.Icc (L1[i]'hi).1 (L1[i]'hi).2, mkPt x s1.coord ∈ T.region := fun i hi ↦ by
    have hm := (hS1.2.2.2 _ _).mp (List.getElem_mem hi)
    exact ⟨hm.2.1, fun x hx ↦ by simpa [hh1] using hm.2.2.2.1 x hx⟩
  have h2_val : ∀ j (hj : j < L2.length), (L2[j]'hj).1 ≤ (L2[j]'hj).2 ∧
      ∀ x ∈ Set.Icc (L2[j]'hj).1 (L2[j]'hj).2, mkPt x s2.coord ∈ T.region := fun j hj ↦ by
    have hm := (hS2.2.2.2 _ _).mp (List.getElem_mem hj)
    exact ⟨hm.2.1, fun x hx ↦ by simpa [hh2] using hm.2.2.2.1 x hx⟩
  have hy0 : 0 ≤ s1.coord :=
    ((h1_val 0 hpos1).2 (L1[0]'hpos1).1 ⟨le_refl _, (h1_val 0 hpos1).1⟩).2.2.1
  refine ⟨h1_val, hS1.2.2.1, h2_val, hS2.2.2.1, fun t ht ↦ (hSC.2.1 t ht).2.1, hSC.2.2.1,
    fun i hi ↦ ?_, fun i₁ i₂ h1 h2 t ht a b c d ↦ ?_, fun j hj ↦ ?_, fun i hi j hj hv ↦ ?_⟩
  · obtain ⟨⟨t, ht⟩, hmem, _⟩ :=
      mem_superlevel_of_horiz_interval T hy0 (le_refl _) (h1_val i hi).1 (h1_val i hi).2
    exact ⟨t, ht, hmem⟩
  · exact congrArg Fin.val (unique_horiz_in_superlevel T s1 hh1 ⟨i₁, h1⟩ ⟨i₂, h2⟩ ⟨t, ht⟩ a b c d)
  · obtain ⟨⟨u, hu⟩, hmem, _⟩ :=
      mem_superlevel_of_horiz_interval T hy0 hy (h2_val j hj).1 (h2_val j hj).2
    exact ⟨u, hu, hmem⟩
  · obtain ⟨⟨t, ht⟩, hmem⟩ := same_superlevel_of_horiz_horiz_visible T hy0 hy (h1_val i hi).1
      (h1_val i hi).2 (h2_val j hj).2 hv
    exact ⟨t, ht, hmem⟩

/-! ## Phase 1 Verification (`exec_extractCellIntervalsStmt`) -/


end Papers.arxiv_2206_02396
