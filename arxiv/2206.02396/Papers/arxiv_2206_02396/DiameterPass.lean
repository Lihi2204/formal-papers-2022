module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.DiameterBridge
public import Papers.arxiv_2206_02396.RealRAMLib


/-!
# Monotone-Stack Real-RAM Pass Subroutines

This module defines the pure algebraic Real-RAM (`Stmt false`) subroutines and single-pass program
`monotoneStackPassProg` used by the linear-time terrain diameter algorithm of **Theorem 2**
(`thm:diameteroft`, `main.tex:438-446`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"*
(`arXiv:2206.02396`), together with their frame-preserving execution lemmas and the inner pop-loop
simulation `exec_popLoop`.

## Main definitions

* `Papers.arxiv_2206_02396.monotoneStackPassProg`: pure Real-RAM (`Stmt false`) linear-time
  monotone-stack pass evaluating all positive-slope 2-vertex grounded chords.
* `Papers.arxiv_2206_02396.BestSegInv`, `ActiveTerrainLoaded`, `StackMatches`: Real-RAM state
  invariants for the active terrain buffer, monotone stack array, and best visible segment.

## Main results

* `Papers.arxiv_2206_02396.exec_checkPushCandStmt`, `exec_checkWallCandStmt`,
  `exec_checkPopCandStmt`: constant-time verification of pushed, right-wall, and popped chord
  candidates.
* `Papers.arxiv_2206_02396.exec_popLoop`: exact simulation and amortized step bound of the inner
  monotone-stack pop loop.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Pure Real-RAM (`Stmt false`) Monotone-Stack Diameter Algorithm -/

/-- Expression for `rayBaseX (Q u) (Q w)` reading `xs` from `arrR 2` and `gy` from `arrR 3`. -/
@[expose] def rayBaseXExpr (uE wE : NExpr) : RExpr :=
  .sub (.load 2 uE)
    (.div (.mul (.load 3 uE) (.sub (.load 2 wE) (.load 2 uE)))
          (.sub (.load 3 wE) (.load 3 uE)))

/-- Evaluation formula for `rayBaseXExpr`. -/
theorem evalR_rayBaseXExpr (uE wE : NExpr) (σ : RealRAMState) :
    evalR (rayBaseXExpr uE wE) σ =
      σ.arrR 2 (evalN uE σ) -
        σ.arrR 3 (evalN uE σ) * (σ.arrR 2 (evalN wE σ) - σ.arrR 2 (evalN uE σ)) /
          (σ.arrR 3 (evalN wE σ) - σ.arrR 3 (evalN uE σ)) := rfl

/-- Update best segment `(regR 0..4)` if candidate `(regR 5..8)` has strictly larger distance. -/
@[expose] def updateBestStmt : Stmt false :=
  seqList [
    .setR 9 (RExpr.dist (.reg 5) (.reg 6) (.reg 7) (.reg 8)),
    Stmt.ifThen (.rlt (.reg 0) (.reg 9)) (seqList [
      .setR 0 (.reg 9),
      .setR 1 (.reg 5),
      .setR 2 (.reg 6),
      .setR 3 (.reg 7),
      .setR 4 (.reg 8)
    ])
  ]

/-- Check popped-triple candidate `(u = regN 3, w = regN 4, k = regN 2)` and update `regR 0..4`. -/
@[expose] def checkPopCandStmt : Stmt false :=
  seqList [
    .setR 11 (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
      (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 3 (.reg 2))),
    Stmt.ifThen (.band (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) (.rlt (.reg 11) (.const 0)))
      (seqList [
        .setR 13 (rayBaseXExpr (.reg 3) (.reg 4)),
        Stmt.ifThen (.rle (.load 2 (.const 0)) (.reg 13)) (seqList [
          .setN 6 (.sub (.reg 2) (.const 1)),
          .setR 10 (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
            (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 6)) (.load 4 (.reg 6))),
          .setR 11 (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
            (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 4 (.reg 2))),
          .setR 12 (.div (.reg 10) (.sub (.reg 10) (.reg 11))),
          .setR 5 (.reg 13),
          .setR 6 (.const 0),
          .setR 7 (.add (.load 2 (.reg 6))
            (.mul (.reg 12) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))),
          .setR 8 (.add (.load 4 (.reg 6))
            (.mul (.reg 12) (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))),
          updateBestStmt
        ])
      ])
  ]

/-- Check pushed-pair candidate `(u = regN 3, w = regN 4)` and update `regR 0..4`. -/
@[expose] def checkPushCandStmt : Stmt false :=
  Stmt.ifThen (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) (seqList [
    .setR 13 (rayBaseXExpr (.reg 3) (.reg 4)),
    Stmt.ifThen (.rle (.load 2 (.const 0)) (.reg 13)) (seqList [
      .setR 5 (.reg 13),
      .setR 6 (.const 0),
      .setR 7 (.load 2 (.reg 4)),
      .setR 8 (.load 3 (.reg 4)),
      updateBestStmt
    ])
  ])

/-- Check final-stack right-wall candidate `(u = regN 3, w = regN 4)` and update `regR 0..4`. -/
@[expose] def checkWallCandStmt : Stmt false :=
  Stmt.ifThen (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) (seqList [
    .setR 13 (rayBaseXExpr (.reg 3) (.reg 4)),
    Stmt.ifThen (.rle (.load 2 (.const 0)) (.reg 13)) (seqList [
      .setR 5 (.reg 13),
      .setR 6 (.const 0),
      .setR 7 (.load 2 (.reg 0)),
      .setR 8 (.add (.load 3 (.reg 3))
        (.mul (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
          (.div (.sub (.load 2 (.reg 0)) (.load 2 (.reg 3)))
                (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3)))))),
      updateBestStmt
    ])
  ])

/-- Guard for the inner monotone-stack pop loop:
`2 ≤ top ∧ cross2(Q st[top-2], Q st[top-1], Q k) ≤ 0`. -/
@[expose] def popLoopCond : BExpr :=
  .band (.nle (.const 2) (.reg 1))
    (.rle (RExpr.cross2Expr
      (.load 2 (.load 0 (.sub (.reg 1) (.const 2))))
      (.load 3 (.load 0 (.sub (.reg 1) (.const 2))))
      (.load 2 (.load 0 (.sub (.reg 1) (.const 1))))
      (.load 3 (.load 0 (.sub (.reg 1) (.const 1))))
      (.load 2 (.reg 2))
      (.load 3 (.reg 2))) (.const 0))

/-- Evaluation formula for `popLoopCond`. -/
theorem evalB_popLoopCond (σ : RealRAMState) :
    evalB popLoopCond σ =
      (decide (2 ≤ σ.regN 1) &&
        decide (cross2
          (mkPt (σ.arrR 2 (σ.arrN 0 (σ.regN 1 - 2))) (σ.arrR 3 (σ.arrN 0 (σ.regN 1 - 2))))
          (mkPt (σ.arrR 2 (σ.arrN 0 (σ.regN 1 - 1))) (σ.arrR 3 (σ.arrN 0 (σ.regN 1 - 1))))
          (mkPt (σ.arrR 2 (σ.regN 2)) (σ.arrR 3 (σ.regN 2))) ≤ 0)) := by
  rw [popLoopCond, evalB_band, evalB_nle, evalB_rle, evalR_cross2]
  simp only [evalR, evalN]; congr 1

/-- Initialization of `monotoneStackPassProg`: loads base segment and stack `[0]`. -/
@[expose] def passInitStmt : Stmt false :=
  seqList [
    .setR 0 (.sub (.load 2 (.reg 0)) (.load 2 (.const 0))),
    .setR 1 (.load 2 (.const 0)),
    .setR 2 (.const 0),
    .setR 3 (.load 2 (.reg 0)),
    .setR 4 (.const 0),
    .storeN 0 (.const 0) (.const 0),
    .setN 1 (.const 1),
    .setN 2 (.const 1)
  ]

/-- Sequential composition expansion of `passInitStmt`. -/
theorem passInitStmt_eq_seq :
    passInitStmt =
      .seq (.setR 0 (.sub (.load 2 (.reg 0)) (.load 2 (.const 0))))
        (.seq (.setR 1 (.load 2 (.const 0)))
          (.seq (.setR 2 (.const 0))
            (.seq (.setR 3 (.load 2 (.reg 0)))
              (.seq (.setR 4 (.const 0))
                (.seq (.storeN 0 (.const 0) (.const 0))
                  (.seq (.setN 1 (.const 1)) (.setN 2 (.const 1)))))))) := rfl

/-- Body of the inner monotone-stack pop loop. -/
@[expose] def passPopBody : Stmt false :=
  seqList [
    .setN 3 (.load 0 (.sub (.reg 1) (.const 2))),
    .setN 4 (.load 0 (.sub (.reg 1) (.const 1))),
    checkPopCandStmt,
    .setN 1 (.sub (.reg 1) (.const 1))
  ]

/-- Inner monotone-stack pop loop. -/
@[expose] def passPopLoop : Stmt false :=
  .whileLoop popLoopCond passPopBody

/-- Outer monotone-stack loop `k = 1..m`. -/
@[expose] def passOuterLoop : Stmt false :=
  .whileLoop (.nle (.reg 2) (.reg 0))
    (.seq passPopLoop
      (seqList [
        .setN 3 (.load 0 (.sub (.reg 1) (.const 1))),
        .setN 4 (.reg 2),
        checkPushCandStmt,
        .storeN 0 (.reg 1) (.reg 2),
        .setN 1 (.add (.reg 1) (.const 1)),
        .setN 2 (.add (.reg 2) (.const 1))
      ]))

/-- Final scan of remaining stack edges for right-wall exits. -/
@[expose] def passFinalScan : Stmt false :=
  Stmt.forRange 5 (.const 0) (.sub (.reg 1) (.const 1)) (seqList [
    .setN 3 (.load 0 (.reg 5)),
    .setN 4 (.load 0 (.add (.reg 5) (.const 1))),
    checkWallCandStmt
  ])

/-- Single left-to-right monotone-stack pass on the terrain currently loaded in
`(regN 0 = m, arrR 2 = xs, arrR 3 = groundedYs, arrR 4 = ys)`, storing the best base-touching
visible segment in `(regR 1, regR 2) -- (regR 3, regR 4)` and its length in `regR 0`. -/
@[expose] def monotoneStackPassProg : Stmt false :=
  .seq passInitStmt (.seq passOuterLoop passFinalScan)


/-! ## Verification of Real-RAM Subroutines and Theorem 2 -/

/-- State predicate asserting that `(regR 1, regR 2) -- (regR 3, regR 4)` is a valid base-touching
visible segment in `T` whose Euclidean length is `regR 0`. -/
@[expose] def BestSegInv (T : Terrain) (σ : RealRAMState) : Prop :=
  let p := mkPt (σ.regR 1) (σ.regR 2)
  let q := mkPt (σ.regR 3) (σ.regR 4)
  p ∈ T.base ∧ T.Visible p q ∧ dist p q = σ.regR 0

/-- Characterization of `BestSegInv`. -/
theorem bestSegInv_iff (T : Terrain) (σ : RealRAMState) :
    BestSegInv T σ ↔
      let p := mkPt (σ.regR 1) (σ.regR 2)
      let q := mkPt (σ.regR 3) (σ.regR 4)
      p ∈ T.base ∧ T.Visible p q ∧ dist p q = σ.regR 0 := Iff.rfl

/-- Active terrain arrays `(arrR 2 = T.xs, arrR 3 = groundedYs, arrR 4 = T.ys)` loaded with
`regN 0 = T.m`, plus read-only preservation of `(arrR 0, arrR 1)` and uniform high-water bounds. -/
@[expose] def ActiveTerrainLoaded (T : Terrain) (σ : RealRAMState) : Prop :=
  σ.regN 0 = T.m ∧
  (∀ i : Fin (T.m + 1), σ.arrR 2 i.val = T.xs i) ∧
  (∀ i : Fin (T.m + 1), σ.arrR 3 i.val = (T.groundedKnot i) 1) ∧
  (∀ i : Fin (T.m + 1), σ.arrR 4 i.val = T.ys i) ∧
  (∀ id : Fin 16, σ.highR id ≤ T.m + 1) ∧
  (∀ id : Fin 16, σ.highN id ≤ T.m + 1)

/-- Stack array `arrN 0[0..top-1]` matches `st : List (Fin (T.m + 1))` (top-first). -/
@[expose] def StackMatches (T : Terrain) (st : List (Fin (T.m + 1))) (σ : RealRAMState) : Prop :=
  σ.regN 1 = st.length ∧
  ∀ idx (h : idx < st.length), σ.arrN 0 idx = (st[st.length - 1 - idx]'(by omega)).val

/-- Characterization of `StackMatches`. -/
theorem stackMatches_iff (T : Terrain) (st : List (Fin (T.m + 1))) (σ : RealRAMState) :
    StackMatches T st σ ↔
      σ.regN 1 = st.length ∧
      ∀ idx (h : idx < st.length), σ.arrN 0 idx = (st[st.length - 1 - idx]'(by omega)).val :=
  Iff.rfl

/-- Frame-preserving execution lemma for `updateBestStmt`. -/
theorem exec_updateBestStmt {T : Terrain} {σ : RealRAMState}
    (hbest : BestSegInv T σ)
    (hp_base : mkPt (σ.regR 5) (σ.regR 6) ∈ T.base)
    (hvis : T.Visible (mkPt (σ.regR 5) (σ.regR 6)) (mkPt (σ.regR 7) (σ.regR 8))) :
    ∃ σ' t, Exec updateBestStmt σ σ' t ∧
      BestSegInv T σ' ∧
      σ.regR 0 ≤ σ'.regR 0 ∧
      dist (mkPt (σ.regR 5) (σ.regR 6)) (mkPt (σ.regR 7) (σ.regR 8)) ≤ σ'.regR 0 ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 10 ≤ r.val → σ'.regR r = σ.regR r) ∧
      t ≤ 40 := by
  let p := mkPt (σ.regR 5) (σ.regR 6)
  let q := mkPt (σ.regR 7) (σ.regR 8)
  let d := dist p q
  let σ₁ := σ.writeRegR 9 d
  have he1 : Exec (b := false) (.setR 9 (RExpr.dist (.reg 5) (.reg 6) (.reg 7) (.reg 8)))
      σ σ₁ (1 + costR (RExpr.dist (.reg 5) (.reg 6) (.reg 7) (.reg 8))) := by
    have hv : evalR (RExpr.dist (.reg 5) (.reg 6) (.reg 7) (.reg 8)) σ = d := by
      rw [evalR_dist]; rfl
    dsimp only [σ₁]; rw [← hv]; exact .setR _ _ _
  have hc1 : 1 + costR (RExpr.dist (.reg 5) (.reg 6) (.reg 7) (.reg 8)) ≤ 20 := by decide
  by_cases hlt : σ.regR 0 < d
  · have hcond : evalB (.rlt (.reg 0) (.reg 9)) σ₁ = true := by
      simp [evalR, σ₁, hlt]
    let σ₂ := ((((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)).writeRegR
      3 (σ.regR 7)).writeRegR 4 (σ.regR 8)
    have hcopy : Exec (b := false) (seqList [
        .setR 0 (.reg 9), .setR 1 (.reg 5), .setR 2 (.reg 6), .setR 3 (.reg 7), .setR 4 (.reg 8)])
        σ₁ σ₂ 10 := by
      simp only [seqList_cons_cons, seqList_singleton]
      have e0 : Exec (b := false) (.setR 0 (.reg 9)) σ₁ (σ₁.writeRegR 0 d) 2 := by
        have hv : evalR (.reg 9) σ₁ = d := by simp [evalR, σ₁]
        rw [← hv]; exact .setR _ _ _
      have e1 : Exec (b := false) (.setR 1 (.reg 5)) (σ₁.writeRegR 0 d)
          ((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)) 2 := by
        have hv : evalR (.reg 5) (σ₁.writeRegR 0 d) = σ.regR 5 := by simp [evalR, σ₁]
        rw [← hv]; exact .setR _ _ _
      have e2 : Exec (b := false) (.setR 2 (.reg 6))
          ((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5))
          (((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)) 2 := by
        have hv : evalR (.reg 6) ((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)) = σ.regR 6 := by
          simp [evalR, σ₁]
        rw [← hv]; exact .setR _ _ _
      have e3 : Exec (b := false) (.setR 3 (.reg 7))
          (((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6))
          ((((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)).writeRegR
            3 (σ.regR 7)) 2 := by
        have hv : evalR (.reg 7)
            (((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)) = σ.regR 7 := by
          simp [evalR, σ₁]
        rw [← hv]; exact .setR _ _ _
      have e4 : Exec (b := false) (.setR 4 (.reg 8))
          ((((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)).writeRegR
            3 (σ.regR 7)) σ₂ 2 := by
        have hv : evalR (.reg 8)
            ((((σ₁.writeRegR 0 d).writeRegR 1 (σ.regR 5)).writeRegR 2 (σ.regR 6)).writeRegR
              3 (σ.regR 7)) = σ.regR 8 := by
          simp [evalR, σ₁]
        dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
      exact .seq e0 (.seq e1 (.seq e2 (.seq e3 e4)))
    refine ⟨σ₂, _,
      .seq he1 (.iteTrue hcond hcopy), ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, by decide⟩
    · refine ⟨by simpa [σ₂, σ₁] using hp_base, by simpa [σ₂, σ₁] using hvis, by simp [σ₂, σ₁, d, p,
      q]⟩
    · simp only [σ₂, σ₁, RealRAMState.writeRegR_regR_ne _ (by decide : (0 : Fin 32) ≠ 4),
        RealRAMState.writeRegR_regR_ne _ (by decide : (0 : Fin 32) ≠ 3),
        RealRAMState.writeRegR_regR_ne _ (by decide : (0 : Fin 32) ≠ 2),
        RealRAMState.writeRegR_regR_ne _ (by decide : (0 : Fin 32) ≠ 1),
        RealRAMState.writeRegR_regR_self]
      exact hlt.le
    · simp [σ₂, σ₁, d, p, q]
    · intro r hr
      have hne4 : r ≠ 4 := fun h ↦ by subst h; omega
      have hne3 : r ≠ 3 := fun h ↦ by subst h; omega
      have hne2 : r ≠ 2 := fun h ↦ by subst h; omega
      have hne1 : r ≠ 1 := fun h ↦ by subst h; omega
      have hne0 : r ≠ 0 := fun h ↦ by subst h; omega
      have hne9 : r ≠ 9 := fun h ↦ by subst h; omega
      simp [σ₂, σ₁, hne4, hne3, hne2, hne1, hne0, hne9]
  · push Not at hlt
    have hcond : evalB (.rlt (.reg 0) (.reg 9)) σ₁ = false := by
      simp [evalR, σ₁, not_lt.mpr hlt]
    refine ⟨σ₁, _,
      .seq he1 (.iteFalse hcond (.skip σ₁)), ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, by decide⟩
    · simpa [BestSegInv, σ₁] using hbest
    · simp [σ₁]
    · simpa [σ₁] using hlt
    · intro r hr
      have hne9 : r ≠ 9 := fun h ↦ by subst h; omega
      simp [σ₁, hne9]

/-- Hoare rule for `checkPushCandStmt`: checks pushed-pair candidate `(u, w)` in `≤ 95` steps with
zero array writes. -/
theorem exec_checkPushCandStmt {T : Terrain} {σ : RealRAMState} {u w : Fin (T.m + 1)}
    (hload : ActiveTerrainLoaded T σ) (hbest : BestSegInv T σ)
    (hu : σ.regN 3 = u.val) (hw : σ.regN 4 = w.val) (huw : u < w)
    (habove : ∀ r : Fin (T.m + 1), r < w →
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    ∃ σ' t, Exec checkPushCandStmt σ σ' t ∧
      BestSegInv T σ' ∧ σ.regR 0 ≤ σ'.regR 0 ∧
      ((T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0) (T.groundedKnot w) ≤
          σ'.regR 0) ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 20 ≤ r.val → σ'.regR r = σ.regR r) ∧
      t ≤ 95 := by
  have hyu : σ.arrR 3 (σ.regN 3) = (T.groundedKnot u) 1 := by rw [hu]; exact hload.2.2.1 u
  have hyw : σ.arrR 3 (σ.regN 4) = (T.groundedKnot w) 1 := by rw [hw]; exact hload.2.2.1 w
  have hxu : σ.arrR 2 (σ.regN 3) = (T.groundedKnot u) 0 := by
    rw [hu, Terrain.groundedKnot_zero_x]; exact hload.2.1 u
  have hxw : σ.arrR 2 (σ.regN 4) = (T.groundedKnot w) 0 := by
    rw [hw, Terrain.groundedKnot_zero_x]; exact hload.2.1 w
  have hx0 : σ.arrR 2 0 = T.leftX := hload.2.1 0
  by_cases hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1
  · have hc1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ = true := by
      simp [evalR, evalN, hyu, hyw, hy]
    let bx := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
    let σ₁ := σ.writeRegR 13 bx
    have he_bx : Exec (b := false) (.setR 13 (rayBaseXExpr (.reg 3) (.reg 4))) σ σ₁
        (1 + costR (rayBaseXExpr (.reg 3) (.reg 4))) := by
      have hv : evalR (rayBaseXExpr (.reg 3) (.reg 4)) σ = bx := by
        simp [rayBaseXExpr, evalR, evalN, hxu, hxw, hyu, hyw, bx, rayBaseX_eq_formula]
      dsimp only [σ₁]; rw [← hv]; exact .setR _ _ _
    by_cases hbase : T.leftX ≤ bx
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₁ = true := by
        simp [evalR, evalN, σ₁, hx0, hbase]
      let σ₂ := (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)).writeRegR
        8 ((T.groundedKnot w) 1)
      have he_set : Exec (b := false) (seqList [
          .setR 5 (.reg 13), .setR 6 (.const 0), .setR 7 (.load 2 (.reg 4)),
          .setR 8 (.load 3 (.reg 4))]) σ₁ σ₂ 10 := by
        simp only [seqList_cons_cons, seqList_singleton]
        have e5 : Exec (b := false) (.setR 5 (.reg 13)) σ₁ (σ₁.writeRegR 5 bx) 2 := by
          have hv : evalR (.reg 13) σ₁ = bx := by simp [evalR, σ₁]
          rw [← hv]; exact .setR _ _ _
        have e6 : Exec (b := false) (.setR 6 (.const 0)) (σ₁.writeRegR 5 bx)
            ((σ₁.writeRegR 5 bx).writeRegR 6 0) 2 := .setR _ _ _
        have e7 : Exec (b := false) (.setR 7 (.load 2 (.reg 4)))
            ((σ₁.writeRegR 5 bx).writeRegR 6 0)
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) 3 := by
          have hv : evalR (.load 2 (.reg 4)) ((σ₁.writeRegR 5 bx).writeRegR 6 0) =
              (T.groundedKnot w) 0 := by simp [evalR, evalN, σ₁, hxw]
          rw [← hv]; exact .setR _ _ _
        have e8 : Exec (b := false) (.setR 8 (.load 3 (.reg 4)))
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) σ₂ 3 := by
          have hv : evalR (.load 3 (.reg 4))
              (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) =
              (T.groundedKnot w) 1 := by simp [evalR, evalN, σ₁, hyw]
          dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
        exact .seq e5 (.seq e6 (.seq e7 e8))
      obtain ⟨hp_b, hvis⟩ := grounded_chord_visible_of_push huw hy hbase habove
      have hq_eq : mkPt (σ₂.regR 7) (σ₂.regR 8) = T.groundedKnot w :=
        point_ext (by simp [σ₂]) (by simp [σ₂])
      have hp_eq : mkPt (σ₂.regR 5) (σ₂.regR 6) = mkPt bx 0 :=
        point_ext (by simp [σ₂]) (by simp [σ₂])
      have hbest₂ : BestSegInv T σ₂ := by simpa [BestSegInv, σ₂, σ₁] using hbest
      obtain ⟨σ₃, tu, heu, hbest₃, hge0, hged, hN, hAR, hAN, hHR, hHN, hR20, htu⟩ :=
        exec_updateBestStmt hbest₂ (hp_eq ▸ hp_b) (hp_eq ▸ hq_eq ▸ hvis)
      have hbody : Exec (b := false) (seqList [
          .setR 5 (.reg 13), .setR 6 (.const 0), .setR 7 (.load 2 (.reg 4)),
          .setR 8 (.load 3 (.reg 4)), updateBestStmt]) σ₁ σ₃ (10 + tu) := by
        simp only [seqList_cons_cons, seqList_singleton] at he_set ⊢
        -- Re-associate `he_set` with `heu`.
        have e5 : Exec (b := false) (.setR 5 (.reg 13)) σ₁ (σ₁.writeRegR 5 bx) 2 := by
          have hv : evalR (.reg 13) σ₁ = bx := by simp [evalR, σ₁]
          rw [← hv]; exact .setR _ _ _
        have e6 : Exec (b := false) (.setR 6 (.const 0)) (σ₁.writeRegR 5 bx)
            ((σ₁.writeRegR 5 bx).writeRegR 6 0) 2 := .setR _ _ _
        have e7 : Exec (b := false) (.setR 7 (.load 2 (.reg 4)))
            ((σ₁.writeRegR 5 bx).writeRegR 6 0)
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) 3 := by
          have hv : evalR (.load 2 (.reg 4)) ((σ₁.writeRegR 5 bx).writeRegR 6 0) =
              (T.groundedKnot w) 0 := by simp [evalR, evalN, σ₁, hxw]
          rw [← hv]; exact .setR _ _ _
        have e8 : Exec (b := false) (.setR 8 (.load 3 (.reg 4)))
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) σ₂ 3 := by
          have hv : evalR (.load 3 (.reg 4))
              (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 ((T.groundedKnot w) 0)) =
              (T.groundedKnot w) 1 := by simp [evalR, evalN, σ₁, hyw]
          dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
        have hc := Exec.seq e5 (.seq e6 (.seq e7 (.seq e8 heu)))
        have hsum : 2 + (2 + (3 + (3 + tu))) = 10 + tu := by omega
        rwa [hsum] at hc
      have hfull : Exec checkPushCandStmt σ σ₃ _ :=
        .iteTrue hc1 (.seq he_bx (.iteTrue hc2 hbody))
      refine ⟨σ₃, _, hfull, hbest₃, by simpa [σ₂, σ₁] using hge0,
        fun _ _ ↦ by simpa [hp_eq, hq_eq, bx] using hged,
        hN, hAR, hAN, hHR, hHN, fun r hr ↦ ?_, ?_⟩
      · have h1 := hR20 r (by omega)
        have hne8 : r ≠ 8 := fun h ↦ by subst h; omega
        have hne7 : r ≠ 7 := fun h ↦ by subst h; omega
        have hne6 : r ≠ 6 := fun h ↦ by subst h; omega
        have hne5 : r ≠ 5 := fun h ↦ by subst h; omega
        have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
        simpa [σ₂, σ₁, hne8, hne7, hne6, hne5, hne13] using h1
      · have hcA : costB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) = 5 := rfl
        have hcB : costB (.rle (.load 2 (.const 0)) (.reg 13)) = 4 := rfl
        have hcC : costR (rayBaseXExpr (.reg 3) (.reg 4)) = 17 := rfl
        omega
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₁ = false := by
        simp [evalR, evalN, σ₁, hx0, hbase]
      refine ⟨σ₁, _,
        .iteTrue hc1 (.seq he_bx (.iteFalse hc2 (.skip σ₁))),
        by simpa [BestSegInv, σ₁] using hbest, by simp [σ₁], fun _ hb ↦ (hbase hb).elim,
        rfl, rfl, rfl, rfl, rfl, fun r hr ↦ by
          have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
          simp [σ₁, hne13], by decide⟩
  · have hc1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ = false := by
      simp [evalR, evalN, hyu, hyw, hy]
    refine ⟨σ, 1 + costB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) + 0,
      .iteFalse hc1 (.skip σ), hbest, le_refl _, fun h' _ ↦ (hy h').elim,
      rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, by decide⟩

/-- Hoare rule for `checkWallCandStmt`: checks final-stack right-wall candidate `(u, w)` in
`≤ 115` steps with zero array writes. -/
theorem exec_checkWallCandStmt {T : Terrain} {σ : RealRAMState} {u w : Fin (T.m + 1)}
    (hload : ActiveTerrainLoaded T σ) (hbest : BestSegInv T σ)
    (hu : σ.regN 3 = u.val) (hw : σ.regN 4 = w.val) (huw : u < w)
    (habove : ∀ r : Fin (T.m + 1),
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    ∃ σ' t, Exec checkWallCandStmt σ σ' t ∧
      BestSegInv T σ' ∧ σ.regR 0 ≤ σ'.regR 0 ∧
      ((T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
          (mkPt T.rightX (lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX)) ≤ σ'.regR 0) ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 20 ≤ r.val → σ'.regR r = σ.regR r) ∧
      t ≤ 115 := by
  have hyu : σ.arrR 3 (σ.regN 3) = (T.groundedKnot u) 1 := by rw [hu]; exact hload.2.2.1 u
  have hyw : σ.arrR 3 (σ.regN 4) = (T.groundedKnot w) 1 := by rw [hw]; exact hload.2.2.1 w
  have hxu : σ.arrR 2 (σ.regN 3) = (T.groundedKnot u) 0 := by
    rw [hu, Terrain.groundedKnot_zero_x]; exact hload.2.1 u
  have hxw : σ.arrR 2 (σ.regN 4) = (T.groundedKnot w) 0 := by
    rw [hw, Terrain.groundedKnot_zero_x]; exact hload.2.1 w
  have hx0 : σ.arrR 2 0 = T.leftX := hload.2.1 0
  have hxm : σ.arrR 2 (σ.regN 0) = T.rightX := by rw [hload.1]; exact hload.2.1 (Fin.last T.m)
  by_cases hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1
  · have hc1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ = true := by
      simp [evalR, evalN, hyu, hyw, hy]
    let bx := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
    let ly := lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX
    let σ₁ := σ.writeRegR 13 bx
    have he_bx : Exec (b := false) (.setR 13 (rayBaseXExpr (.reg 3) (.reg 4))) σ σ₁
        (1 + costR (rayBaseXExpr (.reg 3) (.reg 4))) := by
      have hv : evalR (rayBaseXExpr (.reg 3) (.reg 4)) σ = bx := by
        simp [rayBaseXExpr, evalR, evalN, hxu, hxw, hyu, hyw, bx, rayBaseX_eq_formula]
      dsimp only [σ₁]; rw [← hv]; exact .setR _ _ _
    by_cases hbase : T.leftX ≤ bx
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₁ = true := by
        simp [evalR, evalN, σ₁, hx0, hbase]
      let σ₂ := (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 T.rightX).writeRegR 8 ly
      obtain ⟨hp_b, _, hvis⟩ := grounded_chord_visible_of_wall huw hy hbase habove
      have hp_eq : mkPt (σ₂.regR 5) (σ₂.regR 6) = mkPt bx 0 :=
        point_ext (by simp [σ₂]) (by simp [σ₂])
      have hq_eq : mkPt (σ₂.regR 7) (σ₂.regR 8) = mkPt T.rightX ly :=
        point_ext (by simp [σ₂]) (by simp [σ₂])
      have hbest₂ : BestSegInv T σ₂ := by simpa [BestSegInv, σ₂, σ₁] using hbest
      obtain ⟨σ₃, tu, heu, hbest₃, hge0, hged, hN, hAR, hAN, hHR, hHN, hR20, htu⟩ :=
        exec_updateBestStmt hbest₂ (hp_eq ▸ hp_b) (hp_eq ▸ hq_eq ▸ hvis)
      have hbody : Exec (b := false) (seqList [
          .setR 5 (.reg 13), .setR 6 (.const 0), .setR 7 (.load 2 (.reg 0)),
          .setR 8 (.add (.load 3 (.reg 3))
            (.mul (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
              (.div (.sub (.load 2 (.reg 0)) (.load 2 (.reg 3)))
                    (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3)))))),
          updateBestStmt]) σ₁ σ₃ (2 + (2 + (3 + (21 + tu)))) := by
        simp only [seqList_cons_cons, seqList_singleton]
        have e5 : Exec (b := false) (.setR 5 (.reg 13)) σ₁ (σ₁.writeRegR 5 bx) 2 := by
          have hv : evalR (.reg 13) σ₁ = bx := by simp [evalR, σ₁]
          rw [← hv]; exact .setR _ _ _
        have e6 : Exec (b := false) (.setR 6 (.const 0)) (σ₁.writeRegR 5 bx)
            ((σ₁.writeRegR 5 bx).writeRegR 6 0) 2 := .setR _ _ _
        have e7 : Exec (b := false) (.setR 7 (.load 2 (.reg 0)))
            ((σ₁.writeRegR 5 bx).writeRegR 6 0)
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 T.rightX) 3 := by
          have hv : evalR (.load 2 (.reg 0)) ((σ₁.writeRegR 5 bx).writeRegR 6 0) = T.rightX := by
            simp [evalR, evalN, σ₁, hxm]
          rw [← hv]; exact .setR _ _ _
        have e8 : Exec (b := false) (.setR 8 (.add (.load 3 (.reg 3))
            (.mul (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
              (.div (.sub (.load 2 (.reg 0)) (.load 2 (.reg 3)))
                    (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3)))))))
            (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 T.rightX) σ₂ 21 := by
          have hv : evalR (.add (.load 3 (.reg 3))
              (.mul (.sub (.load 3 (.reg 4)) (.load 3 (.reg 3)))
                (.div (.sub (.load 2 (.reg 0)) (.load 2 (.reg 3)))
                      (.sub (.load 2 (.reg 4)) (.load 2 (.reg 3))))))
              (((σ₁.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 T.rightX) = ly := by
            simp [evalR, evalN, σ₁, hxu, hxw, hyu, hyw, hxm, ly, lineY_eq_formula]
          dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
        exact .seq e5 (.seq e6 (.seq e7 (.seq e8 heu)))
      have hfull : Exec checkWallCandStmt σ σ₃ _ :=
        .iteTrue hc1 (.seq he_bx (.iteTrue hc2 hbody))
      refine ⟨σ₃, _, hfull, hbest₃, by simpa [σ₂, σ₁] using hge0,
        fun _ _ ↦ by simpa [hp_eq, hq_eq, bx, ly] using hged,
        hN, hAR, hAN, hHR, hHN, fun r hr ↦ ?_, ?_⟩
      · have h1 := hR20 r (by omega)
        have hne8 : r ≠ 8 := fun h ↦ by subst h; omega
        have hne7 : r ≠ 7 := fun h ↦ by subst h; omega
        have hne6 : r ≠ 6 := fun h ↦ by subst h; omega
        have hne5 : r ≠ 5 := fun h ↦ by subst h; omega
        have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
        simpa [σ₂, σ₁, hne8, hne7, hne6, hne5, hne13] using h1
      · have hcA : costB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) = 5 := rfl
        have hcB : costB (.rle (.load 2 (.const 0)) (.reg 13)) = 4 := rfl
        have hcC : costR (rayBaseXExpr (.reg 3) (.reg 4)) = 17 := rfl
        omega
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₁ = false := by
        simp [evalR, evalN, σ₁, hx0, hbase]
      refine ⟨σ₁, _, .iteTrue hc1 (.seq he_bx (.iteFalse hc2 (.skip σ₁))),
        by simpa [BestSegInv, σ₁] using hbest, by simp [σ₁], fun _ hb ↦ (hbase hb).elim,
        rfl, rfl, rfl, rfl, rfl, fun r hr ↦ by
          have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
          simp [σ₁, hne13], by decide⟩
  · have hc1 : evalB (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4))) σ = false := by
      simp [evalR, evalN, hyu, hyw, hy]
    refine ⟨σ, _, .iteFalse hc1 (.skip σ), hbest, le_refl _, fun h' _ ↦ (hy h').elim,
      rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, by decide⟩

/-- Hoare rule for `checkPopCandStmt`: checks popped-triple candidate `(u, w, k)` in `≤ 180` steps
with zero array writes. -/
theorem exec_checkPopCandStmt {T : Terrain} {σ : RealRAMState}
    {u w k : Fin (T.m + 1)} (hload : ActiveTerrainLoaded T σ) (hbest : BestSegInv T σ)
    (hu : σ.regN 3 = u.val) (hw : σ.regN 4 = w.val) (hk : σ.regN 2 = k.val)
    (huw : u < w) (hwk : w < k)
    (habove : ∀ r : Fin (T.m + 1), r < k →
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    ∃ σ' t, Exec checkPopCandStmt σ σ' t ∧
      BestSegInv T σ' ∧ σ.regR 0 ≤ σ'.regR 0 ∧
      ((T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
          (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
            (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) ≤ σ'.regR 0) ∧
      (∀ r : Fin 32, r ≠ 6 → σ'.regN r = σ.regN r) ∧
      σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 20 ≤ r.val → σ'.regR r = σ.regR r) ∧
      t ≤ 190 := by
  have hk1 : 1 ≤ k.val := by have : w.val < k.val := hwk; omega
  have hxu : σ.arrR 2 (σ.regN 3) = (T.groundedKnot u) 0 := by
    rw [hu, Terrain.groundedKnot_zero_x]; exact hload.2.1 u
  have hyu : σ.arrR 3 (σ.regN 3) = (T.groundedKnot u) 1 := by rw [hu]; exact hload.2.2.1 u
  have hxw : σ.arrR 2 (σ.regN 4) = (T.groundedKnot w) 0 := by
    rw [hw, Terrain.groundedKnot_zero_x]; exact hload.2.1 w
  have hyw : σ.arrR 3 (σ.regN 4) = (T.groundedKnot w) 1 := by rw [hw]; exact hload.2.2.1 w
  have hxk : σ.arrR 2 (σ.regN 2) = (T.groundedKnot k) 0 := by
    rw [hk, Terrain.groundedKnot_zero_x]; exact hload.2.1 k
  have hyk : σ.arrR 3 (σ.regN 2) = (T.groundedKnot k) 1 := by rw [hk]; exact hload.2.2.1 k
  have hx0 : σ.arrR 2 0 = T.leftX := hload.2.1 0
  let cr := cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k)
  let σ₁ := σ.writeRegR 11 cr
  have he_cr : Exec (b := false) (.setR 11 (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
      (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 3 (.reg 2)))) σ σ₁ 24 := by
    have hv : evalR (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
        (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 3 (.reg 2))) σ = cr := by
      rw [evalR_cross2]
      have p1 : mkPt (evalR (.load 2 (.reg 3)) σ) (evalR (.load 3 (.reg 3)) σ) =
          T.groundedKnot u := point_ext (by simp [evalR, evalN, hxu]) (by simp [evalR, evalN, hyu])
      have p2 : mkPt (evalR (.load 2 (.reg 4)) σ) (evalR (.load 3 (.reg 4)) σ) =
          T.groundedKnot w := point_ext (by simp [evalR, evalN, hxw]) (by simp [evalR, evalN, hyw])
      have p3 : mkPt (evalR (.load 2 (.reg 2)) σ) (evalR (.load 3 (.reg 2)) σ) =
          T.groundedKnot k := point_ext (by simp [evalR, evalN, hxk]) (by simp [evalR, evalN, hyk])
      rw [p1, p2, p3]
    dsimp only [σ₁]; rw [← hv]; exact .setR _ _ _
  by_cases hguard : (T.groundedKnot u) 1 < (T.groundedKnot w) 1 ∧ cr < 0
  · obtain ⟨hy, hcr_neg⟩ := hguard
    have hc1 : evalB (.band (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4)))
        (.rlt (.reg 11) (.const 0))) σ₁ = true := by
      simp [evalR, evalN, σ₁, hyu, hyw, hy, hcr_neg]
    let bx := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
    let σ₂ := σ₁.writeRegR 13 bx
    have he_bx : Exec (b := false) (.setR 13 (rayBaseXExpr (.reg 3) (.reg 4))) σ₁ σ₂
        (1 + costR (rayBaseXExpr (.reg 3) (.reg 4))) := by
      have hv : evalR (rayBaseXExpr (.reg 3) (.reg 4)) σ₁ = bx := by
        simp [rayBaseXExpr, evalR, evalN, σ₁, hxu, hxw, hyu, hyw, bx, rayBaseX_eq_formula]
      dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
    by_cases hbase : T.leftX ≤ bx
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₂ = true := by
        simp [evalR, evalN, σ₂, σ₁, hx0, hbase]
      let km1 : Fin (T.m + 1) := ⟨k.val - 1, by omega⟩
      let e₁ := T.upperVertex km1
      let e₂ := T.upperVertex k
      let c1v := cross2 (T.groundedKnot u) (T.groundedKnot w) e₁
      let c2v := cross2 (T.groundedKnot u) (T.groundedKnot w) e₂
      let tv := c1v / (c1v - c2v)
      let qx := e₁ 0 + tv * (e₂ 0 - e₁ 0)
      let qy := e₁ 1 + tv * (e₂ 1 - e₁ 1)
      let σa := σ₂.writeRegN 6 km1.val
      let σb := σa.writeRegR 10 c1v
      let σc := σb.writeRegR 11 c2v
      let σd := σc.writeRegR 12 tv
      let σe := (((σd.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 qx).writeRegR 8 qy
      have he_a : Exec (b := false) (.setN 6 (.sub (.reg 2) (.const 1))) σ₂ σa 4 := by
        have hv : evalN (.sub (.reg 2) (.const 1)) σ₂ = km1.val := by
          simp [evalN, σ₂, σ₁, hk, km1]
        dsimp only [σa]; rw [← hv]; exact .setN _ _ _
      have hxkm1 : σa.arrR 2 (σa.regN 6) = e₁ 0 := by
        simp only [σa, σ₂, σ₁, RealRAMState.writeRegN_arrR, RealRAMState.writeRegR_arrR,
          RealRAMState.writeRegN_regN_self, e₁, Terrain.upperVertex_zero]
        exact hload.2.1 km1
      have hykm1 : σa.arrR 4 (σa.regN 6) = e₁ 1 := by
        simp only [σa, σ₂, σ₁, RealRAMState.writeRegN_arrR, RealRAMState.writeRegR_arrR,
          RealRAMState.writeRegN_regN_self, e₁, Terrain.upperVertex_one]
        exact hload.2.2.2.1 km1
      have hxk_u : σa.arrR 2 (σa.regN 2) = e₂ 0 := by
        simp only [σa, σ₂, σ₁, RealRAMState.writeRegN_arrR, RealRAMState.writeRegR_arrR,
          RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 6),
          RealRAMState.writeRegR_regN, hk, e₂, Terrain.upperVertex_zero]
        exact hload.2.1 k
      have hyk_u : σa.arrR 4 (σa.regN 2) = e₂ 1 := by
        simp only [σa, σ₂, σ₁, RealRAMState.writeRegN_arrR, RealRAMState.writeRegR_arrR,
          RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 6),
          RealRAMState.writeRegR_regN, hk, e₂, Terrain.upperVertex_one]
        exact hload.2.2.2.1 k
      have he_b : Exec (b := false) (.setR 10 (RExpr.cross2Expr (.load 2 (.reg 3))
          (.load 3 (.reg 3)) (.load 2 (.reg 4)) (.load 3 (.reg 4))
          (.load 2 (.reg 6)) (.load 4 (.reg 6)))) σa σb 24 := by
        have hv : evalR (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
            (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 6)) (.load 4 (.reg 6))) σa =
            c1v := by
          rw [evalR_cross2]
          have p1 : mkPt (evalR (.load 2 (.reg 3)) σa) (evalR (.load 3 (.reg 3)) σa) =
              T.groundedKnot u := point_ext (by simp [evalR, evalN, σa, σ₂, σ₁, hxu])
                (by simp [evalR, evalN, σa, σ₂, σ₁, hyu])
          have p2 : mkPt (evalR (.load 2 (.reg 4)) σa) (evalR (.load 3 (.reg 4)) σa) =
              T.groundedKnot w := point_ext (by simp [evalR, evalN, σa, σ₂, σ₁, hxw])
                (by simp [evalR, evalN, σa, σ₂, σ₁, hyw])
          have p3 : mkPt (evalR (.load 2 (.reg 6)) σa) (evalR (.load 4 (.reg 6)) σa) = e₁ :=
            point_ext (by simp [evalR, evalN, hxkm1]) (by simp [evalR, evalN, hykm1])
          rw [p1, p2, p3]
        dsimp only [σb]; rw [← hv]; exact .setR _ _ _
      have he_c : Exec (b := false) (.setR 11 (RExpr.cross2Expr (.load 2 (.reg 3))
          (.load 3 (.reg 3)) (.load 2 (.reg 4)) (.load 3 (.reg 4))
          (.load 2 (.reg 2)) (.load 4 (.reg 2)))) σb σc 24 := by
        have hv : evalR (RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
            (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 4 (.reg 2))) σb =
            c2v := by
          rw [evalR_cross2]
          have p1 : mkPt (evalR (.load 2 (.reg 3)) σb) (evalR (.load 3 (.reg 3)) σb) =
              T.groundedKnot u := point_ext (by simp [evalR, evalN, σb, σa, σ₂, σ₁, hxu])
                (by simp [evalR, evalN, σb, σa, σ₂, σ₁, hyu])
          have p2 : mkPt (evalR (.load 2 (.reg 4)) σb) (evalR (.load 3 (.reg 4)) σb) =
              T.groundedKnot w := point_ext (by simp [evalR, evalN, σb, σa, σ₂, σ₁, hxw])
                (by simp [evalR, evalN, σb, σa, σ₂, σ₁, hyw])
          have p3 : mkPt (evalR (.load 2 (.reg 2)) σb) (evalR (.load 4 (.reg 2)) σb) = e₂ :=
            point_ext (by simp [evalR, evalN, σb, hxk_u]) (by simp [evalR, evalN, σb, hyk_u])
          rw [p1, p2, p3]
        dsimp only [σc]; rw [← hv]; exact .setR _ _ _
      have he_d : Exec (b := false) (.setR 12 (.div (.reg 10) (.sub (.reg 10) (.reg 11))))
          σc σd 6 := by
        have hv : evalR (.div (.reg 10) (.sub (.reg 10) (.reg 11))) σc = tv := by
          simp [evalR, σc, σb, tv]
        dsimp only [σd]; rw [← hv]; exact .setR _ _ _
      have hw_le_km1 : (T.groundedKnot w) 0 ≤ T.xs km1 := by
        simp only [Terrain.groundedKnot_zero_x]
        exact T.hxs.monotone (Fin.mk_le_mk.mpr (by have : w.val < k.val := hwk; omega))
      obtain ⟨hp_b, _, hvis⟩ := grounded_chord_visible_of_pop hk1
        (by simp only [Terrain.groundedKnot_zero_x]; exact T.hxs huw) hy
        (T.groundedKnot_mem_region u) hw_le_km1 hbase habove hcr_neg
      have hp_eq : mkPt (σe.regR 5) (σe.regR 6) = mkPt bx 0 :=
        point_ext (by simp [σe]) (by simp [σe])
      have hq_eq : mkPt (σe.regR 7) (σe.regR 8) =
          rayEdgeHit (T.groundedKnot u) (T.groundedKnot w) e₁ e₂ :=
        point_ext (by simp [σe, qx, rayEdgeHit_zero, tv, c1v, c2v])
          (by simp [σe, qy, rayEdgeHit_one, tv, c1v, c2v])
      have hbest_e : BestSegInv T σe := by
        simpa [BestSegInv, σe, σd, σc, σb, σa, σ₂, σ₁] using hbest
      obtain ⟨σf, tu, heu, hbest_f, hge0, hged, hN, hAR, hAN, hHR, hHN, hR20, htu⟩ :=
        exec_updateBestStmt hbest_e (hp_eq ▸ hp_b) (hp_eq ▸ hq_eq ▸ hvis)
      have he_e5 : Exec (b := false) (.setR 5 (.reg 13)) σd (σd.writeRegR 5 bx) 2 := by
        have hv : evalR (.reg 13) σd = bx := by simp [evalR, σd, σc, σb, σa, σ₂]
        rw [← hv]; exact .setR _ _ _
      have he_e6 : Exec (b := false) (.setR 6 (.const 0)) (σd.writeRegR 5 bx)
          ((σd.writeRegR 5 bx).writeRegR 6 0) 2 := .setR _ _ _
      have he_e7 : Exec (b := false) (.setR 7 (.add (.load 2 (.reg 6))
          (.mul (.reg 12) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))))
          ((σd.writeRegR 5 bx).writeRegR 6 0)
          (((σd.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 qx)
          (1 + costR (.add (.load 2 (.reg 6))
            (.mul (.reg 12) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6)))))) := by
        have hv : evalR (.add (.load 2 (.reg 6))
            (.mul (.reg 12) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6)))))
            ((σd.writeRegR 5 bx).writeRegR 6 0) = qx := by
          simp [evalR, evalN, σd, σc, σb, hxkm1, hxk_u, qx]
        rw [← hv]; exact .setR _ _ _
      have he_e8 : Exec (b := false) (.setR 8 (.add (.load 4 (.reg 6))
          (.mul (.reg 12) (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))))
          (((σd.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 qx) σe
          (1 + costR (.add (.load 4 (.reg 6))
            (.mul (.reg 12) (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6)))))) := by
        have hv : evalR (.add (.load 4 (.reg 6))
            (.mul (.reg 12) (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6)))))
            (((σd.writeRegR 5 bx).writeRegR 6 0).writeRegR 7 qx) = qy := by
          simp [evalR, evalN, σd, σc, σb, hykm1, hyk_u, qy]
        dsimp only [σe]; rw [← hv]; exact .setR _ _ _
      have hinner := Exec.seq he_a (.seq he_b (.seq he_c (.seq he_d
        (.seq he_e5 (.seq he_e6 (.seq he_e7 (.seq he_e8 heu)))))))
      have hfull : Exec checkPopCandStmt σ σf _ :=
        .seq he_cr (.iteTrue hc1 (.seq he_bx (.iteTrue hc2 hinner)))
      refine ⟨σf, _, hfull, hbest_f,
        by simpa [σe, σd, σc, σb, σa, σ₂, σ₁] using hge0,
        fun _ _ _ ↦ by simpa [hp_eq, hq_eq, bx, e₁, e₂, km1] using hged,
        fun r hr ↦ by rw [hN]; simp [σe, σd, σc, σb, σa, σ₂, σ₁, hr],
        hAR, hAN, hHR, hHN, fun r hr ↦ ?_, ?_⟩
      · have h1 := hR20 r (by omega)
        have hne5 : r ≠ 5 := fun h ↦ by subst h; omega
        have hne6 : r ≠ 6 := fun h ↦ by subst h; omega
        have hne7 : r ≠ 7 := fun h ↦ by subst h; omega
        have hne8 : r ≠ 8 := fun h ↦ by subst h; omega
        have hne10 : r ≠ 10 := fun h ↦ by subst h; omega
        have hne11 : r ≠ 11 := fun h ↦ by subst h; omega
        have hne12 : r ≠ 12 := fun h ↦ by subst h; omega
        have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
        simpa [σe, σd, σc, σb, σa, σ₂, σ₁, hne5, hne6, hne7, hne8, hne10, hne11, hne12,
          hne13] using h1
      · have hcA : costB (.band (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4)))
            (.rlt (.reg 11) (.const 0))) = 9 := rfl
        have hcB : costB (.rle (.load 2 (.const 0)) (.reg 13)) = 4 := rfl
        have hcC : costR (rayBaseXExpr (.reg 3) (.reg 4)) = 17 := rfl
        have hc7 : costR (.add (.load 2 (.reg 6))
            (.mul (.reg 12) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))) = 10 := rfl
        have hc8 : costR (.add (.load 4 (.reg 6))
            (.mul (.reg 12) (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))) = 10 := rfl
        omega
    · have hc2 : evalB (.rle (.load 2 (.const 0)) (.reg 13)) σ₂ = false := by
        simp [evalR, evalN, σ₂, σ₁, hx0, hbase]
      refine ⟨σ₂, _, .seq he_cr (.iteTrue hc1 (.seq he_bx (.iteFalse hc2 (.skip σ₂)))),
        by simpa [BestSegInv, σ₂, σ₁] using hbest, by simp [σ₂, σ₁],
        fun _ hb _ ↦ (hbase hb).elim, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, fun r hr ↦ by
          have hne11 : r ≠ 11 := fun h ↦ by subst h; omega
          have hne13 : r ≠ 13 := fun h ↦ by subst h; omega
          simp [σ₂, σ₁, hne11, hne13], by decide⟩
  · have hc1 : evalB (.band (.rlt (.load 3 (.reg 3)) (.load 3 (.reg 4)))
        (.rlt (.reg 11) (.const 0))) σ₁ = false := by
      have hnot : ¬ ((T.groundedKnot u) 1 < (T.groundedKnot w) 1 ∧ cr < 0) := hguard
      simp only [evalB_band, evalB_rlt, evalR, evalN, σ₁, RealRAMState.writeRegR_arrR,
        RealRAMState.writeRegR_regN,
        RealRAMState.writeRegR_regR_self, hyu, hyw, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      tauto
    refine ⟨σ₁, _, .seq he_cr (.iteFalse hc1 (.skip σ₁)),
      by simpa [BestSegInv, σ₁] using hbest, by simp [σ₁],
      fun hy _ hcr ↦ (hguard ⟨hy, hcr⟩).elim, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, fun r hr ↦ by
        have hne11 : r ≠ 11 := fun h ↦ by subst h; omega
        simp [σ₁, hne11], by decide⟩


/-- Exact simulation of the inner monotone-stack pop loop `passPopLoop` by structural induction
on the functional stack `st`. -/
theorem exec_popLoop (T : Terrain) (k : Fin (T.m + 1)) :
    ∀ (st : List (Fin (T.m + 1))) (σ : RealRAMState),
      ActiveTerrainLoaded T σ → BestSegInv T σ → StackMatches T st σ →
      σ.regN 2 = k.val → st ≠ [] →
      (∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega))) →
      (∀ x ∈ st, x < k) →
      (∀ j, (hj : j + 1 < st.length) → ∀ r : Fin (T.m + 1), r < k →
        0 ≤ cross2 (T.groundedKnot (st[j + 1]'hj)) (T.groundedKnot (st[j]'(by omega)))
          (T.groundedKnot r)) →
      let res := popStack T k st
      ∃ σ' t, Exec passPopLoop σ σ' t ∧
        ActiveTerrainLoaded T σ' ∧ BestSegInv T σ' ∧ StackMatches T res.1 σ' ∧
        σ.regR 0 ≤ σ'.regR 0 ∧
        (∀ (u w : Fin (T.m + 1)), (u, w) ∈ res.2 →
          (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
          T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
          cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 →
          ∀ hk : 1 ≤ k.val,
          dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
            (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
              (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) ≤ σ'.regR 0) ∧
        σ'.regN 0 = σ.regN 0 ∧ σ'.regN 2 = σ.regN 2 ∧
        σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
        σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
        (∀ r : Fin 32, 20 ≤ r.val → σ'.regR r = σ.regR r) ∧
        t ≤ 260 * res.2.length + 50
  | [], _, _, _, _, _, hne, _, _, _ => (hne rfl).elim
  | [w], σ, hload, hbest, hst, hk, _, _, _, _ => by
    have htop1 : σ.regN 1 = 1 := hst.1
    have hcond_f : evalB popLoopCond σ = false := by
      simp [popLoopCond, evalN, htop1]
    have hcost : 1 + costB popLoopCond ≤ 50 := by decide
    refine ⟨σ, _, .whileFalse hcond_f, hload, hbest, by simpa using hst,
      le_refl _, fun _ _ hm ↦ by simp at hm,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl,
      by simp only [popStack_singleton, List.length_nil, mul_zero, zero_add]; exact hcost⟩
  | w :: u :: rest, σ, hload, hbest, hst, hk, _, hstrict, hlt_k, hlower => by
    have hlen : (w :: u :: rest).length = rest.length + 2 := rfl
    have htop : σ.regN 1 = rest.length + 2 := hst.1
    have hu_arr : σ.arrN 0 (σ.regN 1 - 2) = u.val := by
      have h1 := hst.2 rest.length (by simp)
      have hidx : rest.length + 2 - 1 - rest.length = 1 := by omega
      have hge : (w :: u :: rest)[rest.length + 2 - 1 - rest.length]'(by simp) = u := by
        simp only [hidx]; rfl
      rw [htop]
      simpa [hge] using h1
    have hw_arr : σ.arrN 0 (σ.regN 1 - 1) = w.val := by
      have h1 := hst.2 (rest.length + 1) (by simp)
      have hidx : rest.length + 2 - 1 - (rest.length + 1) = 0 := by omega
      have hge : (w :: u :: rest)[rest.length + 2 - 1 - (rest.length + 1)]'(by simp) =
        w := by
        simp only [hidx]; rfl
      rw [htop]
      simpa [hge] using h1
    have hcr_eval : evalR (RExpr.cross2Expr
        (.load 2 (.load 0 (.sub (.reg 1) (.const 2))))
        (.load 3 (.load 0 (.sub (.reg 1) (.const 2))))
        (.load 2 (.load 0 (.sub (.reg 1) (.const 1))))
        (.load 3 (.load 0 (.sub (.reg 1) (.const 1))))
        (.load 2 (.reg 2)) (.load 3 (.reg 2))) σ =
        cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) := by
      rw [evalR_cross2]
      have p1 : mkPt (evalR (.load 2 (.load 0 (.sub (.reg 1) (.const 2)))) σ)
          (evalR (.load 3 (.load 0 (.sub (.reg 1) (.const 2)))) σ) = T.groundedKnot u :=
        point_ext (by simp [evalR, evalN, hu_arr, hload.2.1 u])
          (by simp [evalR, evalN, hu_arr, hload.2.2.1 u])
      have p2 : mkPt (evalR (.load 2 (.load 0 (.sub (.reg 1) (.const 1)))) σ)
          (evalR (.load 3 (.load 0 (.sub (.reg 1) (.const 1)))) σ) = T.groundedKnot w :=
        point_ext (by simp [evalR, evalN, hw_arr, hload.2.1 w])
          (by simp [evalR, evalN, hw_arr, hload.2.2.1 w])
      have p3 : mkPt (evalR (.load 2 (.reg 2)) σ) (evalR (.load 3 (.reg 2)) σ) =
          T.groundedKnot k :=
        point_ext (by simp [evalR, evalN, hk, hload.2.1 k])
          (by simp [evalR, evalN, hk, hload.2.2.1 k])
      rw [p1, p2, p3]
    have hcost_c : 1 + costB popLoopCond ≤ 50 := by decide
    by_cases hpop : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0
    · have hcond_t : evalB popLoopCond σ = true := by
        simp only [popLoopCond, evalB_band, evalB_nle, evalB_rle, evalN, htop, hcr_eval, evalR,
          hpop, decide_true,
          Bool.and_true, decide_eq_true_eq]
        omega
      let σa := (σ.writeRegN 3 u.val).writeRegN 4 w.val
      have he_a1 : Exec (b := false) (.setN 3 (.load 0 (.sub (.reg 1) (.const 2))))
          σ (σ.writeRegN 3 u.val) 5 := by
        have hv : evalN (.load 0 (.sub (.reg 1) (.const 2))) σ = u.val := by
          simp [evalN, hu_arr]
        rw [← hv]; exact .setN _ _ _
      have he_a2 : Exec (b := false) (.setN 4 (.load 0 (.sub (.reg 1) (.const 1))))
          (σ.writeRegN 3 u.val) σa 5 := by
        have hv : evalN (.load 0 (.sub (.reg 1) (.const 1))) (σ.writeRegN 3 u.val) = w.val := by
          simp [evalN, hw_arr]
        dsimp only [σa]; rw [← hv]; exact .setN _ _ _
      have huw : u < w := hstrict 0 (by simp)
      have hwk : w < k := hlt_k w (by simp)
      have hlow0 : ∀ r : Fin (T.m + 1), r < k →
          0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) := fun r hr ↦ by
        simpa using hlower 0 (by simp) r hr
      have hload_a : ActiveTerrainLoaded T σa :=
        ⟨by simp [σa, hload.1], hload.2.1, hload.2.2.1, hload.2.2.2.1, hload.2.2.2.2.1,
          hload.2.2.2.2.2⟩
      obtain ⟨σb, tb, heb, hbest_b, hge_b, hcand_b, hNb, hARb, hANb, hHRb, hHNb, hR20b, htb⟩ :=
        exec_checkPopCandStmt hload_a (by simpa [BestSegInv, σa] using hbest)
          (by simp [σa]) (by simp [σa]) (by simp [σa, hk]) huw hwk hlow0
      let σc := σb.writeRegN 1 (rest.length + 1)
      have htop_b : σb.regN 1 = rest.length + 2 := by
        rw [hNb 1 (by decide)]; simp [σa, htop]
      have he_dec : Exec (b := false) (.setN 1 (.sub (.reg 1) (.const 1))) σb σc 4 := by
        have hv : evalN (.sub (.reg 1) (.const 1)) σb = rest.length + 1 := by
          simp [evalN, htop_b]
        dsimp only [σc]; rw [← hv]; exact .setN _ _ _
      have hbody : Exec passPopBody σ σc (5 + (5 + (tb + 4))) :=
        .seq he_a1 (.seq he_a2 (.seq heb he_dec))
      have hload_c : ActiveTerrainLoaded T σc :=
        ⟨by simp [σc, hNb 0 (by decide), σa, hload.1],
          by rw [RealRAMState.writeRegN_arrR, hARb]; exact hload.2.1,
          by rw [RealRAMState.writeRegN_arrR, hARb]; exact hload.2.2.1,
          by rw [RealRAMState.writeRegN_arrR, hARb]; exact hload.2.2.2.1,
          by rw [RealRAMState.writeRegN_highR, hHRb]; exact hload.2.2.2.2.1,
          by rw [RealRAMState.writeRegN_highN, hHNb]; exact hload.2.2.2.2.2⟩
      have hst_c : StackMatches T (u :: rest) σc := by
        refine ⟨by simp [σc], fun idx hidx ↦ ?_⟩
        rw [RealRAMState.writeRegN_arrN, hANb]
        have hlen_u : idx < rest.length + 1 := by simpa only [List.length_cons] using hidx
        have h1 := hst.2 idx (by simp only [List.length_cons]; omega)
        have hget : (w :: u :: rest)[(w :: u :: rest).length - 1 - idx]'(by
            simp only [List.length_cons]; omega) =
            (u :: rest)[(u :: rest).length - 1 - idx]'(by
            simp only [List.length_cons]; omega) := by
          convert List.getElem_cons_succ w (u :: rest) ((u :: rest).length - 1 - idx)
            (by simp only [List.length_cons]; omega) using 2
          simp only [List.length_cons]
          omega
        exact h1.trans (congrArg Fin.val hget)
      have hk_c : σc.regN 2 = k.val := by
        simp [σc, hNb 2 (by decide), σa, hk]
      obtain ⟨σ', tr, her, hload', hbest', hst', hge', hcand', hN0', hN2', hAR', hAN', hHR',
          hHN', hR20', htr⟩ :=
        exec_popLoop T k (u :: rest) σc hload_c hbest_b hst_c hk_c (List.cons_ne_nil _ _)
          (fun j hj ↦ hstrict (j + 1) (by simpa using hj))
          (fun x hx ↦ hlt_k x (List.mem_cons_of_mem w hx))
          (fun j hj r hr ↦ hlower (j + 1) (by simpa using hj) r hr)
      have he_all : Exec passPopLoop σ σ'
          (1 + costB popLoopCond + (5 + (5 + (tb + 4))) + tr) :=
        .whileTrue hcond_t hbody her
      simp only [popStack_cons_cons, hpop, ↓reduceIte]
      refine ⟨σ', _, he_all, hload', hbest', hst', hge_b.trans hge', fun a b hab hy hb hcr hk1 ↦ ?_,
        by rw [hN0']; simp [σc, hNb 0 (by decide), σa],
        by rw [hN2', hk_c, hk],
        by rw [hAR', RealRAMState.writeRegN_arrR, hARb]; rfl,
        by rw [hAN', RealRAMState.writeRegN_arrN, hANb]; rfl,
        by rw [hHR', RealRAMState.writeRegN_highR, hHRb]; rfl,
        by rw [hHN', RealRAMState.writeRegN_highN, hHNb]; rfl,
        fun r hr ↦ by rw [hR20' r hr]; exact (hR20b r hr), ?_⟩
      · simp only [List.mem_cons] at hab
        rcases hab with hpair | hrest
        · injection hpair with ha hb'; subst a; subst b
          exact (hcand_b hy hb hcr).trans hge'
        · exact hcand' a b hrest hy hb hcr hk1
      · simp only [List.length_cons]
        omega
    · have hcond_f : evalB popLoopCond σ = false := by
        simp [popLoopCond, evalN, htop, hcr_eval, evalR, hpop]
      simp only [popStack_cons_cons, hpop, ↓reduceIte]
      refine ⟨σ, _, .whileFalse hcond_f, hload, hbest, hst, le_refl _,
        fun _ _ hm ↦ by simp at hm, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl,
        by simp only [List.length_nil, mul_zero, zero_add]; exact hcost_c⟩


end Papers.arxiv_2206_02396
