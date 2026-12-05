module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.DiameterPass
public import Papers.arxiv_2206_02396.ExactTriangleCase1Geom
public import Papers.arxiv_2206_02396.RealRAMHoare

/-!
# Best-Triangle Tracking, `segOpt` Evaluation, and Wall Scan for Theorem 1 Case (i)

This module implements and verifies the Real-RAM primitives shared across Case (i) and Case (ii)
of **Theorem 1** (`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a
1.5D Terrain"* (`arXiv:2206.02396`):

* `BestTriInv` and `updateBestTriStmt : Stmt false`: tracks the best valid base-grounded triangle
  `(a, b, c)` in `regR 1..6` and its perimeter in `regR 0`.
* `evalBlockerBaseXStmt` and `checkSegOptStmt : Stmt true`: evaluates the 4-point algebraic segment
  maximizer `.segOpt` on a segment `(t₁, t₂)` with blockers `(uL, uR)` and updates `regR 0..6`.
* `case1WallScanStmt : Stmt true`: `O(m)` `.segOpt` scan of the final stack `S_fin` covering the
  right wall (`isReflect = false`) or left wall (`isReflect = true`).

## Main definitions

* `Papers.arxiv_2206_02396.BestTriInv`
* `Papers.arxiv_2206_02396.updateBestTriStmt`
* `Papers.arxiv_2206_02396.evalBlockerBaseXStmt`
* `Papers.arxiv_2206_02396.checkSegOptStmt`

## Main results

* `Papers.arxiv_2206_02396.exec_updateBestTriStmt`
* `Papers.arxiv_2206_02396.exec_evalBlockerBaseXStmt`
* `Papers.arxiv_2206_02396.exec_checkSegOptStmt`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Best-Triangle Tracking and `segOpt` Evaluation -/

/-- Invariant asserting that `(regR 1, regR 2)`, `(regR 3, regR 4)`, `(regR 5, regR 6)` form a
valid triangle inside `T.region` with base endpoints on `T.base` and exact perimeter `regR 0`. -/
@[expose] def BestTriInv (T : Terrain) (σ : RealRAMState) : Prop :=
  let a := mkPt (σ.regR 1) (σ.regR 2)
  let b := mkPt (σ.regR 3) (σ.regR 4)
  let c := mkPt (σ.regR 5) (σ.regR 6)
  TriangleInTerrain T a b c ∧ a ∈ T.base ∧ b ∈ T.base ∧ trianglePerimeter a b c = σ.regR 0

/-- Characterization of `BestTriInv`. -/
theorem bestTriInv_iff (T : Terrain) (σ : RealRAMState) :
    BestTriInv T σ ↔
      let a := mkPt (σ.regR 1) (σ.regR 2)
      let b := mkPt (σ.regR 3) (σ.regR 4)
      let c := mkPt (σ.regR 5) (σ.regR 6)
      TriangleInTerrain T a b c ∧ a ∈ T.base ∧ b ∈ T.base ∧ trianglePerimeter a b c = σ.regR 0 :=
  Iff.rfl

/-- Update `regR 0..6` from candidate triangle `(regR 20..25)` if its perimeter exceeds `regR 0`. -/
@[expose] def updateBestTriStmt : Stmt false :=
  seqList [
    .setR 26 (RExpr.triPerim (.reg 20) (.reg 21) (.reg 22) (.reg 23) (.reg 24) (.reg 25)),
    Stmt.ifThen (.rlt (.reg 0) (.reg 26)) (seqList [
      .setR 0 (.reg 26),
      .setR 1 (.reg 20),
      .setR 2 (.reg 21),
      .setR 3 (.reg 22),
      .setR 4 (.reg 23),
      .setR 5 (.reg 24),
      .setR 6 (.reg 25)
    ])
  ]

/-- Exact Hoare rule for `updateBestTriStmt`. -/
theorem exec_updateBestTriStmt {T : Terrain} {σ : RealRAMState}
    (hbest : BestTriInv T σ)
    (htri : TriangleInTerrain T (mkPt (σ.regR 20) (σ.regR 21))
      (mkPt (σ.regR 22) (σ.regR 23)) (mkPt (σ.regR 24) (σ.regR 25)))
    (ha : mkPt (σ.regR 20) (σ.regR 21) ∈ T.base)
    (hb : mkPt (σ.regR 22) (σ.regR 23) ∈ T.base) :
    ∃ σ' t, Exec updateBestTriStmt σ σ' t ∧
      BestTriInv T σ' ∧
      σ.regR 0 ≤ σ'.regR 0 ∧
      trianglePerimeter (mkPt (σ.regR 20) (σ.regR 21))
        (mkPt (σ.regR 22) (σ.regR 23)) (mkPt (σ.regR 24) (σ.regR 25)) ≤ σ'.regR 0 ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 7 ≤ r.val → r ≠ 26 → σ'.regR r = σ.regR r) ∧
      t ≤ 80 := by
  let a := mkPt (σ.regR 20) (σ.regR 21)
  let b := mkPt (σ.regR 22) (σ.regR 23)
  let c := mkPt (σ.regR 24) (σ.regR 25)
  let P := trianglePerimeter a b c
  let σ₁ := σ.writeRegR 26 P
  have he1 : Exec (b := false)
      (.setR 26 (RExpr.triPerim (.reg 20) (.reg 21) (.reg 22) (.reg 23) (.reg 24) (.reg 25)))
      σ σ₁ (1 + costR (RExpr.triPerim (.reg 20) (.reg 21) (.reg 22) (.reg 23) (.reg 24) (.reg 25)))
      := by
    have hv : evalR (RExpr.triPerim (.reg 20) (.reg 21) (.reg 22) (.reg 23) (.reg 24) (.reg 25))
        σ = P := by rw [evalR_triPerim]; rfl
    dsimp only [σ₁]; rw [← hv]; exact .setR _ _ _
  by_cases hlt : σ.regR 0 < P
  · have hct : evalB (.rlt (.reg 0) (.reg 26)) σ₁ = true := by simp [evalR, σ₁, hlt]
    let s0 := σ₁.writeRegR 0 P
    let s1 := s0.writeRegR 1 (σ.regR 20)
    let s2 := s1.writeRegR 2 (σ.regR 21)
    let s3 := s2.writeRegR 3 (σ.regR 22)
    let s4 := s3.writeRegR 4 (σ.regR 23)
    let s5 := s4.writeRegR 5 (σ.regR 24)
    let s6 := s5.writeRegR 6 (σ.regR 25)
    have hcp : Exec (b := false) (seqList [
        .setR 0 (.reg 26), .setR 1 (.reg 20), .setR 2 (.reg 21), .setR 3 (.reg 22),
        .setR 4 (.reg 23), .setR 5 (.reg 24), .setR 6 (.reg 25)]) σ₁ s6 14 := by
      simp only [seqList_cons_cons, seqList_singleton]
      have e0 : Exec (b := false) (.setR 0 (.reg 26)) σ₁ s0 2 := by
        have hv : evalR (.reg 26) σ₁ = P := by simp [evalR, σ₁]
        dsimp only [s0]; rw [← hv]; exact .setR _ _ _
      have e1 : Exec (b := false) (.setR 1 (.reg 20)) s0 s1 2 := by
        have hv : evalR (.reg 20) s0 = σ.regR 20 := by simp [evalR, s0, σ₁]
        dsimp only [s1]; rw [← hv]; exact .setR _ _ _
      have e2 : Exec (b := false) (.setR 2 (.reg 21)) s1 s2 2 := by
        have hv : evalR (.reg 21) s1 = σ.regR 21 := by simp [evalR, s1, s0, σ₁]
        dsimp only [s2]; rw [← hv]; exact .setR _ _ _
      have e3 : Exec (b := false) (.setR 3 (.reg 22)) s2 s3 2 := by
        have hv : evalR (.reg 22) s2 = σ.regR 22 := by simp [evalR, s2, s1, s0, σ₁]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      have e4 : Exec (b := false) (.setR 4 (.reg 23)) s3 s4 2 := by
        have hv : evalR (.reg 23) s3 = σ.regR 23 := by simp [evalR, s3, s2, s1, s0, σ₁]
        dsimp only [s4]; rw [← hv]; exact .setR _ _ _
      have e5 : Exec (b := false) (.setR 5 (.reg 24)) s4 s5 2 := by
        have hv : evalR (.reg 24) s4 = σ.regR 24 := by simp [evalR, s4, s3, s2, s1, s0, σ₁]
        dsimp only [s5]; rw [← hv]; exact .setR _ _ _
      have e6 : Exec (b := false) (.setR 6 (.reg 25)) s5 s6 2 := by
        have hv : evalR (.reg 25) s5 = σ.regR 25 := by simp [evalR, s5, s4, s3, s2, s1, s0, σ₁]
        dsimp only [s6]; rw [← hv]; exact .setR _ _ _
      exact .seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6)))))
    refine ⟨s6, _, .seq he1 (.iteTrue hct hcp), ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, by decide⟩
    · refine ⟨by simpa [s6, s5, s4, s3, s2, s1, s0, σ₁] using htri,
        by simpa [s6, s5, s4, s3, s2, s1, s0, σ₁] using ha,
        by simpa [s6, s5, s4, s3, s2, s1, s0, σ₁] using hb,
        by simp [s6, s5, s4, s3, s2, s1, s0, σ₁, P, a, b, c]⟩
    · simp only [s6, s5, s4, s3, s2, s1, s0, RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 6), RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 5), RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 4), RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 3), RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 2), RealRAMState.writeRegR_regR_ne _
        (by decide : (0 : Fin 32) ≠ 1), RealRAMState.writeRegR_regR_self]
      exact hlt.le
    · simp [s6, s5, s4, s3, s2, s1, s0, P, a, b, c]
    · intro r hr h26
      have h0 : r ≠ 0 := fun h ↦ by subst h; omega
      have h1 : r ≠ 1 := fun h ↦ by subst h; omega
      have h2 : r ≠ 2 := fun h ↦ by subst h; omega
      have h3 : r ≠ 3 := fun h ↦ by subst h; omega
      have h4 : r ≠ 4 := fun h ↦ by subst h; omega
      have h5 : r ≠ 5 := fun h ↦ by subst h; omega
      have h6 : r ≠ 6 := fun h ↦ by subst h; omega
      simp [s6, s5, s4, s3, s2, s1, s0, σ₁, h0, h1, h2, h3, h4, h5, h6, h26]
  · push Not at hlt
    have hcf : evalB (.rlt (.reg 0) (.reg 26)) σ₁ = false := by
      simp [evalR, σ₁, not_lt.mpr hlt]
    refine ⟨σ₁, _, .seq he1 (.iteFalse hcf (.skip σ₁)), ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_,
      by decide⟩
    · simpa [BestTriInv, σ₁] using hbest
    · simp [σ₁]
    · simpa [σ₁, P, a, b, c] using hlt
    · intro r _ h26; simp [σ₁, h26]

/-- Compute `blockerBaseX (regR 24, regR 25) (regR ux, regR uy)` into `regR dst`. -/
@[expose] def evalBlockerBaseXStmt {b : Bool} (ux uy dst : Fin 32) : Stmt b :=
  .ite (BExpr.req (.reg uy) (.const 0))
    (.setR dst (.reg ux))
    (.setR dst (.sub (.reg 24)
      (.mul (.reg 25) (.div (.sub (.reg 24) (.reg ux)) (.sub (.reg 25) (.reg uy))))))

theorem exec_evalBlockerBaseXStmt {b : Bool} (ux uy dst : Fin 32) (σ : RealRAMState) :
    ∃ t, Exec (b := b) (evalBlockerBaseXStmt ux uy dst) σ
      (σ.writeRegR dst (blockerBaseX (mkPt (σ.regR 24) (σ.regR 25))
        (mkPt (σ.regR ux) (σ.regR uy)))) t ∧ t ≤ 25 := by
  unfold evalBlockerBaseXStmt
  by_cases h : σ.regR uy = 0
  · have hc : evalB (BExpr.req (.reg uy) (.const 0)) σ = true := by simp [evalB_req, evalR, h]
    have hv : blockerBaseX (mkPt (σ.regR 24) (σ.regR 25)) (mkPt (σ.regR ux) (σ.regR uy)) =
        σ.regR ux := by rw [blockerBaseX_of_y_eq_zero (by simp [h])]; simp
    refine ⟨_, by rw [hv]; exact .iteTrue hc (.setR dst (.reg ux) σ),
      by simp [costR]⟩
  · have hc : evalB (BExpr.req (.reg uy) (.const 0)) σ = false := by simp [evalB_req, evalR, h]
    have hv : blockerBaseX (mkPt (σ.regR 24) (σ.regR 25)) (mkPt (σ.regR ux) (σ.regR uy)) =
        evalR (.sub (.reg 24)
          (.mul (.reg 25) (.div (.sub (.reg 24) (.reg ux)) (.sub (.reg 25) (.reg uy))))) σ := by
      rw [blockerBaseX_of_y_ne_zero (by simpa using h)]
      simp [evalR]
    refine ⟨_, by rw [hv]; exact .iteFalse hc (.setR dst _ σ),
      by simp [costR]⟩

/-- Evaluate `.segOpt` on segment `(regR 12..15)` with blockers `(regR 16..19)` and update
`regR 0..6` via `updateBestTriStmt.lift`. -/
@[expose] def checkSegOptStmt : Stmt true :=
  seqList [
    .segOpt rfl 12 13 14 15 16 17 18 19 24 25,
    evalBlockerBaseXStmt 16 17 20,
    .setR 21 (.const 0),
    evalBlockerBaseXStmt 18 19 22,
    .setR 23 (.const 0),
    updateBestTriStmt.lift
  ]

/-- Exact Hoare rule for `checkSegOptStmt`: optimizes `blockedTriPerim · uL uR` across the closed
segment `segment ℝ t₁ t₂` in `O(1)` steps (`≤ 150`) with zero array writes. -/
theorem exec_checkSegOptStmt {T : Terrain} {σ : RealRAMState}
    (hbest : BestTriInv T σ)
    (hcontL : (mkPt (σ.regR 16) (σ.regR 17)) 1 = 0 ∨
      ((mkPt (σ.regR 16) (σ.regR 17)) 1 < (mkPt (σ.regR 12) (σ.regR 13)) 1 ∧
       (mkPt (σ.regR 16) (σ.regR 17)) 1 < (mkPt (σ.regR 14) (σ.regR 15)) 1))
    (hcontR : (mkPt (σ.regR 18) (σ.regR 19)) 1 = 0 ∨
      ((mkPt (σ.regR 18) (σ.regR 19)) 1 < (mkPt (σ.regR 12) (σ.regR 13)) 1 ∧
       (mkPt (σ.regR 18) (σ.regR 19)) 1 < (mkPt (σ.regR 14) (σ.regR 15)) 1))
    (hsound : ∀ p ∈ segment ℝ (mkPt (σ.regR 12) (σ.regR 13)) (mkPt (σ.regR 14) (σ.regR 15)),
      let a := mkPt (blockerBaseX p (mkPt (σ.regR 16) (σ.regR 17))) 0
      let b := mkPt (blockerBaseX p (mkPt (σ.regR 18) (σ.regR 19))) 0
      a ∈ T.base ∧ b ∈ T.base ∧ T.Visible a p ∧ T.Visible b p) :
    ∃ σ' t, Exec checkSegOptStmt σ σ' t ∧
      BestTriInv T σ' ∧
      σ.regR 0 ≤ σ'.regR 0 ∧
      (∀ p ∈ segment ℝ (mkPt (σ.regR 12) (σ.regR 13)) (mkPt (σ.regR 14) (σ.regR 15)),
        blockedTriPerim p (mkPt (σ.regR 16) (σ.regR 17)) (mkPt (σ.regR 18) (σ.regR 19)) ≤
          σ'.regR 0) ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 7 ≤ r.val → r.val < 20 → σ'.regR r = σ.regR r) ∧
      (∀ r : Fin 32, 27 ≤ r.val → σ'.regR r = σ.regR r) ∧
      t ≤ 150 := by
  let t₁ := mkPt (σ.regR 12) (σ.regR 13)
  let t₂ := mkPt (σ.regR 14) (σ.regR 15)
  let uL := mkPt (σ.regR 16) (σ.regR 17)
  let uR := mkPt (σ.regR 18) (σ.regR 19)
  let pStar := segOptPoint t₁ t₂ uL uR
  let s1 := segOptUpdate σ 12 13 14 15 16 17 18 19 24 25
  have he1 : Exec (.segOpt rfl 12 13 14 15 16 17 18 19 24 25) σ s1 1 :=
    .segOpt rfl 12 13 14 15 16 17 18 19 24 25 σ
  obtain ⟨t2, he2, ht2⟩ := exec_evalBlockerBaseXStmt (b := true) 16 17 20 s1
  let s2 := s1.writeRegR 20 (blockerBaseX (mkPt (s1.regR 24) (s1.regR 25))
    (mkPt (s1.regR 16) (s1.regR 17)))
  let s3 := s2.writeRegR 21 0
  have he3 : Exec (b := true) (.setR 21 (.const 0)) s2 s3 2 := .setR _ _ _
  obtain ⟨t4, he4, ht4⟩ := exec_evalBlockerBaseXStmt (b := true) 18 19 22 s3
  let s4 := s3.writeRegR 22 (blockerBaseX (mkPt (s3.regR 24) (s3.regR 25))
    (mkPt (s3.regR 18) (s3.regR 19)))
  let s5 := s4.writeRegR 23 0
  have he5 : Exec (b := true) (.setR 23 (.const 0)) s4 s5 2 := .setR _ _ _
  have hpStar_eq : mkPt (s1.regR 24) (s1.regR 25) = pStar :=
    point_ext (by simp [s1, pStar, t₁, t₂, uL, uR])
      (by simp [s1, pStar, t₁, t₂, uL, uR])
  have hpStar_s5 : mkPt (s5.regR 24) (s5.regR 25) = pStar :=
    point_ext (by simp [s5, s4, s3, s2, s1, pStar, t₁, t₂, uL, uR])
      (by simp [s5, s4, s3, s2, s1, pStar, t₁, t₂, uL, uR])
  have ha_s5 : mkPt (s5.regR 20) (s5.regR 21) = mkPt (blockerBaseX pStar uL) 0 := by
    apply point_ext
    · simp only [s5, s4, s3, s2, RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 23),
        RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 22),
        RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 21),
        RealRAMState.writeRegR_regR_self, mkPt_zero, hpStar_eq]
      congr 1
    · simp [s5, s4, s3]
  have hb_s5 : mkPt (s5.regR 22) (s5.regR 23) = mkPt (blockerBaseX pStar uR) 0 := by
    apply point_ext
    · simp only [s5, s4, RealRAMState.writeRegR_regR_ne _ (by decide : (22 : Fin 32) ≠ 23),
        RealRAMState.writeRegR_regR_self, mkPt_zero]
      have hp3 : mkPt (s3.regR 24) (s3.regR 25) = pStar :=
        point_ext (by simp [s3, s2, s1, pStar, t₁, t₂, uL, uR])
          (by simp [s3, s2, s1, pStar, t₁, t₂, uL, uR])
      have hu3 : mkPt (s3.regR 18) (s3.regR 19) = uR :=
        point_ext (by simp [s3, s2, s1, uR]) (by simp [s3, s2, s1, uR])
      rw [hp3, hu3]
    · simp [s5]
  obtain ⟨ha_b, hb_b, hvisL, hvisR⟩ := hsound pStar (segOptPoint_mem_segment t₁ t₂ uL uR)
  have htri_s5 : TriangleInTerrain T (mkPt (s5.regR 20) (s5.regR 21))
      (mkPt (s5.regR 22) (s5.regR 23)) (mkPt (s5.regR 24) (s5.regR 25)) := by
    rw [ha_s5, hb_s5, hpStar_s5, triangleInTerrain_iff_visible]
    exact ⟨T.visible_of_mem_base ha_b hb_b, hvisR, hvisL.symm⟩
  have hbest_s5 : BestTriInv T s5 := by
    simpa [BestTriInv, s5, s4, s3, s2, s1] using hbest
  obtain ⟨s6, t6, he6, hbest6, hge6, hcand6, hRN6, hAR6, hAN6, hHR6, hHN6, hRR6, ht6⟩ :=
    exec_updateBestTriStmt hbest_s5 htri_s5 (ha_s5 ▸ ha_b) (hb_s5 ▸ hb_b)
  have hmax_p : ∀ p ∈ segment ℝ t₁ t₂, blockedTriPerim p uL uR ≤ s6.regR 0 := fun p hp ↦ by
    have h1 := segOptPoint_isMax (blockedTriPerim_continuousOn hcontL hcontR) p hp
    have h2 : blockedTriPerim pStar uL uR ≤ s6.regR 0 := by
      rw [ha_s5, hb_s5, hpStar_s5] at hcand6; exact hcand6
    exact h1.trans h2
  refine ⟨s6, _, .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 he6.lift)))), hbest6,
    by simpa [s5, s4, s3, s2, s1] using hge6, hmax_p,
    hRN6, hAR6, hAN6, hHR6, hHN6, ?_, ?_, by omega⟩
  · intro r hr1 hr2
    have h1 := hRR6 r hr1 (by omega)
    have h20 : r ≠ 20 := fun h ↦ by subst h; omega
    have h21 : r ≠ 21 := fun h ↦ by subst h; omega
    have h22 : r ≠ 22 := fun h ↦ by subst h; omega
    have h23 : r ≠ 23 := fun h ↦ by subst h; omega
    have h24 : r ≠ 24 := fun h ↦ by subst h; omega
    have h25 : r ≠ 25 := fun h ↦ by subst h; omega
    simpa [s5, s4, s3, s2, s1, h20, h21, h22, h23, h24, h25] using h1
  · intro r hr
    have h1 := hRR6 r (by omega) (by omega)
    have h20 : r ≠ 20 := fun h ↦ by subst h; omega
    have h21 : r ≠ 21 := fun h ↦ by subst h; omega
    have h22 : r ≠ 22 := fun h ↦ by subst h; omega
    have h23 : r ≠ 23 := fun h ↦ by subst h; omega
    have h24 : r ≠ 24 := fun h ↦ by subst h; omega
    have h25 : r ≠ 25 := fun h ↦ by subst h; omega
    simpa [s5, s4, s3, s2, s1, h20, h21, h22, h23, h24, h25] using h1

end Papers.arxiv_2206_02396
