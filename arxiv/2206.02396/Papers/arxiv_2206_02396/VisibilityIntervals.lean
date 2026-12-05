module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityGeom
public import Papers.arxiv_2206_02396.RealRAMHoare

/-!
# Pure Real-RAM Subroutines for Maximal Cell-Side Intervals and Point Visibility

This module implements and verifies the pure Real-RAM (`Stmt false`) interval-extraction and
two-point visibility subroutines used by the pairwise finer-cell visibility lemma
(`main.tex:544-546`) of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.RealRAMState.ofTerrainTwoCells`: canonical input state encoding `T`
  and two finer cells `c₁, c₂`.
* `Papers.arxiv_2206_02396.horizIntervalsStmt`: exact `O(m)` edge-sweep extracting
  `horizMaxIntervals T y lo hi`.
* `Papers.arxiv_2206_02396.vertIntervalStmt`: exact `O(m)` scan extracting the (at most one)
  maximal terrain interval on a vertical `CellSide`.
* `Papers.arxiv_2206_02396.ptVisibleStmt`: exact `O(m)` predicate deciding `T.Visible p q`.

## Main results

* `Papers.arxiv_2206_02396.exec_horizIntervalsStmt`: exact soundness and completeness against
  `horizMaxIntervals` in `≤ 165 * T.m + 60` steps.
* `Papers.arxiv_2206_02396.exec_vertIntervalStmt`: exact soundness and completeness against
  `vertical_maximal_interval_iff` in `≤ 60 * T.m + 50` steps.
* `Papers.arxiv_2206_02396.exec_ptVisibleStmt`: exact soundness and completeness for `T.Visible`
  in `≤ 45 * T.m + 80` steps.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Input State Encoding for Two Finer Cells -/

/-- Canonical Real-RAM input state for a terrain `T` and two finer cells `c₁, c₂`:
`regN 0 = T.m`, `arrR 0 = T.xs`, `arrR 1 = T.ys`, `regR 0..2 = (c₁.x0, c₁.y0, c₁.side)`, and
`regR 3..5 = (c₂.x0, c₂.y0, c₂.side)`. -/
@[expose] def RealRAMState.ofTerrainTwoCells (T : Terrain) (c₁ c₂ : FinerCell) : RealRAMState where
  regR r :=
    if r = 0 then c₁.x0
    else if r = 1 then c₁.y0
    else if r = 2 then c₁.side
    else if r = 3 then c₂.x0
    else if r = 4 then c₂.y0
    else if r = 5 then c₂.side
    else 0
  regN r := if r = 0 then T.m else 0
  arrR id idx :=
    if id = 0 then if h : idx < T.m + 1 then T.xs ⟨idx, h⟩ else 0
    else if id = 1 then if h : idx < T.m + 1 then T.ys ⟨idx, h⟩ else 0
    else 0
  arrN _ _ := 0
  highR id := if id = 0 ∨ id = 1 then T.m + 1 else 0
  highN _ := 0

@[simp] theorem RealRAMState.ofTerrainTwoCells_regR (T : Terrain) (c₁ c₂ : FinerCell) (r : Fin 32) :
    (RealRAMState.ofTerrainTwoCells T c₁ c₂).regR r =
      if r = 0 then c₁.x0
      else if r = 1 then c₁.y0
      else if r = 2 then c₁.side
      else if r = 3 then c₂.x0
      else if r = 4 then c₂.y0
      else if r = 5 then c₂.side
      else 0 := rfl

@[simp] theorem RealRAMState.ofTerrainTwoCells_regN (T : Terrain) (c₁ c₂ : FinerCell) (r : Fin 32) :
    (RealRAMState.ofTerrainTwoCells T c₁ c₂).regN r = if r = 0 then T.m else 0 := rfl

@[simp] theorem RealRAMState.ofTerrainTwoCells_arrR (T : Terrain) (c₁ c₂ : FinerCell) (id : Fin 16)
    (idx : ℕ) :
    (RealRAMState.ofTerrainTwoCells T c₁ c₂).arrR id idx =
      if id = 0 then if h : idx < T.m + 1 then T.xs ⟨idx, h⟩ else 0
      else if id = 1 then if h : idx < T.m + 1 then T.ys ⟨idx, h⟩ else 0
      else 0 := rfl

@[simp] theorem RealRAMState.ofTerrainTwoCells_arrN (T : Terrain) (c₁ c₂ : FinerCell) (id : Fin 16)
    (idx : ℕ) : (RealRAMState.ofTerrainTwoCells T c₁ c₂).arrN id idx = 0 := rfl

@[simp] theorem RealRAMState.ofTerrainTwoCells_highR (T : Terrain) (c₁ c₂ : FinerCell)
    (id : Fin 16) :
    (RealRAMState.ofTerrainTwoCells T c₁ c₂).highR id =
      if id = 0 ∨ id = 1 then T.m + 1 else 0 := rfl

@[simp] theorem RealRAMState.ofTerrainTwoCells_highN (T : Terrain) (c₁ c₂ : FinerCell)
    (id : Fin 16) : (RealRAMState.ofTerrainTwoCells T c₁ c₂).highN id = 0 := rfl

theorem terrainLoaded_ofTerrainTwoCells (T : Terrain) (c₁ c₂ : FinerCell) :
    TerrainLoaded T (RealRAMState.ofTerrainTwoCells T c₁ c₂) := by
  refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [RealRAMState.ofTerrainTwoCells, ↓reduceIte, i.isLt, ↓reduceDIte]
  · simp only [RealRAMState.ofTerrainTwoCells, show (1 : Fin 16) ≠ 0 by decide, ↓reduceIte,
      i.isLt, ↓reduceDIte]

/-! ## Horizontal Side Maximal Intervals (`horizIntervalsStmt`) -/

/-- Merge candidate segment `(regR 24, regR 25)` (valid iff `regN 18 = 1`) into the active
accumulator `(regN 17, regR 18, regR 19)` and output buffer `(outL, outR, cntReg)`. -/
@[expose] def mergeActiveStmt (outL outR : Fin 16) (cntReg : Fin 32) : Stmt false :=
  Stmt.ifThen (.neq (.reg 18) (.const 1))
    (.ite (.neq (.reg 17) (.const 0))
      (seqList [.setN 17 (.const 1), .setR 18 (.reg 24), .setR 19 (.reg 25)])
      (.ite (BExpr.req (.reg 19) (.reg 24))
        (.setR 19 (.reg 25))
        (seqList [
          .storeR outL (.reg cntReg) (.reg 18),
          .storeR outR (.reg cntReg) (.reg 19),
          .setN cntReg (.add (.reg cntReg) (.const 1)),
          .setR 18 (.reg 24),
          .setR 19 (.reg 25)
        ])))

/-- Pure Real-RAM subroutine computing `horizMaxIntervals T y lo hi`, where `y = regR yReg`,
`lo = regR loReg`, `hi = regR hiReg` (`< 16`). Writes endpoints into `(arrR outL, arrR outR)` at
indices `0..cnt-1` and `cnt` into `regN cntReg` (`< 16`). Uses scratch `regN 16..18`,
`regR 16..25`. -/
@[expose] def horizIntervalsStmt (yReg loReg hiReg : Fin 32) (outL outR : Fin 16)
    (cntReg : Fin 32) : Stmt false :=
  .seq (.setN cntReg (.const 0))
    (.ite (.bor (.rlt (.reg yReg) (.const 0))
                (.bor (.rlt (.reg hiReg) (.load 0 (.const 0)))
                      (.rlt (.load 0 (.reg 0)) (.reg loReg))))
      .skip
      (seqList [
        Stmt.setRMax 16 (.reg loReg) (.load 0 (.const 0)),
        Stmt.setRMin 17 (.reg hiReg) (.load 0 (.reg 0)),
        .setN 17 (.const 0),
        Stmt.forRange 16 (.const 0) (.reg 0) (seqList [
          Stmt.setRMax 20 (.reg 16) (.load 0 (.reg 16)),
          Stmt.setRMin 21 (.reg 17) (.load 0 (.add (.reg 16) (.const 1))),
          Stmt.ifThen (.rle (.reg 20) (.reg 21)) (seqList [
            .setR 22 (.add (.load 1 (.reg 16))
              (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                (.div (.sub (.reg 20) (.load 0 (.reg 16)))
                  (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))),
            .setR 23 (.add (.load 1 (.reg 16))
              (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                (.div (.sub (.reg 21) (.load 0 (.reg 16)))
                  (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))),
            .setN 18 (.const 0),
            .ite (.rle (.reg yReg) (.reg 22))
              (.ite (.rle (.reg yReg) (.reg 23))
                (seqList [.setN 18 (.const 1), .setR 24 (.reg 20), .setR 25 (.reg 21)])
                (seqList [.setN 18 (.const 1), .setR 24 (.reg 20),
                  .setR 25 (.add (.reg 20)
                    (.div (.mul (.sub (.reg 22) (.reg yReg)) (.sub (.reg 21) (.reg 20)))
                      (.sub (.reg 22) (.reg 23))))]))
              (Stmt.ifThen (.rle (.reg yReg) (.reg 23))
                (seqList [.setN 18 (.const 1),
                  .setR 24 (.add (.reg 20)
                    (.div (.mul (.sub (.reg yReg) (.reg 22)) (.sub (.reg 21) (.reg 20)))
                      (.sub (.reg 23) (.reg 22)))),
                  .setR 25 (.reg 21)])),
            mergeActiveStmt outL outR cntReg
          ])
        ]),
        Stmt.ifThen (.neq (.reg 17) (.const 1))
          (seqList [
            .storeR outL (.reg cntReg) (.reg 18),
            .storeR outR (.reg cntReg) (.reg 19),
            .setN cntReg (.add (.reg cntReg) (.const 1))
          ])
      ]))

/-- Accumulator representation invariant matching `acc : List (ℝ × ℝ) × Option (ℝ × ℝ)` in state. -/
private def AccMatches (outL outR : Fin 16) (cntReg : Fin 32)
    (acc : List (ℝ × ℝ) × Option (ℝ × ℝ)) (σ : RealRAMState) : Prop :=
  σ.regN cntReg = acc.1.length ∧
  (∀ i (hi : i < acc.1.length),
    σ.arrR outL i = (acc.1.reverse[i]'(by simpa using hi)).1 ∧
    σ.arrR outR i = (acc.1.reverse[i]'(by simpa using hi)).2) ∧
  (match acc.2 with
    | none => σ.regN 17 = 0
    | some (cA, cB) => σ.regN 17 = 1 ∧ σ.regR 18 = cA ∧ σ.regR 19 = cB)

/-- Exact Hoare rule for `mergeActiveStmt`. -/
private theorem exec_mergeActiveStmt (outL outR : Fin 16) (cntReg : Fin 32)
    (hcntR : cntReg.val < 16) (houtLR : outL ≠ outR)
    (acc : List (ℝ × ℝ) × Option (ℝ × ℝ)) (seg : Option (ℝ × ℝ)) (σ : RealRAMState)
    (hacc : AccMatches outL outR cntReg acc σ)
    (hseg : match seg with
      | none => σ.regN 18 = 0
      | some (sL, sR) => σ.regN 18 = 1 ∧ σ.regR 24 = sL ∧ σ.regR 25 = sR) :
    let acc' := mergeEdgeSeg acc seg
    ∃ σ' t, Exec (mergeActiveStmt outL outR cntReg) σ σ' t ∧
      AccMatches outL outR cntReg acc' σ' ∧
      (∀ r : Fin 32, r ≠ cntReg → r ≠ 17 → σ'.regN r = σ.regN r) ∧
      (∀ r : Fin 32, r ≠ 18 → r ≠ 19 → σ'.regR r = σ.regR r) ∧
      (∀ id : Fin 16, id ≠ outL → id ≠ outR →
        σ'.arrR id = σ.arrR id ∧ σ'.highR id = σ.highR id) ∧
      σ'.arrN = σ.arrN ∧ σ'.highN = σ.highN ∧
      σ'.highR outL ≤ max (σ.highR outL) acc'.1.length ∧
      σ'.highR outR ≤ max (σ.highR outR) acc'.1.length ∧
      t ≤ 32 := by
  intro acc'
  obtain ⟨hcnt, hbuf, hact⟩ := hacc
  cases seg with
  | none =>
    have hcf : evalB (.neq (.reg 18) (.const 1)) σ = false := by simp [evalN, hseg]
    exact ⟨σ, _, .iteFalse hcf (.skip σ), ⟨hcnt, hbuf, hact⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, le_max_left _ _, le_max_left _ _, by simp [costN]⟩
  | some p =>
    rcases p with ⟨sL, sR⟩
    obtain ⟨h18, h24, h25⟩ := hseg
    have hct : evalB (.neq (.reg 18) (.const 1)) σ = true := by simp [evalN, h18]
    cases h2 : acc.2 with
    | none =>
      rw [h2] at hact
      have hct_a : evalB (.neq (.reg 17) (.const 0)) σ = true := by simp [evalN, hact]
      let σ' := ((σ.writeRegN 17 1).writeRegR 18 sL).writeRegR 19 sR
      have e1 : Exec (b := false) (.setN 17 (.const 1)) σ (σ.writeRegN 17 1) 2 := .setN _ _ _
      have e2 : Exec (b := false) (.setR 18 (.reg 24)) (σ.writeRegN 17 1)
          ((σ.writeRegN 17 1).writeRegR 18 sL) 2 := by
        have hv : evalR (.reg 24) (σ.writeRegN 17 1) = sL := h24
        rw [← hv]; exact .setR _ _ _
      have e3 : Exec (b := false) (.setR 19 (.reg 25))
          ((σ.writeRegN 17 1).writeRegR 18 sL) σ' 2 := by
        have hv : evalR (.reg 25) ((σ.writeRegN 17 1).writeRegR 18 sL) = sR := h25
        dsimp only [σ']; rw [← hv]; exact .setR _ _ _
      refine ⟨σ', _, .iteTrue hct (.iteTrue hct_a (.seq e1 (.seq e2 e3))),
        ⟨by simp [acc', h2, σ', show cntReg ≠ 17 by omega, hcnt],
          fun i hi ↦ by simp only [acc', mergeEdgeSeg_some_none h2] at hi ⊢; exact hbuf i hi,
          by simp [acc', h2, σ']⟩,
        fun r _ h17 ↦ by simp [σ', h17], fun r h18' h19' ↦ by simp [σ', h18', h19'],
        fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, le_max_left _ _, le_max_left _ _,
        by simp [costN]⟩
    | some q =>
      rcases q with ⟨cA, cB⟩
      rw [h2] at hact
      obtain ⟨h17, h18r, h19r⟩ := hact
      have hcf_a : evalB (.neq (.reg 17) (.const 0)) σ = false := by simp [evalN, h17]
      by_cases hmerge : cB = sL
      · have hct_eq : evalB (BExpr.req (.reg 19) (.reg 24)) σ = true := by
          simp [evalB_req, evalR, h19r, h24, hmerge]
        let σ' := σ.writeRegR 19 sR
        have e1 : Exec (b := false) (.setR 19 (.reg 25)) σ σ' 2 := by
          have hv : evalR (.reg 25) σ = sR := h25
          dsimp only [σ']; rw [← hv]; exact .setR _ _ _
        refine ⟨σ', _, .iteTrue hct (.iteFalse hcf_a (.iteTrue hct_eq e1)),
          ⟨by simp [acc', mergeEdgeSeg_some_some h2, hmerge, σ', hcnt],
            fun i hi ↦ by simp only [acc', mergeEdgeSeg_some_some h2, hmerge, ↓reduceIte] at hi ⊢
                          exact hbuf i hi,
            by simp [acc', mergeEdgeSeg_some_some h2, hmerge, σ', h17, h18r]⟩,
          fun _ _ _ ↦ rfl, fun r _ h19' ↦ by simp [σ', h19'],
          fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, le_max_left _ _, le_max_left _ _,
          by simp [costN, costR]⟩
      · have hcf_eq : evalB (BExpr.req (.reg 19) (.reg 24)) σ = false := by
          simp [evalB_req, evalR, h19r, h24, hmerge]
        let c := acc.1.length
        let s1 := σ.writeArrR outL c cA
        let s2 := s1.writeArrR outR c cB
        let s3 := s2.writeRegN cntReg (c + 1)
        let s4 := s3.writeRegR 18 sL
        let σ' := s4.writeRegR 19 sR
        have e1 : Exec (b := false) (.storeR outL (.reg cntReg) (.reg 18)) σ s1 3 := by
          have h1 : evalN (.reg cntReg) σ = c := hcnt
          have h2' : evalR (.reg 18) σ = cA := h18r
          dsimp only [s1]; rw [← h1, ← h2']; exact .storeR _ _ _ _
        have e2 : Exec (b := false) (.storeR outR (.reg cntReg) (.reg 19)) s1 s2 3 := by
          have h1 : evalN (.reg cntReg) s1 = c := hcnt
          have h2' : evalR (.reg 19) s1 = cB := h19r
          dsimp only [s2]; rw [← h1, ← h2']; exact .storeR _ _ _ _
        have e3 : Exec (b := false) (.setN cntReg (.add (.reg cntReg) (.const 1))) s2 s3 4 := by
          have h1 : evalN (.add (.reg cntReg) (.const 1)) s2 = c + 1 := by
            simp [evalN, s2, s1, hcnt, c]
          dsimp only [s3]; rw [← h1]; exact .setN _ _ _
        have e4 : Exec (b := false) (.setR 18 (.reg 24)) s3 s4 2 := by
          have h1 : evalR (.reg 24) s3 = sL := h24
          dsimp only [s4]; rw [← h1]; exact .setR _ _ _
        have e5 : Exec (b := false) (.setR 19 (.reg 25)) s4 σ' 2 := by
          have h1 : evalR (.reg 25) s4 = sR := h25
          dsimp only [σ']; rw [← h1]; exact .setR _ _ _
        refine ⟨σ', _,
          .iteTrue hct (.iteFalse hcf_a (.iteFalse hcf_eq
            (.seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))))),
          ⟨by simp [acc', mergeEdgeSeg_some_some h2, hmerge, σ', s4, s3, c],
            fun i hi ↦ ?_,
            by simp [acc', mergeEdgeSeg_some_some h2, hmerge, σ', s4, s3, s2, s1,
              show (17 : Fin 32) ≠ cntReg by omega, h17]⟩,
          fun r hrc _ ↦ by simp [σ', s4, s3, s2, s1, hrc],
          fun r h18' h19' ↦ by simp [σ', s4, s3, s2, s1, h18', h19'],
          fun id h1' h2' ↦ by
            refine ⟨funext fun k ↦ ?_, ?_⟩
            · simp only [σ', s4, s3, s2, s1, RealRAMState.writeRegR_arrR,
                RealRAMState.writeRegN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ h2', RealRAMState.writeArrR_arrR_ne_id _ h1']
            · simp only [σ', s4, s3, s2, s1, RealRAMState.writeRegR_highR,
                RealRAMState.writeRegN_highR,
                RealRAMState.writeArrR_highR_ne _ h2', RealRAMState.writeArrR_highR_ne _ h1'],
          rfl, rfl,
          by simp only [acc', mergeEdgeSeg_some_some h2, hmerge, ↓reduceIte, List.length_cons,
              σ', s4, s3, s2, s1, RealRAMState.writeRegR_highR, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ houtLR, RealRAMState.writeArrR_highR_self]
             dsimp only [c]; omega,
          by simp only [acc', mergeEdgeSeg_some_some h2, hmerge, ↓reduceIte, List.length_cons,
              σ', s4, s3, s2, s1, RealRAMState.writeRegR_highR, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_self, RealRAMState.writeArrR_highR_ne _ houtLR.symm]
             dsimp only [c]; omega,
          by simp [costN, costR]⟩
        simp only [acc', mergeEdgeSeg_some_some h2, hmerge, ↓reduceIte, List.length_cons,
          List.reverse_cons] at hi ⊢
        simp only [σ', s4, s3, s2, s1, RealRAMState.writeRegR_arrR, RealRAMState.writeRegN_arrR]
        by_cases hic : i < c
        · have hne : i ≠ c := hic.ne
          rw [RealRAMState.writeArrR_arrR_ne_id _ houtLR,
            RealRAMState.writeArrR_arrR_ne_idx _ _ hne,
            RealRAMState.writeArrR_arrR_ne_idx _ _ hne,
            RealRAMState.writeArrR_arrR_ne_id _ houtLR.symm]
          have hlt' : i < acc.1.reverse.length := by simpa [c] using hic
          simp only [List.getElem_append_left hlt']
          exact hbuf i hic
        · have heq : i = c := by omega
          subst heq
          rw [RealRAMState.writeArrR_arrR_ne_id _ houtLR,
            RealRAMState.writeArrR_arrR_self, RealRAMState.writeArrR_arrR_self]
          have hlen_r : acc.1.reverse.length = c := by simp [c]
          simp [List.getElem_append_right, hlen_r]

/-- Exact Hoare rule for `horizIntervalsStmt`: outputs `horizMaxIntervals T y lo hi` into
`(arrR outL, arrR outR)` and its length into `regN cntReg` in `≤ 165 * T.m + 60` steps. -/
theorem exec_horizIntervalsStmt (T : Terrain) (yReg loReg hiReg : Fin 32)
    (outL outR : Fin 16) (cntReg : Fin 32)
    (hyR : yReg.val < 16) (hhiR : hiReg.val < 16)
    (hcntR : cntReg.val < 16) (hcnt0 : cntReg ≠ 0)
    (houtL0 : outL ≠ 0) (houtL1 : outL ≠ 1) (houtR0 : outR ≠ 0) (houtR1 : outR ≠ 1)
    (houtLR : outL ≠ outR)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) :
    let y := σ₀.regR yReg
    let lo := σ₀.regR loReg
    let hi := σ₀.regR hiReg
    let L := horizMaxIntervals T y lo hi
    ∃ σ' t, Exec (horizIntervalsStmt yReg loReg hiReg outL outR cntReg) σ₀ σ' t ∧
      σ'.regN cntReg = L.length ∧
      (∀ i (hiL : i < L.length), σ'.arrR outL i = (L[i]'hiL).1 ∧ σ'.arrR outR i = (L[i]'hiL).2) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ outL → id ≠ outR →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      σ'.highR outL ≤ max (σ₀.highR outL) L.length ∧
      σ'.highR outR ≤ max (σ₀.highR outR) L.length ∧
      t ≤ 165 * T.m + 60 := by
  intro y lo hi L
  obtain ⟨hm, hxs, hys⟩ := hT
  have hxs0 : σ₀.arrR 0 0 = T.leftX := hxs ⟨0, by omega⟩
  have hxsm : σ₀.arrR 0 T.m = T.rightX := hxs ⟨T.m, by omega⟩
  let σ₁ := σ₀.writeRegN cntReg 0
  have he_init : Exec (b := false) (.setN cntReg (.const 0)) σ₀ σ₁ 2 := .setN _ _ _
  have h1m : σ₁.regN 0 = T.m := by simp [σ₁, hcnt0.symm, hm]
  let emptyCond : BExpr :=
    .bor (.rlt (.reg yReg) (.const 0))
      (.bor (.rlt (.reg hiReg) (.load 0 (.const 0)))
            (.rlt (.load 0 (.reg 0)) (.reg loReg)))
  have hcost_ec : costB emptyCond ≤ 15 := by simp [emptyCond, costR, costN]
  by_cases hemp : y < 0 ∨ hi < T.leftX ∨ T.rightX < lo
  · have hct : evalB emptyCond σ₁ = true := by
      rcases hemp with h | h | h <;>
        simp [emptyCond, evalR, evalN, σ₁, h1m, hxs0, hxsm, y, lo, hi, h]
    have hL_nil : L = [] := horizMaxIntervals_of_out T hemp
    refine ⟨σ₁, _, .seq he_init (.iteTrue hct (.skip σ₁)), ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
      ?_⟩
    · simp [σ₁, hL_nil]
    · intro i hiL; simp [hL_nil] at hiL
    · intro r _ hrc; simp [σ₁, hrc]
    · intro _ _; rfl
    · intro _ _ _; exact ⟨rfl, rfl⟩
    · simp [σ₁]
    · simp [σ₁]
    · change 2 + (1 + costB emptyCond + 0) ≤ _; omega
  · have hcf : evalB emptyCond σ₁ = false := by
      push Not at hemp
      have h1 : ¬ σ₀.regR yReg < 0 := not_lt.mpr hemp.1
      have h2 : ¬ σ₀.regR hiReg < T.leftX := not_lt.mpr hemp.2.1
      have h3 : ¬ T.rightX < σ₀.regR loReg := not_lt.mpr hemp.2.2
      simp [emptyCond, evalR, evalN, σ₁, h1m, hxs0, hxsm, h1, h2, h3]
    let xL := max lo T.leftX
    let xR := min hi T.rightX
    obtain ⟨t_xL, he_xL, ht_xL⟩ :=
      exec_setRMax (b := false) 16 (.reg loReg) (.load 0 (.const 0)) σ₁
    have hxL_eq : max (evalR (.reg loReg) σ₁) (evalR (.load 0 (.const 0)) σ₁) = xL := by
      simp [evalR, evalN, σ₁, hxs0, xL, lo]
    rw [hxL_eq] at he_xL
    let s1a := σ₁.writeRegR 16 xL
    obtain ⟨t_xR, he_xR, ht_xR⟩ :=
      exec_setRMin (b := false) 17 (.reg hiReg) (.load 0 (.reg 0)) s1a
    have hxR_eq : min (evalR (.reg hiReg) s1a) (evalR (.load 0 (.reg 0)) s1a) = xR := by
      simp [evalR, evalN, s1a, show hiReg ≠ 16 by omega, σ₁, h1m, hxsm, xR, hi]
    rw [hxR_eq] at he_xR
    let σ₂ := (s1a.writeRegR 17 xR).writeRegN 17 0
    have he_h17 : Exec (b := false) (.setN 17 (.const 0)) (s1a.writeRegR 17 xR) σ₂ 2 := .setN _ _ _
    have h2m : σ₂.regN 0 = T.m := by simp [σ₂, s1a, h1m]
    let LoopInv : ℕ → RealRAMState → Prop := fun k σ ↦
      ∃ hk : k ≤ T.m,
      let res := horizSweepLoop T y xL xR k hk
      AccMatches outL outR cntReg res σ ∧
      σ.regR 16 = xL ∧ σ.regR 17 = xR ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ outL → id ≠ outR →
        σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
      σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
      σ.highR outL ≤ max (σ₀.highR outL) res.1.length ∧
      σ.highR outR ≤ max (σ₀.highR outR) res.1.length
    have hInv₂ : LoopInv 0 (σ₂.writeRegN 16 0) :=
      ⟨Nat.zero_le T.m,
        ⟨by simp [σ₂, s1a, σ₁, show cntReg ≠ 17 by omega, show cntReg ≠
          16 by omega],
          fun _ hi' ↦ by simp at hi', by simp [σ₂]⟩,
        by simp [σ₂, s1a], by simp [σ₂],
        fun r hr hrc ↦ by simp [σ₂, s1a, σ₁, hrc, show r ≠ 16 by omega, show r ≠ 17 by omega],
        fun r hr ↦ by simp [σ₂, s1a, σ₁, show r ≠ 16 by omega, show r ≠ 17 by omega],
        fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, by simp [σ₂, s1a, σ₁], by simp [σ₂, s1a, σ₁]⟩
    let edgeBody : Stmt false := seqList [
      Stmt.setRMax 20 (.reg 16) (.load 0 (.reg 16)),
      Stmt.setRMin 21 (.reg 17) (.load 0 (.add (.reg 16) (.const 1))),
      Stmt.ifThen (.rle (.reg 20) (.reg 21)) (seqList [
        .setR 22 (.add (.load 1 (.reg 16))
          (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
            (.div (.sub (.reg 20) (.load 0 (.reg 16)))
              (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))),
        .setR 23 (.add (.load 1 (.reg 16))
          (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
            (.div (.sub (.reg 21) (.load 0 (.reg 16)))
              (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))),
        .setN 18 (.const 0),
        .ite (.rle (.reg yReg) (.reg 22))
          (.ite (.rle (.reg yReg) (.reg 23))
            (seqList [.setN 18 (.const 1), .setR 24 (.reg 20), .setR 25 (.reg 21)])
            (seqList [.setN 18 (.const 1), .setR 24 (.reg 20),
              .setR 25 (.add (.reg 20)
                (.div (.mul (.sub (.reg 22) (.reg yReg)) (.sub (.reg 21) (.reg 20)))
                  (.sub (.reg 22) (.reg 23))))]))
          (Stmt.ifThen (.rle (.reg yReg) (.reg 23))
            (seqList [.setN 18 (.const 1),
              .setR 24 (.add (.reg 20)
                (.div (.mul (.sub (.reg yReg) (.reg 22)) (.sub (.reg 21) (.reg 20)))
                  (.sub (.reg 23) (.reg 22)))),
              .setR 25 (.reg 21)])),
        mergeActiveStmt outL outR cntReg
      ])
    ]
    have hfor := exec_forRange (r := 16) (lo := .const 0) (hi := .reg 0) (body := edgeBody)
      LoopInv 150 σ₂ (by simp [evalN]) (by simp [evalN]) hInv₂
      (fun j σ _ hj_lt hj_reg _ hI ↦ by
        obtain ⟨hk, hacc, hxL, hxR, hregN, hregR, harrR, harrN, hhighN, hHL, hHR⟩ := hI
        have hj_m : j < T.m := by simpa [evalN, h2m] using hj_lt
        let jf : Fin T.m := ⟨j, hj_m⟩
        have hxs_j : σ.arrR 0 j = T.xs jf.castSucc := by
          rw [(harrR 0 houtL0.symm houtR0.symm).1]; exact hxs jf.castSucc
        have hxs_j1 : σ.arrR 0 (j + 1) = T.xs jf.succ := by
          rw [(harrR 0 houtL0.symm houtR0.symm).1]; exact hxs jf.succ
        have hys_j : σ.arrR 1 j = T.ys jf.castSucc := by
          rw [(harrR 1 houtL1.symm houtR1.symm).1]; exact hys jf.castSucc
        have hys_j1 : σ.arrR 1 (j + 1) = T.ys jf.succ := by
          rw [(harrR 1 houtL1.symm houtR1.symm).1]; exact hys jf.succ
        let eL := max xL (T.xs jf.castSucc)
        let eR := min xR (T.xs jf.succ)
        obtain ⟨t_eL, he_eL, ht_eL⟩ :=
          exec_setRMax (b := false) 20 (.reg 16) (.load 0 (.reg 16)) σ
        have heL_eq : max (evalR (.reg 16) σ) (evalR (.load 0 (.reg 16)) σ) = eL := by
          simp [evalR, evalN, hxL, hj_reg, hxs_j, eL]
        rw [heL_eq] at he_eL
        let s20 := σ.writeRegR 20 eL
        obtain ⟨t_eR, he_eR, ht_eR⟩ :=
          exec_setRMin (b := false) 21 (.reg 17) (.load 0 (.add (.reg 16) (.const 1))) s20
        have heR_eq : min (evalR (.reg 17) s20)
            (evalR (.load 0 (.add (.reg 16) (.const 1))) s20) = eR := by
          simp [evalR, evalN, s20, hxR, hj_reg, hxs_j1, eR]
        rw [heR_eq] at he_eR
        let sa := s20.writeRegR 21 eR
        have hstep_eq : horizSweepLoop T y xL xR (j + 1) (by omega) =
            mergeEdgeSeg (horizSweepLoop T y xL xR j hk) (edgeAboveSeg T y xL xR jf) := rfl
        by_cases heLR : eL ≤ eR
        · have hc_eLR : evalB (.rle (.reg 20) (.reg 21)) sa = true := by
            simp [evalR, sa, s20, heLR]
          let uL := T.edgeLinear jf eL
          let uR := T.edgeLinear jf eR
          let sb := (sa.writeRegR 22 uL).writeRegR 23 uR
          have he_uL : ∃ t, Exec (b := false)
              (.setR 22 (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg 20) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))))
              sa (sa.writeRegR 22 uL) t ∧ t ≤ 28 := by
            have hv : evalR (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg 20) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))) sa =
                      uL := by
              simp [evalR, evalN, sa, s20, hj_reg, hxs_j, hxs_j1, hys_j, hys_j1, uL,
                Terrain.edgeLinear_eq_formula]
            exact ⟨_, by rw [← hv]; exact .setR _ _ _, by simp [costR, costN]⟩
          obtain ⟨tuL, euL, htuL⟩ := he_uL
          have he_uR : ∃ t, Exec (b := false)
              (.setR 23 (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg 21) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))))
              (sa.writeRegR 22 uL) sb t ∧ t ≤ 28 := by
            have hv : evalR (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg 21) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16))))))
                (sa.writeRegR 22 uL) = uR := by
              simp [evalR, evalN, sa, s20, hj_reg, hxs_j, hxs_j1, hys_j, hys_j1, uR,
                Terrain.edgeLinear_eq_formula]
            exact ⟨_, by dsimp only [sb]; rw [← hv]; exact .setR _ _ _, by simp [costR, costN]⟩
          obtain ⟨tuR, euR, htuR⟩ := he_uR
          let sc := sb.writeRegN 18 0
          have he_h0 : Exec (b := false) (.setN 18 (.const 0)) sb sc 2 := .setN _ _ _
          have hy_sc : sc.regR yReg = y := by
            simp [sc, sb, sa, s20, show yReg ≠ 20 by omega, show yReg ≠ 21 by omega,
              show yReg ≠ 22 by omega, show yReg ≠ 23 by omega, hregR yReg hyR, y]
          have hseg_eval : ∃ sd t_seg,
              Exec (b := false)
                (.ite (.rle (.reg yReg) (.reg 22))
                  (.ite (.rle (.reg yReg) (.reg 23))
                    (seqList [.setN 18 (.const 1), .setR 24 (.reg 20), .setR 25 (.reg 21)])
                    (seqList [.setN 18 (.const 1), .setR 24 (.reg 20),
                      .setR 25 (.add (.reg 20)
                        (.div (.mul (.sub (.reg 22) (.reg yReg)) (.sub (.reg 21) (.reg 20)))
                          (.sub (.reg 22) (.reg 23))))]))
                  (Stmt.ifThen (.rle (.reg yReg) (.reg 23))
                    (seqList [.setN 18 (.const 1),
                      .setR 24 (.add (.reg 20)
                        (.div (.mul (.sub (.reg yReg) (.reg 22)) (.sub (.reg 21) (.reg 20)))
                          (.sub (.reg 23) (.reg 22)))),
                      .setR 25 (.reg 21)]))) sc sd t_seg ∧
              t_seg ≤ 28 ∧
              (match edgeAboveSeg T y xL xR jf with
                | none => sd.regN 18 = 0
                | some (sL, sR) => sd.regN 18 = 1 ∧ sd.regR 24 = sL ∧ sd.regR 25 = sR) ∧
              (∀ r : Fin 32, r ≠ 18 → sd.regN r = sc.regN r) ∧
              (∀ r : Fin 32, r ≠ 24 → r ≠ 25 → sd.regR r = sc.regR r) ∧
              sd.arrR = sc.arrR ∧ sd.highR = sc.highR ∧
              sd.arrN = sc.arrN ∧ sd.highN = sc.highN := by
            have he_unfold : edgeAboveSeg T y xL xR jf =
                if y ≤ uL then
                  if y ≤ uR then some (eL, eR)
                  else some (eL, eL + (uL - y) * (eR - eL) / (uL - uR))
                else
                  if y ≤ uR then some (eL + (y - uL) * (eR - eL) / (uR - uL), eR)
                  else none := by rw [edgeAboveSeg_eq_formula]; simp [eL, eR, uL, uR, heLR]
            rw [he_unfold]
            by_cases h1 : y ≤ uL
            · have hc1 : evalB (.rle (.reg yReg) (.reg 22)) sc = true := by
                simp [evalR, hy_sc, sc, sb, h1]
              by_cases h2 : y ≤ uR
              · have hc2 : evalB (.rle (.reg yReg) (.reg 23)) sc = true := by
                  simp [evalR, hy_sc, sc, sb, h2]
                let sd := ((sc.writeRegN 18 1).writeRegR 24 eL).writeRegR 25 eR
                have e1 : Exec (b := false) (.setN 18 (.const 1)) sc (sc.writeRegN 18 1) 2 :=
                  .setN _ _ _
                have e2 : Exec (b := false) (.setR 24 (.reg 20)) (sc.writeRegN 18 1)
                    ((sc.writeRegN 18 1).writeRegR 24 eL) 2 := by
                  have hv : evalR (.reg 20) (sc.writeRegN 18 1) = eL := by
                    simp [evalR, sc, sb, sa, s20]
                  rw [← hv]; exact .setR _ _ _
                have e3 : Exec (b := false) (.setR 25 (.reg 21))
                    ((sc.writeRegN 18 1).writeRegR 24 eL) sd 2 := by
                  have hv : evalR (.reg 21) ((sc.writeRegN 18 1).writeRegR 24 eL) = eR := by
                    simp [evalR, sc, sb, sa, s20]
                  dsimp only [sd]; rw [← hv]; exact .setR _ _ _
                refine ⟨sd, _, .iteTrue hc1 (.iteTrue hc2 (.seq e1 (.seq e2 e3))),
                  by simp [costR], by simp [h1, h2, sd],
                  fun r hr ↦ by simp [sd, hr], fun r h24 h25 ↦ by simp [sd, h24, h25],
                  rfl, rfl, rfl, rfl⟩
              · have hc2 : evalB (.rle (.reg yReg) (.reg 23)) sc = false := by
                  simp [evalR, hy_sc, sc, sb, h2]
                let sR := eL + (uL - y) * (eR - eL) / (uL - uR)
                let sd := ((sc.writeRegN 18 1).writeRegR 24 eL).writeRegR 25 sR
                have e1 : Exec (b := false) (.setN 18 (.const 1)) sc (sc.writeRegN 18 1) 2 :=
                  .setN _ _ _
                have e2 : Exec (b := false) (.setR 24 (.reg 20)) (sc.writeRegN 18 1)
                    ((sc.writeRegN 18 1).writeRegR 24 eL) 2 := by
                  have hv : evalR (.reg 20) (sc.writeRegN 18 1) = eL := by
                    simp [evalR, sc, sb, sa, s20]
                  rw [← hv]; exact .setR _ _ _
                have e3 : ∃ t, Exec (b := false) (.setR 25 (.add (.reg 20)
                    (.div (.mul (.sub (.reg 22) (.reg yReg)) (.sub (.reg 21) (.reg 20)))
                      (.sub (.reg 22) (.reg 23)))))
                    ((sc.writeRegN 18 1).writeRegR 24 eL) sd t ∧ t ≤ 15 := by
                  have hv : evalR (.add (.reg 20)
                      (.div (.mul (.sub (.reg 22) (.reg yReg)) (.sub (.reg 21) (.reg 20)))
                        (.sub (.reg 22) (.reg 23))))
                      ((sc.writeRegN 18 1).writeRegR 24 eL) = sR := by
                    simp [evalR, show yReg ≠ 24 by omega, hy_sc, sc, sb, sa, s20, sR]
                  exact ⟨_, by dsimp only [sd]; rw [← hv]; exact .setR _ _ _, by simp [costR]⟩
                obtain ⟨t3, e3p, ht3⟩ := e3
                refine ⟨sd, _, .iteTrue hc1 (.iteFalse hc2 (.seq e1 (.seq e2 e3p))),
                  by simp [costR]; omega, by simp [h1, h2, sd, sR],
                  fun r hr ↦ by simp [sd, hr], fun r h24 h25 ↦ by simp [sd, h24, h25],
                  rfl, rfl, rfl, rfl⟩
            · have hc1 : evalB (.rle (.reg yReg) (.reg 22)) sc = false := by
                simp [evalR, hy_sc, sc, sb, h1]
              by_cases h2 : y ≤ uR
              · have hc2 : evalB (.rle (.reg yReg) (.reg 23)) sc = true := by
                  simp [evalR, hy_sc, sc, sb, h2]
                let sL := eL + (y - uL) * (eR - eL) / (uR - uL)
                let sd := ((sc.writeRegN 18 1).writeRegR 24 sL).writeRegR 25 eR
                have e1 : Exec (b := false) (.setN 18 (.const 1)) sc (sc.writeRegN 18 1) 2 :=
                  .setN _ _ _
                have e2 : ∃ t, Exec (b := false) (.setR 24 (.add (.reg 20)
                    (.div (.mul (.sub (.reg yReg) (.reg 22)) (.sub (.reg 21) (.reg 20)))
                      (.sub (.reg 23) (.reg 22)))))
                    (sc.writeRegN 18 1) ((sc.writeRegN 18 1).writeRegR 24 sL) t ∧ t ≤ 15 := by
                  have hv : evalR (.add (.reg 20)
                      (.div (.mul (.sub (.reg yReg) (.reg 22)) (.sub (.reg 21) (.reg 20)))
                        (.sub (.reg 23) (.reg 22)))) (sc.writeRegN 18 1) = sL := by
                    simp [evalR, hy_sc, sc, sb, sa, s20, sL]
                  exact ⟨_, by rw [← hv]; exact .setR _ _ _, by simp [costR]⟩
                obtain ⟨t2, e2p, ht2⟩ := e2
                have e3 : Exec (b := false) (.setR 25 (.reg 21))
                    ((sc.writeRegN 18 1).writeRegR 24 sL) sd 2 := by
                  have hv : evalR (.reg 21) ((sc.writeRegN 18 1).writeRegR 24 sL) = eR := by
                    simp [evalR, sc, sb, sa, s20]
                  dsimp only [sd]; rw [← hv]; exact .setR _ _ _
                refine ⟨sd, _, .iteFalse hc1 (.iteTrue hc2 (.seq e1 (.seq e2p e3))),
                  by simp [costR]; omega, by simp [h1, h2, sd, sL],
                  fun r hr ↦ by simp [sd, hr], fun r h24 h25 ↦ by simp [sd, h24, h25],
                  rfl, rfl, rfl, rfl⟩
              · have hc2 : evalB (.rle (.reg yReg) (.reg 23)) sc = false := by
                  simp [evalR, hy_sc, sc, sb, h2]
                refine ⟨sc, _, .iteFalse hc1 (.iteFalse hc2 (.skip sc)), by simp [costR],
                  by simp [h1, h2, sc], fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨sd, t_seg, he_seg, ht_seg, hsd_seg, hsd_N, hsd_R, hsd_AR, hsd_HR, hsd_AN,
            hsd_HN⟩ := hseg_eval
          have hsd_eq_σN : ∀ r : Fin 32, r ≠ 18 → sd.regN r = σ.regN r := fun r hr ↦ by
            rw [hsd_N r hr]; simp [sc, hr, sb, sa, s20]
          have hsd_eq_σR : ∀ r : Fin 32, r.val < 20 → sd.regR r = σ.regR r := fun r hr ↦ by
            rw [hsd_R r (by omega) (by omega)]
            simp [sc, sb, sa, s20, show r ≠ 20 by omega, show r ≠ 21 by omega,
              show r ≠ 22 by omega, show r ≠ 23 by omega]
          have hacc_sd : AccMatches outL outR cntReg (horizSweepLoop T y xL xR j hk) sd := by
            refine ⟨by rw [hsd_eq_σN cntReg (by omega)]; exact hacc.1,
              fun i hi' ↦ by rw [hsd_AR]; exact hacc.2.1 i hi', ?_⟩
            have hact' := hacc.2.2
            cases h2 : (horizSweepLoop T y xL xR j hk).2 with
            | none => rw [h2] at hact'; rw [hsd_eq_σN 17 (by decide)]; exact hact'
            | some p =>
              rw [h2] at hact'
              rw [hsd_eq_σN 17 (by decide), hsd_eq_σR 18 (by decide), hsd_eq_σR 19 (by decide)]
              exact hact'
          obtain ⟨se, t_m, he_m, hacc_se, hse_N, hse_R, hse_AR, hse_AN, hse_HN, hse_HL, hse_HR,
            ht_m⟩ := exec_mergeActiveStmt outL outR cntReg hcntR houtLR
              (horizSweepLoop T y xL xR j hk) (edgeAboveSeg T y xL xR jf) sd hacc_sd hsd_seg
          have hse16 : se.regN 16 = j := by
            rw [hse_N 16 (by omega) (by decide), hsd_eq_σN 16 (by decide), hj_reg]
          have hse0 : se.regN 0 = T.m := by
            rw [hse_N 0 hcnt0.symm (by decide), hsd_eq_σN 0 (by decide),
              hregN 0 (by decide) hcnt0.symm, hm]
          have hlen_mono : (horizSweepLoop T y xL xR j hk).1.length ≤
              (mergeEdgeSeg (horizSweepLoop T y xL xR j hk)
                (edgeAboveSeg T y xL xR jf)).1.length := by
            cases edgeAboveSeg T y xL xR jf with
            | none => exact le_refl _
            | some q =>
              rcases q with ⟨sL, sR⟩
              cases h2 : (horizSweepLoop T y xL xR j hk).2 with
              | none => simp [h2]
              | some p =>
                rcases p with ⟨cA, cB⟩
                simp only [mergeEdgeSeg_some_some h2]; split_ifs <;> simp
          have hsd_HR' : sd.highR = σ.highR := hsd_HR
          have hse_HL' : se.highR outL ≤
              max (σ₀.highR outL) (horizSweepLoop T y xL xR (j + 1) (by omega)).1.length := by
            rw [hstep_eq]; rw [hsd_HR'] at hse_HL; omega
          have hse_HR' : se.highR outR ≤
              max (σ₀.highR outR) (horizSweepLoop T y xL xR (j + 1) (by omega)).1.length := by
            rw [hstep_eq]; rw [hsd_HR'] at hse_HR; omega
          refine ⟨se, _,
            .seq he_eL (.seq he_eR
              (.iteTrue hc_eLR (.seq euL (.seq euR (.seq he_h0 (.seq he_seg he_m)))))),
            ?_, hse16, by simp [evalN, hse0, h2m], by simp [evalN, hse0, h2m],
            ⟨by omega, ?_,
              by rw [RealRAMState.writeRegN_regR, hse_R 16 (by decide) (by decide),
                  hsd_eq_σR 16 (by decide), hxL],
              by rw [RealRAMState.writeRegN_regR, hse_R 17 (by decide) (by decide),
                  hsd_eq_σR 17 (by decide), hxR],
              fun r hr hrc ↦ by
                simp [show r ≠ 16 by omega, hse_N r hrc (by omega), hsd_eq_σN r (by omega),
                  hregN r hr hrc],
              fun r hr ↦ by
                rw [RealRAMState.writeRegN_regR, hse_R r (by omega) (by omega),
                  hsd_eq_σR r (by omega), hregR r hr],
              fun id h1' h2' ↦ by
                simp only [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR]
                obtain ⟨a1, a2⟩ := hse_AR id h1' h2'
                rw [a1, a2, hsd_AR, hsd_HR]; exact harrR id h1' h2',
              by rw [RealRAMState.writeRegN_arrN, hse_AN, hsd_AN]; exact harrN,
              by rw [RealRAMState.writeRegN_highN, hse_HN, hsd_HN]; exact hhighN,
              by simpa using hse_HL', by simpa using hse_HR'⟩⟩
          · have hc : costB (.rle (.reg 20) (.reg 21)) = 3 := rfl
            simp only [costR, costN] at ht_eL ht_eR
            omega
          · refine ⟨by rw [RealRAMState.writeRegN_regN_ne _ (by omega)]; exact hacc_se.1,
              fun i hi' ↦ hacc_se.2.1 i hi', ?_⟩
            have hact_se := hacc_se.2.2
            cases h2 : (horizSweepLoop T y xL xR (j + 1) (by omega)).2 with
            | none =>
              rw [hstep_eq] at h2; rw [h2] at hact_se
              rw [RealRAMState.writeRegN_regN_ne _ (by decide)]; exact hact_se
            | some p =>
              rw [hstep_eq] at h2; rw [h2] at hact_se
              rw [RealRAMState.writeRegN_regN_ne _ (by decide), RealRAMState.writeRegN_regR]
              exact hact_se
        · have hc_eLR : evalB (.rle (.reg 20) (.reg 21)) sa = false := by
            simp [evalR, sa, s20, heLR]
          have hseg_none : edgeAboveSeg T y xL xR jf = none := by
            rw [edgeAboveSeg_eq_formula]; simp [eL, eR, heLR]
          have hsa0 : sa.regN 0 = T.m := by simp [sa, s20, hregN 0 (by decide) hcnt0.symm, hm]
          refine ⟨sa, _, .seq he_eL (.seq he_eR (.iteFalse hc_eLR (.skip sa))), ?_,
            by simp [sa, s20, hj_reg], by simp [evalN, hsa0, h2m], by simp [evalN, hsa0, h2m],
            ⟨by omega, ?_, by simp [sa, s20, hxL], by simp [sa, s20, hxR],
              fun r hr hrc ↦ by simp [sa, s20, show r ≠ 16 by omega, hregN r hr hrc],
              fun r hr ↦ by simp [sa, s20, show r ≠ 20 by omega, show r ≠ 21 by omega, hregR r hr],
              harrR, harrN, hhighN,
              by rw [hstep_eq, hseg_none, mergeEdgeSeg_none]; simpa [sa, s20] using hHL,
              by rw [hstep_eq, hseg_none, mergeEdgeSeg_none]; simpa [sa, s20] using hHR⟩⟩
          · have hc : costB (.rle (.reg 20) (.reg 21)) = 3 := rfl
            simp only [costR, costN] at ht_eL ht_eR
            omega
          · simp only [hstep_eq, hseg_none, mergeEdgeSeg_none]
            refine ⟨by simp [sa, s20, show cntReg ≠ 16 by omega, hacc.1],
              fun i hi' ↦ hacc.2.1 i hi', ?_⟩
            have hact' := hacc.2.2
            cases h2 : (horizSweepLoop T y xL xR j hk).2 with
            | none => rw [h2] at hact'; simp [sa, s20, hact']
            | some p => rw [h2] at hact'; simp [sa, s20, hact'])
    obtain ⟨σ₃, t_for, he_for, hInv₃, _, ht_for⟩ := hfor
    obtain ⟨hk₃, hacc₃, _, _, hregN₃, hregR₃, harrR₃, harrN₃, hhighN₃, hHL₃, hHR₃⟩ := hInv₃
    have hk_eq : evalN (.reg 0) σ₂ = T.m := by simp [evalN, h2m]
    have hloop_eq : horizSweepLoop T y xL xR (evalN (.reg 0) σ₂) hk₃ =
        horizSweepLoop T y xL xR T.m (le_refl _) := by congr 1
    rw [hloop_eq] at hacc₃ hHL₃ hHR₃
    set res := horizSweepLoop T y xL xR T.m (le_refl _)
    have hL_eq : L = match res.2 with
        | none => res.1.reverse
        | some p => res.1.reverse ++ [p] := by
      rw [show L = accToList res from horizMaxIntervals_of_in T hemp]
      rcases res with ⟨fl, opt⟩; cases opt <;> simp
    -- Flush remaining active interval:
    have hflush : ∃ σ' t_fl,
        Exec (b := false)
          (Stmt.ifThen (.neq (.reg 17) (.const 1))
            (seqList [
              .storeR outL (.reg cntReg) (.reg 18),
              .storeR outR (.reg cntReg) (.reg 19),
              .setN cntReg (.add (.reg cntReg) (.const 1))
            ])) σ₃ σ' t_fl ∧
        t_fl ≤ 16 ∧ σ'.regN cntReg = L.length ∧
        (∀ i (hiL : i < L.length),
          σ'.arrR outL i = (L[i]'hiL).1 ∧ σ'.arrR outR i = (L[i]'hiL).2) ∧
        (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
        (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
        (∀ id : Fin 16, id ≠ outL → id ≠ outR →
          σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
        σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
        σ'.highR outL ≤ max (σ₀.highR outL) L.length ∧
        σ'.highR outR ≤ max (σ₀.highR outR) L.length := by
      have hact₃ := hacc₃.2.2
      cases hres2 : res.2 with
      | none =>
        rw [hres2] at hact₃ hL_eq
        have hcf_f : evalB (.neq (.reg 17) (.const 1)) σ₃ = false := by
          simp [evalN, hact₃]
        refine ⟨σ₃, _, .iteFalse hcf_f (.skip σ₃), by simp [costN],
          by rw [hL_eq, List.length_reverse]; exact hacc₃.1, ?_,
          hregN₃, hregR₃, harrR₃, harrN₃, hhighN₃,
          by rw [hL_eq, List.length_reverse]; exact hHL₃,
          by rw [hL_eq, List.length_reverse]; exact hHR₃⟩
        intro i hiL
        have hi' : i < res.1.length := by simpa [hL_eq] using hiL
        simpa [hL_eq] using hacc₃.2.1 i hi'
      | some p =>
        rcases p with ⟨cA, cB⟩
        rw [hres2] at hact₃ hL_eq
        obtain ⟨h17, h18, h19⟩ := hact₃
        have hct_f : evalB (.neq (.reg 17) (.const 1)) σ₃ = true := by simp [evalN, h17]
        let c := res.1.length
        let s1 := σ₃.writeArrR outL c cA
        let s2 := s1.writeArrR outR c cB
        let σ' := s2.writeRegN cntReg (c + 1)
        have e1 : Exec (b := false) (.storeR outL (.reg cntReg) (.reg 18)) σ₃ s1 3 := by
          have h1 : evalN (.reg cntReg) σ₃ = c := hacc₃.1
          have h2 : evalR (.reg 18) σ₃ = cA := h18
          dsimp only [s1]; rw [← h1, ← h2]; exact .storeR _ _ _ _
        have e2 : Exec (b := false) (.storeR outR (.reg cntReg) (.reg 19)) s1 s2 3 := by
          have h1 : evalN (.reg cntReg) s1 = c := hacc₃.1
          have h2 : evalR (.reg 19) s1 = cB := h19
          dsimp only [s2]; rw [← h1, ← h2]; exact .storeR _ _ _ _
        have e3 : Exec (b := false) (.setN cntReg (.add (.reg cntReg) (.const 1))) s2 σ' 4 := by
          have h1 : evalN (.add (.reg cntReg) (.const 1)) s2 = c + 1 := by
            simp [evalN, s2, s1, hacc₃.1, c]
          dsimp only [σ']; rw [← h1]; exact .setN _ _ _
        have hlen_L : L.length = c + 1 := by simp [hL_eq, c]
        refine ⟨σ', _, .iteTrue hct_f (.seq e1 (.seq e2 e3)), by simp [costN],
          by simp [σ', hlen_L], ?_, fun r hr hrc ↦ by simp [σ', s2, s1, hrc, hregN₃ r hr hrc],
          fun r hr ↦ hregR₃ r hr,
          fun id h1 h2 ↦ by
            refine ⟨funext fun k ↦ ?_, ?_⟩
            · simp only [σ', s2, s1, RealRAMState.writeRegN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ h2, RealRAMState.writeArrR_arrR_ne_id _ h1]
              exact congrFun (harrR₃ id h1 h2).1 k
            · simp only [σ', s2, s1, RealRAMState.writeRegN_highR,
                RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeArrR_highR_ne _ h1]
              exact (harrR₃ id h1 h2).2,
          harrN₃, hhighN₃,
          by simp only [σ', s2, s1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ houtLR, RealRAMState.writeArrR_highR_self]
             omega,
          by simp only [σ', s2, s1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_self, RealRAMState.writeArrR_highR_ne _ houtLR.symm]
             omega⟩
        intro i hiL
        by_cases hic : i < c
        · have hne : i ≠ c := hic.ne
          simp only [σ', s2, s1, RealRAMState.writeRegN_arrR,
            RealRAMState.writeArrR_arrR_ne_id _ houtLR,
            RealRAMState.writeArrR_arrR_ne_idx _ _ hne,
            RealRAMState.writeArrR_arrR_ne_id _ houtLR.symm]
          have hlt_r : i < res.1.reverse.length := by simpa [c] using hic
          have hget : L[i]'hiL = res.1.reverse[i]'hlt_r := by
            have h1 : (res.1.reverse ++ [(cA, cB)])[i]'(by simpa [hL_eq] using hiL) =
                res.1.reverse[i]'hlt_r := List.getElem_append_left hlt_r
            simpa [hL_eq] using h1
          rw [hget]; exact hacc₃.2.1 i hic
        · have heq : i = c := by omega
          subst heq
          simp only [σ', s2, s1, RealRAMState.writeRegN_arrR,
            RealRAMState.writeArrR_arrR_ne_id _ houtLR, RealRAMState.writeArrR_arrR_self]
          have hlen_r : res.1.reverse.length = c := by simp [c]
          have hget : L[c]'hiL = (cA, cB) := by
            have h1 : (res.1.reverse ++ [(cA, cB)])[c]'(by simpa [hL_eq] using hiL) = (cA, cB) := by
              simp [List.getElem_append_right, hlen_r]
            simpa [hL_eq] using h1
          rw [hget]; exact ⟨rfl, rfl⟩
    obtain ⟨σ', t_fl, he_fl, ht_fl, hcnt', hbuf', hregN', hregR', harrR', harrN', hhighN', hHL',
      hHR'⟩ := hflush
    refine ⟨σ', _,
      .seq he_init (.iteFalse hcf (.seq he_xL (.seq he_xR (.seq he_h17 (.seq he_for he_fl))))),
      hcnt', hbuf', hregN', hregR', harrR', harrN', hhighN', hHL', hHR', ?_⟩
    have hc1 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.reg 0) = 1 := rfl
    rw [hc1, hc2, hk_eq] at ht_for
    simp only [evalN, costR, costN] at ht_for ht_xL ht_xR
    change 2 + (1 + costB emptyCond + _) ≤ _
    omega

/-! ## Vertical Side Maximal Interval (`vertIntervalStmt`) -/

/-- Pure Real-RAM subroutine computing the (at most one) maximal terrain interval on a vertical
`CellSide` with `x = regR xReg`, `lo = regR loReg`, `hi = regR hiReg` (`< 16`). Writes
`cnt ∈ {0, 1}` into `regN cntReg` and, when `cnt = 1`, `[a, b]` into `(arrR outL 0, arrR outR 0)`.
Uses scratch `regN 16` and `regR 16..18`. -/
@[expose] def vertIntervalStmt (xReg loReg hiReg : Fin 32) (outL outR : Fin 16)
    (cntReg : Fin 32) : Stmt false :=
  .seq (.setN cntReg (.const 0))
    (Stmt.ifThen (.band (.rle (.load 0 (.const 0)) (.reg xReg))
                        (.rle (.reg xReg) (.load 0 (.reg 0))))
      (seqList [
        .setR 16 (.const 0),
        Stmt.forRange 16 (.const 0) (.reg 0)
          (Stmt.ifThen (.band (.rle (.load 0 (.reg 16)) (.reg xReg))
                              (.rle (.reg xReg) (.load 0 (.add (.reg 16) (.const 1)))))
            (.setR 16 (.add (.load 1 (.reg 16))
              (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                (.div (.sub (.reg xReg) (.load 0 (.reg 16)))
                  (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))))),
        Stmt.setRMax 17 (.reg loReg) (.const 0),
        Stmt.setRMin 18 (.reg hiReg) (.reg 16),
        Stmt.ifThen (.rle (.reg 17) (.reg 18))
          (seqList [
            .storeR outL (.const 0) (.reg 17),
            .storeR outR (.const 0) (.reg 18),
            .setN cntReg (.const 1)
          ])
      ]))

/-- Exact Hoare rule for `vertIntervalStmt`: matches `vertical_maximal_interval_iff` in
`≤ 60 * T.m + 50` steps. -/
theorem exec_vertIntervalStmt (T : Terrain) (xReg loReg hiReg : Fin 32)
    (outL outR : Fin 16) (cntReg : Fin 32)
    (hxR : xReg.val < 16) (hloR : loReg.val < 16) (hhiR : hiReg.val < 16)
    (hcntR : cntReg.val < 16) (hcnt0 : cntReg ≠ 0)
    (houtLR : outL ≠ outR)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) (hlo_le : σ₀.regR loReg ≤ σ₀.regR hiReg) :
    let s : CellSide := ⟨false, σ₀.regR xReg, σ₀.regR loReg, σ₀.regR hiReg, hlo_le⟩
    ∃ σ' t, Exec (vertIntervalStmt xReg loReg hiReg outL outR cntReg) σ₀ σ' t ∧
      σ'.regN cntReg ≤ 1 ∧
      (∀ i < σ'.regN cntReg, IsMaximalTerrainInterval T s (σ'.arrR outL i) (σ'.arrR outR i)) ∧
      (∀ a b, IsMaximalTerrainInterval T s a b →
        σ'.regN cntReg = 1 ∧ σ'.arrR outL 0 = a ∧ σ'.arrR outR 0 = b) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ outL → id ≠ outR →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      σ'.highR outL ≤ max (σ₀.highR outL) (σ'.regN cntReg) ∧
      σ'.highR outR ≤ max (σ₀.highR outR) (σ'.regN cntReg) ∧
      t ≤ 60 * T.m + 50 := by
  intro s
  obtain ⟨hm, hxs, hys⟩ := hT
  let x := σ₀.regR xReg
  let lo := σ₀.regR loReg
  let hi := σ₀.regR hiReg
  have hxs0 : σ₀.arrR 0 0 = T.leftX := hxs ⟨0, by omega⟩
  have hxsm : σ₀.arrR 0 T.m = T.rightX := hxs ⟨T.m, by omega⟩
  let σ₁ := σ₀.writeRegN cntReg 0
  have he_init : Exec (b := false) (.setN cntReg (.const 0)) σ₀ σ₁ 2 := .setN _ _ _
  have h1m : σ₁.regN 0 = T.m := by simp [σ₁, hcnt0.symm, hm]
  let inBnd : BExpr :=
    .band (.rle (.load 0 (.const 0)) (.reg xReg)) (.rle (.reg xReg) (.load 0 (.reg 0)))
  have hc_in : costB inBnd = 9 := by simp [inBnd, costR, costN]
  by_cases hxr : T.leftX ≤ x ∧ x ≤ T.rightX
  · have hct : evalB inBnd σ₁ = true := by
      simp [inBnd, evalR, evalN, σ₁, h1m, hxs0, hxsm, x, hxr.1, hxr.2]
    let σ₂ := σ₁.writeRegR 16 0
    have he_r16 : Exec (b := false) (.setR 16 (.const 0)) σ₁ σ₂ 2 := .setR _ _ _
    have h2m : σ₂.regN 0 = T.m := by simp [σ₂, h1m]
    let Inv : ℕ → RealRAMState → Prop := fun k σ ↦
      ((∃ j : Fin T.m, j.val < k ∧ T.xs j.castSucc ≤ x ∧ x ≤ T.xs j.succ) →
        σ.regR 16 = T.upperEnv x) ∧
      σ.regN cntReg = 0 ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
      σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
    have hfor := exec_forRange (r := 16) (lo := .const 0) (hi := .reg 0)
      (body := Stmt.ifThen
        (.band (.rle (.load 0 (.reg 16)) (.reg xReg))
               (.rle (.reg xReg) (.load 0 (.add (.reg 16) (.const 1)))))
        (.setR 16 (.add (.load 1 (.reg 16))
          (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
            (.div (.sub (.reg xReg) (.load 0 (.reg 16)))
              (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16))))))))
      Inv 42 σ₂ (by simp [evalN]) (by simp [evalN])
      ⟨fun ⟨_, hlt, _⟩ ↦ by simp [evalN] at hlt, by simp [σ₂, σ₁, show cntReg ≠ 16 by omega],
        fun r hr hrc ↦ by simp [σ₂, σ₁, hrc, show r ≠ 16 by omega],
        fun r hr ↦ by simp [σ₂, σ₁, show r ≠ 16 by omega], rfl, rfl, rfl, rfl⟩
      (fun j σ _ hj_lt hj_reg _ hI ↦ by
        obtain ⟨hu, hc0, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have hj_m : j < T.m := by simpa [evalN, h2m] using hj_lt
        let jf : Fin T.m := ⟨j, hj_m⟩
        have hxj : σ.arrR 0 j = T.xs jf.castSucc := by rw [hAR]; exact hxs jf.castSucc
        have hxj1 : σ.arrR 0 (j + 1) = T.xs jf.succ := by rw [hAR]; exact hxs jf.succ
        have hyj : σ.arrR 1 j = T.ys jf.castSucc := by rw [hAR]; exact hys jf.castSucc
        have hyj1 : σ.arrR 1 (j + 1) = T.ys jf.succ := by rw [hAR]; exact hys jf.succ
        have hxr_σ : σ.regR xReg = x := hregR xReg hxR
        have h0_σ : σ.regN 0 = T.m := by rw [hregN 0 (by decide) hcnt0.symm, hm]
        by_cases hin : T.xs jf.castSucc ≤ x ∧ x ≤ T.xs jf.succ
        · have hct_j : evalB (.band (.rle (.load 0 (.reg 16)) (.reg xReg))
              (.rle (.reg xReg) (.load 0 (.add (.reg 16) (.const 1))))) σ = true := by
            simp [evalR, evalN, hj_reg, hxj, hxj1, hxr_σ, hin.1, hin.2]
          let σa := σ.writeRegR 16 (T.upperEnv x)
          have he_set : ∃ t, Exec (b := false)
              (.setR 16 (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg xReg) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))))
              σ σa t ∧ t ≤ 28 := by
            have hv : evalR (.add (.load 1 (.reg 16))
                (.mul (.sub (.load 1 (.add (.reg 16) (.const 1))) (.load 1 (.reg 16)))
                  (.div (.sub (.reg xReg) (.load 0 (.reg 16)))
                    (.sub (.load 0 (.add (.reg 16) (.const 1))) (.load 0 (.reg 16)))))) σ =
                T.upperEnv x := by
              rw [T.upperEnv_eq_edgeLinear jf hin.1 hin.2]
              simp [evalR, evalN, hj_reg, hxj, hxj1, hyj, hyj1, hxr_σ,
                Terrain.edgeLinear_eq_formula]
            exact ⟨_, by dsimp only [σa]; rw [← hv]; exact .setR _ _ _, by simp [costR, costN]⟩
          obtain ⟨ts, es, hts⟩ := he_set
          refine ⟨σa, _, .iteTrue hct_j es, by simp [costR, costN]; omega,
            by simp [σa, hj_reg], by simp [evalN, σa, h0_σ, h2m], by simp [evalN, σa, h0_σ, h2m],
            ⟨fun _ ↦ by simp [σa], by simp [σa, show cntReg ≠ 16 by omega, hc0],
              fun r hr hrc ↦ by simp [σa, show r ≠ 16 by omega, hregN r hr hrc],
              fun r hr ↦ by simp [σa, show r ≠ 16 by omega, hregR r hr],
              hAR, hHR, hAN, hHN⟩⟩
        · have hcf_j : evalB (.band (.rle (.load 0 (.reg 16)) (.reg xReg))
              (.rle (.reg xReg) (.load 0 (.add (.reg 16) (.const 1))))) σ = false := by
            simp only [evalB_band, evalB_rle, evalR, evalN, hj_reg, hxj, hxj1, hxr_σ]
            rcases not_and_or.mp hin with h | h <;> simp [h]
          refine ⟨σ, _, .iteFalse hcf_j (.skip σ), by simp [costR, costN], hj_reg,
            by simp [evalN, h0_σ, h2m], by simp [evalN, h0_σ, h2m],
            ⟨fun ⟨j', hj', h1, h2⟩ ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt' | heq'
              · exact hu ⟨j', hlt', h1, h2⟩
              · have : j' = jf := Fin.ext heq'
                subst this; exact (hin ⟨h1, h2⟩).elim,
              by simp [show cntReg ≠ 16 by omega, hc0],
              fun r hr hrc ↦ by simp [show r ≠ 16 by omega, hregN r hr hrc],
              hregR, hAR, hHR, hAN, hHN⟩⟩)
    obtain ⟨σ₃, t_for, he_for, hI₃, _, ht_for⟩ := hfor
    obtain ⟨hu₃, hc0₃, hregN₃, hregR₃, hAR₃, hHR₃, hAN₃, hHN₃⟩ := hI₃
    have hu_eq : σ₃.regR 16 = T.upperEnv x := by
      obtain ⟨j, hj1, hj2⟩ := T.exists_edge_containing hxr.1 hxr.2
      exact hu₃ ⟨j, by simp [evalN, h2m], hj1, hj2⟩
    let a := max lo 0
    let b := min hi (T.upperEnv x)
    obtain ⟨t_a, he_a, ht_a⟩ := exec_setRMax (b := false) 17 (.reg loReg) (.const 0) σ₃
    have ha_eq : max (evalR (.reg loReg) σ₃) (evalR (.const 0) σ₃) = a := by
      simp [evalR, hregR₃ loReg hloR, a, lo]
    rw [ha_eq] at he_a
    let s3a := σ₃.writeRegR 17 a
    obtain ⟨t_b, he_b, ht_b⟩ := exec_setRMin (b := false) 18 (.reg hiReg) (.reg 16) s3a
    have hb_eq : min (evalR (.reg hiReg) s3a) (evalR (.reg 16) s3a) = b := by
      simp [evalR, s3a, show hiReg ≠ 17 by omega, hregR₃ hiReg hhiR, hu_eq, b, hi]
    rw [hb_eq] at he_b
    let σ₄ := s3a.writeRegR 18 b
    have he_final : ∃ σ' t_f,
        Exec (b := false)
          (Stmt.ifThen (.rle (.reg 17) (.reg 18))
            (seqList [.storeR outL (.const 0) (.reg 17), .storeR outR (.const 0) (.reg 18),
              .setN cntReg (.const 1)])) σ₄ σ' t_f ∧
        t_f ≤ 16 ∧ σ'.regN cntReg ≤ 1 ∧
        (∀ i < σ'.regN cntReg, IsMaximalTerrainInterval T s (σ'.arrR outL i) (σ'.arrR outR i)) ∧
        (∀ a' b', IsMaximalTerrainInterval T s a' b' →
          σ'.regN cntReg = 1 ∧ σ'.arrR outL 0 = a' ∧ σ'.arrR outR 0 = b') ∧
        (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
        (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
        (∀ id : Fin 16, id ≠ outL → id ≠ outR →
          σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
        σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
        σ'.highR outL ≤ max (σ₀.highR outL) (σ'.regN cntReg) ∧
        σ'.highR outR ≤ max (σ₀.highR outR) (σ'.regN cntReg) := by
      by_cases hab : a ≤ b
      · have hc : evalB (.rle (.reg 17) (.reg 18)) σ₄ = true := by
          simp [evalR, σ₄, s3a, hab]
        let s1 := σ₄.writeArrR outL 0 a
        let s2 := s1.writeArrR outR 0 b
        let σ' := s2.writeRegN cntReg 1
        have e1 : Exec (b := false) (.storeR outL (.const 0) (.reg 17)) σ₄ s1 3 := by
          have hv : evalR (.reg 17) σ₄ = a := by simp [evalR, σ₄, s3a]
          dsimp only [s1]; rw [← hv]; exact .storeR _ _ _ _
        have e2 : Exec (b := false) (.storeR outR (.const 0) (.reg 18)) s1 s2 3 := by
          have hv : evalR (.reg 18) s1 = b := by simp [evalR, s1, σ₄]
          dsimp only [s2]; rw [← hv]; exact .storeR _ _ _ _
        have e3 : Exec (b := false) (.setN cntReg (.const 1)) s2 σ' 2 := .setN _ _ _
        have hmax : IsMaximalTerrainInterval T s a b :=
          (vertical_maximal_interval_iff (T := T) (s := s) rfl).mpr ⟨hxr.1, hxr.2, hab, rfl, rfl⟩
        refine ⟨σ', _, .iteTrue hc (.seq e1 (.seq e2 e3)), by simp [costR], by simp [σ'],
          fun i hi' ↦ ?_, fun a' b' hM ↦ ?_,
          fun r hr hrc ↦ by simp [σ', s2, s1, σ₄, s3a, hrc, hregN₃ r hr hrc],
          fun r hr ↦ by
            simp [σ', s2, s1, σ₄, s3a, show r ≠ 17 by omega, show r ≠ 18 by omega, hregR₃ r hr],
          fun id h1 h2 ↦ by
            refine ⟨funext fun k ↦ ?_, ?_⟩
            · simp only [σ', s2, s1, σ₄, s3a, RealRAMState.writeRegN_arrR,
                RealRAMState.writeRegR_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ h2, RealRAMState.writeArrR_arrR_ne_id _ h1,
                  hAR₃]
            · simp only [σ', s2, s1, σ₄, s3a, RealRAMState.writeRegN_highR,
                RealRAMState.writeRegR_highR,
                RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeArrR_highR_ne _ h1, hHR₃],
          hAN₃, hHN₃,
          by simp [σ', s2, s1, σ₄, s3a, houtLR, hHR₃],
          by simp [σ', s2, s1, σ₄, s3a, houtLR.symm, hHR₃]⟩
        · have hi0 : i = 0 := by simp [σ'] at hi'; omega
          subst hi0
          simp only [σ', s2, s1, RealRAMState.writeRegN_arrR,
            RealRAMState.writeArrR_arrR_ne_id _ houtLR, RealRAMState.writeArrR_arrR_self]
          exact hmax
        · obtain ⟨_, _, _, ha', hb'⟩ := (vertical_maximal_interval_iff (T := T) (s := s) rfl).mp hM
          refine ⟨by simp [σ'], ?_, ?_⟩
          · simp only [σ', s2, s1, RealRAMState.writeRegN_arrR,
              RealRAMState.writeArrR_arrR_ne_id _ houtLR, RealRAMState.writeArrR_arrR_self]
            exact ha'.symm
          · simp only [σ', s2, s1, RealRAMState.writeRegN_arrR, RealRAMState.writeArrR_arrR_self]
            exact hb'.symm
      · have hc : evalB (.rle (.reg 17) (.reg 18)) σ₄ = false := by
          simp [evalR, σ₄, s3a, hab]
        refine ⟨σ₄, _, .iteFalse hc (.skip σ₄), by simp [costR], by simp [σ₄, s3a, hc0₃],
          fun _ hi' ↦ by simp [σ₄, s3a, hc0₃] at hi',
          fun a' b' hM ↦ by
            obtain ⟨_, _, hle', _, _⟩ := (vertical_maximal_interval_iff (T := T) (s := s) rfl).mp hM
            exact (hab hle').elim,
          fun r hr hrc ↦ by simp [σ₄, s3a, hregN₃ r hr hrc],
          fun r hr ↦ by simp [σ₄, s3a, show r ≠ 17 by omega, show r ≠ 18 by omega, hregR₃ r hr],
          fun _ _ _ ↦ ⟨hAR₃ ▸ rfl, hHR₃ ▸ rfl⟩, hAN₃, hHN₃,
          by simp [σ₄, s3a, hHR₃], by simp [σ₄, s3a, hHR₃]⟩
    obtain ⟨σ', t_f, he_f, ht_f, hcnt_le, hsound, hcomp, hregN', hregR', harrR', harrN', hhighN',
      hHL', hHR'⟩ := he_final
    refine ⟨σ', _,
      .seq he_init (.iteTrue hct (.seq he_r16 (.seq he_for (.seq he_a (.seq he_b he_f))))),
      hcnt_le, hsound, hcomp, hregN', hregR', harrR', harrN', hhighN', hHL', hHR', ?_⟩
    have hc1 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.reg 0) = 1 := rfl
    rw [hc1, hc2] at ht_for
    simp only [evalN, h2m, costR] at ht_for ht_a ht_b
    change 2 + (1 + costB inBnd + _) ≤ _
    rw [hc_in]; omega
  · have hcf : evalB inBnd σ₁ = false := by
      simp only [inBnd, evalB_band, evalB_rle, evalR, evalN, σ₁, h1m, hxs0, hxsm,
        RealRAMState.writeRegN_regR, RealRAMState.writeRegN_arrR]
      dsimp only [x] at hxr
      rcases not_and_or.mp hxr with h | h
      · simp only [decide_eq_false h]; rfl
      · simp only [decide_eq_false h, Bool.and_false]
    refine ⟨σ₁, _, .seq he_init (.iteFalse hcf (.skip σ₁)), by simp [σ₁],
      fun _ hi' ↦ by simp [σ₁] at hi',
      fun a' b' hM ↦ by
        obtain ⟨h1, h2, _, _, _⟩ := (vertical_maximal_interval_iff (T := T) (s := s) rfl).mp hM
        exact (hxr ⟨h1, h2⟩).elim,
      fun r _ hrc ↦ by simp [σ₁, hrc], fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩,
      rfl, rfl, by simp [σ₁], by simp [σ₁], ?_⟩
    change 2 + (1 + costB inBnd + 0) ≤ _
    rw [hc_in]; omega

/-! ## Two-Point Terrain Visibility Predicate (`ptVisibleStmt`) -/

/-- Pure Real-RAM subroutine deciding `T.Visible (mkPt px py) (mkPt qx qy)` for two terrain points
stored in `regR pxReg, pyReg, qxReg, qyReg` (`< 16`), writing `1` (visible) or `0` (not visible)
into `regN ansReg` (`< 16`, `≠ 0`). Uses scratch `regN 16` and `regR 16..19`. -/
@[expose] def ptVisibleStmt (pxReg pyReg qxReg qyReg : Fin 32) (ansReg : Fin 32) : Stmt false :=
  seqList [
    .setN ansReg (.const 1),
    .ite (.rle (.reg pxReg) (.reg qxReg))
      (seqList [.setR 16 (.reg pxReg), .setR 17 (.reg pyReg),
        .setR 18 (.reg qxReg), .setR 19 (.reg qyReg)])
      (seqList [.setR 16 (.reg qxReg), .setR 17 (.reg qyReg),
        .setR 18 (.reg pxReg), .setR 19 (.reg pyReg)]),
    Stmt.ifThen (.rlt (.reg 16) (.reg 18))
      (Stmt.forRange 16 (.const 0) (.add (.reg 0) (.const 1))
        (Stmt.ifThen (.band (.rlt (.reg 16) (.load 0 (.reg 16)))
                            (.rlt (.load 0 (.reg 16)) (.reg 18)))
          (Stmt.ifThen
            (.rlt (.load 1 (.reg 16))
              (.add (.reg 17)
                (.mul (.sub (.reg 19) (.reg 17))
                  (.div (.sub (.load 0 (.reg 16)) (.reg 16)) (.sub (.reg 18) (.reg 16))))))
            (.setN ansReg (.const 0)))))
  ]

/-- Exact Hoare rule for `ptVisibleStmt`: `σ'.regN ansReg = 1 ↔ T.Visible p q` in
`≤ 45 * T.m + 80` steps. -/
theorem exec_ptVisibleStmt (T : Terrain) (pxReg pyReg qxReg qyReg ansReg : Fin 32)
    (hpx : pxReg.val < 16) (hpy : pyReg.val < 16) (hqx : qxReg.val < 16) (hqy : qyReg.val < 16)
    (hans : ansReg.val < 16) (hans0 : ansReg ≠ 0)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hp : mkPt (σ₀.regR pxReg) (σ₀.regR pyReg) ∈ T.region)
    (hq : mkPt (σ₀.regR qxReg) (σ₀.regR qyReg) ∈ T.region) :
    let p := mkPt (σ₀.regR pxReg) (σ₀.regR pyReg)
    let q := mkPt (σ₀.regR qxReg) (σ₀.regR qyReg)
    ∃ σ' t, Exec (ptVisibleStmt pxReg pyReg qxReg qyReg ansReg) σ₀ σ' t ∧
      (σ'.regN ansReg = 1 ↔ T.Visible p q) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ ansReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t ≤ 45 * T.m + 80 := by
  intro p q
  obtain ⟨hm, hxs, hys⟩ := hT
  let σ₁ := σ₀.writeRegN ansReg 1
  have he1 : Exec (b := false) (.setN ansReg (.const 1)) σ₀ σ₁ 2 := .setN _ _ _
  let a := if σ₀.regR pxReg ≤ σ₀.regR qxReg then p else q
  let b := if σ₀.regR pxReg ≤ σ₀.regR qxReg then q else p
  have ha_reg : a ∈ T.region := by dsimp [a]; split_ifs <;> assumption
  have hb_reg : b ∈ T.region := by dsimp [b]; split_ifs <;> assumption
  have hab_le : a 0 ≤ b 0 := by
    dsimp [a, b, p, q]; split_ifs with h
    · simpa using h
    · simpa using (not_le.mp h).le
  have hvis_eq : T.Visible p q ↔ T.Visible a b := by
    dsimp [a, b]; split_ifs
    · exact Iff.rfl
    · simp only [Terrain.visible_iff_segment_subset, segment_symm]
  let σ₂ := (((σ₁.writeRegR 16 (a 0)).writeRegR 17 (a 1)).writeRegR 18 (b 0)).writeRegR 19 (b 1)
  have he2 : ∃ t2, Exec (b := false)
      (.ite (.rle (.reg pxReg) (.reg qxReg))
        (seqList [.setR 16 (.reg pxReg), .setR 17 (.reg pyReg),
          .setR 18 (.reg qxReg), .setR 19 (.reg qyReg)])
        (seqList [.setR 16 (.reg qxReg), .setR 17 (.reg qyReg),
          .setR 18 (.reg pxReg), .setR 19 (.reg pyReg)])) σ₁ σ₂ t2 ∧ t2 ≤ 14 := by
    by_cases hle : σ₀.regR pxReg ≤ σ₀.regR qxReg
    · have hc : evalB (.rle (.reg pxReg) (.reg qxReg)) σ₁ = true := by
        simp [evalR, σ₁, hle]
      let s1 := σ₁.writeRegR 16 (a 0)
      let s2 := s1.writeRegR 17 (a 1)
      let s3 := s2.writeRegR 18 (b 0)
      have ea : Exec (b := false) (.setR 16 (.reg pxReg)) σ₁ s1 2 := by
        have hv : evalR (.reg pxReg) σ₁ = a 0 := by simp [evalR, σ₁, a, p, hle]
        dsimp only [s1]; rw [← hv]; exact .setR _ _ _
      have eb : Exec (b := false) (.setR 17 (.reg pyReg)) s1 s2 2 := by
        have hv : evalR (.reg pyReg) s1 = a 1 := by
          simp [evalR, s1, show pyReg ≠ 16 by omega, σ₁, a, p, hle]
        dsimp only [s2]; rw [← hv]; exact .setR _ _ _
      have ec : Exec (b := false) (.setR 18 (.reg qxReg)) s2 s3 2 := by
        have hv : evalR (.reg qxReg) s2 = b 0 := by
          simp [evalR, s2, s1, show qxReg ≠ 17 by omega, show qxReg ≠ 16 by omega, σ₁, b, q, hle]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      have ed : Exec (b := false) (.setR 19 (.reg qyReg)) s3 σ₂ 2 := by
        have hv : evalR (.reg qyReg) s3 = b 1 := by
          simp [evalR, s3, s2, s1, show qyReg ≠ 18 by omega, show qyReg ≠ 17 by omega,
            show qyReg ≠ 16 by omega, σ₁, b, q, hle]
        dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
      exact ⟨_, .iteTrue hc (.seq ea (.seq eb (.seq ec ed))), by simp [costR]⟩
    · have hc : evalB (.rle (.reg pxReg) (.reg qxReg)) σ₁ = false := by
        simp [evalR, σ₁, hle]
      let s1 := σ₁.writeRegR 16 (a 0)
      let s2 := s1.writeRegR 17 (a 1)
      let s3 := s2.writeRegR 18 (b 0)
      have ea : Exec (b := false) (.setR 16 (.reg qxReg)) σ₁ s1 2 := by
        have hv : evalR (.reg qxReg) σ₁ = a 0 := by simp [evalR, σ₁, a, q, hle]
        dsimp only [s1]; rw [← hv]; exact .setR _ _ _
      have eb : Exec (b := false) (.setR 17 (.reg qyReg)) s1 s2 2 := by
        have hv : evalR (.reg qyReg) s1 = a 1 := by
          simp [evalR, s1, show qyReg ≠ 16 by omega, σ₁, a, q, hle]
        dsimp only [s2]; rw [← hv]; exact .setR _ _ _
      have ec : Exec (b := false) (.setR 18 (.reg pxReg)) s2 s3 2 := by
        have hv : evalR (.reg pxReg) s2 = b 0 := by
          simp [evalR, s2, s1, show pxReg ≠ 17 by omega, show pxReg ≠ 16 by omega, σ₁, b, p, hle]
        dsimp only [s3]; rw [← hv]; exact .setR _ _ _
      have ed : Exec (b := false) (.setR 19 (.reg pyReg)) s3 σ₂ 2 := by
        have hv : evalR (.reg pyReg) s3 = b 1 := by
          simp [evalR, s3, s2, s1, show pyReg ≠ 18 by omega, show pyReg ≠ 17 by omega,
            show pyReg ≠ 16 by omega, σ₁, b, p, hle]
        dsimp only [σ₂]; rw [← hv]; exact .setR _ _ _
      exact ⟨_, .iteFalse hc (.seq ea (.seq eb (.seq ec ed))), by simp [costR]⟩
  obtain ⟨t2, he2_p, ht2⟩ := he2
  by_cases hlt : a 0 < b 0
  · have hct : evalB (.rlt (.reg 16) (.reg 18)) σ₂ = true := by simp [evalR, σ₂, hlt]
    have h2m : σ₂.regN 0 = T.m := by simp [σ₂, σ₁, hans0.symm, hm]
    let Inv : ℕ → RealRAMState → Prop := fun k σ ↦
      (σ.regN ansReg = 1 ↔
        ∀ i : Fin (T.m + 1), i.val < k → a 0 < T.xs i → T.xs i < b 0 →
          lineY a b (T.xs i) ≤ T.ys i) ∧
      σ.regR 16 = a 0 ∧ σ.regR 17 = a 1 ∧ σ.regR 18 = b 0 ∧ σ.regR 19 = b 1 ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ ansReg → σ.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
      σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
    have hfor := exec_forRange (b := false) (r := 16) (lo := .const 0)
      (hi := .add (.reg 0) (.const 1))
      (body := Stmt.ifThen (.band (.rlt (.reg 16) (.load 0 (.reg 16)))
                                  (.rlt (.load 0 (.reg 16)) (.reg 18)))
        (Stmt.ifThen
          (.rlt (.load 1 (.reg 16))
            (.add (.reg 17)
              (.mul (.sub (.reg 19) (.reg 17))
                (.div (.sub (.load 0 (.reg 16)) (.reg 16)) (.sub (.reg 18) (.reg 16))))))
          (.setN ansReg (.const 0))))
      Inv 32 σ₂ (by simp [evalN]) (by simp [evalN, h2m])
      ⟨by simp [σ₂, σ₁, show ansReg ≠ 16 by omega, evalN],
        by simp [σ₂], by simp [σ₂], by simp [σ₂], by simp [σ₂],
        fun r hr hne ↦ by simp [σ₂, σ₁, hne, show r ≠ 16 by omega],
        fun r hr ↦ by
          simp [σ₂, σ₁, show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega,
            show r ≠ 19 by omega],
        rfl, rfl, rfl, rfl⟩
      (fun k σ _ hk_lt hk_reg _ hI ↦ by
        obtain ⟨hans_i, ha0, ha1, hb0, hb1, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have hk_bd : k < T.m + 1 := by simpa [evalN, h2m] using hk_lt
        let kf : Fin (T.m + 1) := ⟨k, hk_bd⟩
        have hxk : σ.arrR 0 k = T.xs kf := by rw [hAR]; exact hxs kf
        have hyk : σ.arrR 1 k = T.ys kf := by rw [hAR]; exact hys kf
        have h0_σ : σ.regN 0 = T.m := by rw [hregN 0 (by decide) hans0.symm, hm]
        by_cases hmid : a 0 < T.xs kf ∧ T.xs kf < b 0
        · have hc1 : evalB (.band (.rlt (.reg 16) (.load 0 (.reg 16)))
              (.rlt (.load 0 (.reg 16)) (.reg 18))) σ = true := by
            simp [evalR, evalN, hk_reg, hxk, ha0, hb0, hmid.1, hmid.2]
          by_cases hfail : T.ys kf < lineY a b (T.xs kf)
          · have hc2 : evalB (.rlt (.load 1 (.reg 16))
                (.add (.reg 17)
                  (.mul (.sub (.reg 19) (.reg 17))
                    (.div (.sub (.load 0 (.reg 16)) (.reg 16))
                      (.sub (.reg 18) (.reg 16)))))) σ = true := by
              simp only [evalB_rlt, evalR, evalN, hk_reg, hxk, hyk, ha0, ha1, hb0, hb1]
              exact decide_eq_true (by simpa only [lineY_eq_formula] using hfail)
            let σa := σ.writeRegN ansReg 0
            refine ⟨σa, _, .iteTrue hc1 (.iteTrue hc2 (.setN _ _ _)),
              by simp [costR, costN],
              by simp [σa, show (16 : Fin 32) ≠ ansReg by omega, hk_reg],
              by simp [evalN, σa, hans0.symm, h0_σ, h2m],
              by simp [evalN, σa, hans0.symm, h0_σ, h2m],
              ⟨by
                simp only [σa, RealRAMState.writeRegN_regN_ne _ (show ansReg ≠ 16 by omega),
                  RealRAMState.writeRegN_regN_self, zero_ne_one, false_iff, not_forall]
                exact ⟨kf, Nat.lt_succ_self k, hmid.1, hmid.2, not_le.mpr hfail⟩,
                ha0, ha1, hb0, hb1,
                fun r hr hne ↦ by simp [σa, show r ≠ 16 by omega, hne, hregN r hr hne],
                hregR, hAR, hHR, hAN, hHN⟩⟩
          · have hc2 : evalB (.rlt (.load 1 (.reg 16))
                (.add (.reg 17)
                  (.mul (.sub (.reg 19) (.reg 17))
                    (.div (.sub (.load 0 (.reg 16)) (.reg 16))
                      (.sub (.reg 18) (.reg 16)))))) σ = false := by
              simp only [evalB_rlt, evalR, evalN, hk_reg, hxk, hyk, ha0, ha1, hb0, hb1]
              exact decide_eq_false (by simpa only [lineY_eq_formula] using hfail)
            refine ⟨σ, _, .iteTrue hc1 (.iteFalse hc2 (.skip σ)), by simp [costR, costN],
              hk_reg, by simp [evalN, h0_σ, h2m], by simp [evalN, h0_σ, h2m],
              ⟨?_, ha0, ha1, hb0, hb1,
                fun r hr hne ↦ by simp [show r ≠ 16 by omega, hregN r hr hne],
                hregR, hAR, hHR, hAN, hHN⟩⟩
            rw [RealRAMState.writeRegN_regN_ne _ (show ansReg ≠ 16 by omega), hans_i]
            constructor
            · intro hall i hi h1 h2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq'
              · exact hall i hlt' h1 h2
              · have : i = kf := Fin.ext heq'
                subst this; exact not_lt.mp hfail
            · intro hall i hi h1 h2; exact hall i (Nat.lt_succ_of_lt hi) h1 h2
        · have hc1 : evalB (.band (.rlt (.reg 16) (.load 0 (.reg 16)))
              (.rlt (.load 0 (.reg 16)) (.reg 18))) σ = false := by
            simp only [evalB_band, evalB_rlt, evalR, evalN, hk_reg, hxk, ha0, hb0]
            rcases not_and_or.mp hmid with h | h <;> simp [h]
          refine ⟨σ, _, .iteFalse hc1 (.skip σ), by simp [costR, costN], hk_reg,
            by simp [evalN, h0_σ, h2m], by simp [evalN, h0_σ, h2m],
            ⟨?_, ha0, ha1, hb0, hb1,
              fun r hr hne ↦ by simp [show r ≠ 16 by omega, hregN r hr hne],
              hregR, hAR, hHR, hAN, hHN⟩⟩
          rw [RealRAMState.writeRegN_regN_ne _ (show ansReg ≠ 16 by omega), hans_i]
          constructor
          · intro hall i hi h1 h2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq'
            · exact hall i hlt' h1 h2
            · have : i = kf := Fin.ext heq'
              subst this; exact (hmid ⟨h1, h2⟩).elim
          · intro hall i hi h1 h2; exact hall i (Nat.lt_succ_of_lt hi) h1 h2)
    obtain ⟨σ₃, t_for, he_for, hI₃, _, ht_for⟩ := hfor
    obtain ⟨hans₃, _, _, _, _, hregN₃, hregR₃, hAR₃, hHR₃, hAN₃, hHN₃⟩ := hI₃
    refine ⟨σ₃, _, .seq he1 (.seq he2_p (.iteTrue hct he_for)), ?_,
      hregN₃, hregR₃, hAR₃, hHR₃, hAN₃, hHN₃, ?_⟩
    · rw [hans₃, hvis_eq, T.visible_iff_knots ha_reg hb_reg hlt]
      constructor
      · intro h i; exact h i (by simpa [evalN, h2m] using i.isLt)
      · intro h i _; exact h i
    · have hc0 : costB (.rlt (.reg 16) (.reg 18)) = 3 := rfl
      have hc1 : costN (.const 0) = 1 := rfl
      have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
      rw [hc1, hc2] at ht_for
      simp only [evalN, h2m] at ht_for
      omega
  · have hcf : evalB (.rlt (.reg 16) (.reg 18)) σ₂ = false := by simp [evalR, σ₂, hlt]
    have heq : a 0 = b 0 := le_antisymm hab_le (not_lt.mp hlt)
    refine ⟨σ₂, _, .seq he1 (.seq he2_p (.iteFalse hcf (.skip σ₂))), ?_,
      fun r _ hne ↦ by simp [σ₂, σ₁, hne],
      fun r hr ↦ by
        simp [σ₂, σ₁, show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega,
          show r ≠ 19 by omega],
      rfl, rfl, rfl, rfl, ?_⟩
    · rw [hvis_eq]
      simp only [σ₂, σ₁, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self, true_iff]
      exact visible_vertical_segment ha_reg hb_reg heq
    · have hc0 : costB (.rlt (.reg 16) (.reg 18)) = 3 := rfl
      omega

end Papers.arxiv_2206_02396
